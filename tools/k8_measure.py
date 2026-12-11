"""Stream the stored K8 checkpoint; census the implemented arithmetic kernels.

Requires ijson==3.4.0.post0 (install locally). Run from the repository root:
python3 tools/k8_measure.py
This is not a measurement of a complete add/test circuit or padded witness.
"""
import hashlib
import json
import mmap
import os
import re
from pathlib import Path

import ijson

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "fixtures/k8/preclaim.json"
RUN = "claim_runs.item"
CLAIM = RUN + ".claims.item"


def sha(path):
    result = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            result.update(block)
    return result.hexdigest()


def new_population():
    return dict(claims=0, entries=0, slots=0, runs=0, run_entries=0,
                codec_cells=0)


def finish_population(row):
    row["madd_rows"] = row["claims"] + row["entries"] + row["slots"] + row["run_entries"]
    row["mul_rows"] = row["runs"]
    row["kernel_local_cells"] = 3 * (row["madd_rows"] + row["mul_rows"])
    return row


def scan():
    by_site, checks, values = [], [], {}
    current = None
    duplicate_count = trees = rows = length_trees = length_rows = columns = 0
    scalars = {
        "checkpoint.base": "base",
        "checkpoint.preceding_claim_count": "preceding_claim_count",
        "checkpoint.preclaim.F.ns": "ns",
        "checkpoint.preclaim.F.nClaim": "pre_nClaim",
        "checkpoint.preclaim.tl.tau": "tau",
        "checkpoint.encoding.zero_LS_length": "zero_LS_length",
        "checkpoint.encoding.cfF": "trit_source",
        "checkpoint.instance": "instance",
        "after_fork.nClaim": "nClaim",
        "after_fork.planClaimsF": "planClaimsF",
    }
    with FIXTURE.open("rb") as source:
        for path, event, value in ijson.parse(source):
            if path in scalars and event in ("number", "string"):
                values[scalars[path]] = value
            elif path == "checks.item" and event == "string":
                checks.append(value)
            elif path == "checkpoint.preclaim.tl.mats.item.k" and event == "number":
                columns += value
            elif path == "checkpoint.preclaim.F.trees.item" and event == "start_map":
                trees += 1
            elif path == "checkpoint.preclaim.F.trees.item.rows.item" and event == "start_map":
                rows += 1
            elif path == "checkpoint.encoding.zero_L_lengths.item" and event == "start_array":
                length_trees += 1
            elif path == "checkpoint.encoding.zero_L_lengths.item.item" and event == "number":
                assert value >= 0
                length_rows += 1
            elif path == "checkpoint.preceding_claims.item" and event == "start_map":
                duplicate_count += 1
            elif path in ("checkpoint.preclaim.tl.cfF.item",
                          "checkpoint.preclaim.F.LS.item",
                          "checkpoint.preclaim.F.trees.item.rows.item.L.item"):
                raise AssertionError("compact fields must be empty")
            if path == RUN:
                if event == "start_map":
                    assert current is None
                    current = dict(site=[], **new_population())
                elif event == "end_map":
                    by_site.append(finish_population(current))
                    current = None
            elif current is not None:
                if path == RUN + ".site.item" and event in ("number", "string"):
                    current["site"].append(value)
                elif path == RUN + ".base" and event == "number":
                    current["base"] = value
                elif path == CLAIM and event == "start_map":
                    current["claims"] += 1
                    current["codec_cells"] += 7
                elif path == CLAIM + ".form.ents.item" and event == "start_map":
                    current["entries"] += 1
                    current["codec_cells"] += 6
                elif path == CLAIM + ".form.slots.item" and event == "start_array":
                    current["slots"] += 1
                    current["codec_cells"] += 4
                elif path == CLAIM + ".runs.item" and event == "start_map":
                    current["runs"] += 1
                    current["codec_cells"] += 9
                elif path == CLAIM + ".runs.item.n" and event == "number":
                    current["run_entries"] += value
                elif path == CLAIM + ".runs.item.w.item" and event == "start_array":
                    current["codec_cells"] += 3
    assert current is None and trees == length_trees and rows == length_rows
    assert values["zero_LS_length"] == values["ns"] and values["pre_nClaim"] == 0
    assert values["trit_source"] == "payload.json:rounds[0].drawn_trits"
    assert values["nClaim"] == values["planClaimsF"]
    required = {"strict-reader-prefix", "descriptor-prefix", "all-fixture-trits",
                "each", "ordered-addList", "ordered-after", "K8.tests"}
    assert required <= set(checks), "complete add/after execution not recorded"
    cursor = 0
    for row in by_site:
        assert row["base"] == cursor
        cursor += row["claims"]
    assert cursor == values["nClaim"]
    own = [r for r in by_site if r["site"][1] == "K8.equations"]
    assert len(own) == 1 and own[0]["base"] == values["base"]
    assert values["base"] == sum(r["claims"] for r in by_site if r["base"] < values["base"])
    if duplicate_count:
        assert duplicate_count == values["base"]
    else:
        assert values["preceding_claim_count"] == values["base"]
    return by_site, checks, values, columns, duplicate_count


def remove_duplicate(base):
    """Normalize the first extractor version's redundant generated field.

    Claim contains no string values, only fixed object keys, naturals, options,
    and E triples. Its bracket characters therefore delimit JSON arrays.
    The source constructed this field from the same preceding claim lists
    retained in claim_runs; no claim payload is removed from claim_runs.
    """
    target = FIXTURE.with_suffix(".normalizing.json")
    with FIXTURE.open("rb") as source, mmap.mmap(source.fileno(), 0, access=mmap.ACCESS_READ) as data:
        key = b'"preceding_claims":'
        start = data.find(key)
        assert start >= 0 and data.find(key, start + 1) == -1
        first = start + len(key)
        assert data[first:first + 1] == b"["
        depth, end = 0, None
        for token in re.compile(rb"[\[\]]").finditer(data, first):
            depth += 1 if token.group() == b"[" else -1
            if depth == 0:
                end = token.end()
                break
        assert end is not None and data[end:end + 1] == b","
        with target.open("xb") as output:
            os.chmod(target, 0o600)
            for low, high in [(0, start), (end + 1, len(data))]:
                if low:
                    output.write(f'"preceding_claim_count":{base},'.encode())
                for offset in range(low, high, 1024 * 1024):
                    output.write(data[offset:min(offset + 1024 * 1024, high)])
    os.replace(target, FIXTURE)


def pow2_height(n):
    return 1 << max(1, n - 1).bit_length()


def main():
    by_site, checks, values, columns, duplicate_count = scan()
    if duplicate_count:
        remove_duplicate(values["base"])
    layout = {r["name"]: r for r in json.loads((ROOT / "fixtures/k8/kernel-layout.json").read_text())}
    assert all(r["locals"] == 3 and r["constraints"] == 3 for r in layout.values())
    for row in by_site:
        row["isolated_kernel_main_cells"] = (row["madd_rows"] * layout["madd"]["main_width"] +
                                              row["mul_rows"] * layout["mul"]["main_width"])
    total = finish_population({key: sum(r[key] for r in by_site) for key in new_population()})
    total["isolated_kernel_main_cells"] = sum(r["isolated_kernel_main_cells"] for r in by_site)
    log_cells = sum(r["codec_cells"] for r in by_site if r["site"][1] != "K8.equations")
    assert columns == 24086 and values["tau"] == 128
    payload = json.loads((ROOT / "fixtures/k8/payload.json").read_text())
    trits = payload["rounds"][0]["drawn_trits"]
    assert len(trits) == columns * values["tau"] and all(t in (-1, 0, 1) for t in trits)
    calls = (columns + 2) // 2
    # Inherited written-schedule census for non-K8 components.
    hashes = dict(K8=calls, K3b=2281, K1=67, K9=3)
    known = sum(hashes.values())
    claim_read_estimate = (log_cells + 9) // 10
    door_write_estimate = (3 * values["ns"] + 9) // 10
    # G0's K3a and K4.front belong to B; K3b and K4.back can be local to C.
    # Whether the selected layout authenticates these as the literal CL-1
    # stream across B/C is an explicit assumption, not proved by this census.
    prefix_cells = sum(r["codec_cells"] for r in by_site if r["base"] < 532)
    prefix_reads = (prefix_cells + 9) // 10
    raw_prefix_lower_bound = (prefix_cells + 15) // 16
    cells = dict(hash_chips=known * 19893, fixed_hash_main=65792,
                 K8_consumer=calls * (13 + 944) + 3 * columns,
                 K8_column_checks=columns * 18, K8_caller_xors=calls * 4 * 25,
                 all_claim_isolated_kernels=total["isolated_kernel_main_cells"])
    # Hypothetical independent rounding, then an extra power of two motivated
    # by the measured padding-demand cascade. Neither scenario is a bound.
    hash_rows = dict(blake2b_f=(known, 865, 117), blake2b_g=(96 * known, 193, 145),
                     xor64=(20 * known + 4 * calls, 25, 25))
    padding = {}
    for factor in (1, 2):
        heights = {name: factor * pow2_height(count) for name, (count, _, _) in hash_rows.items()}
        padding[str(factor)] = dict(
            heights=heights,
            known_hash_main_cells=65792 + sum(heights[name] * width for name, (_, width, _) in hash_rows.items()),
            illustrative_unbatched_logup_base_cells=6 * 65792 +
            sum(3 * heights[name] * (interactions + 1) for name, (_, _, interactions) in hash_rows.items()))
    result = dict(
        schema=1, instance=values["instance"], fixture_checks=checks,
        fixture_sha256=sha(FIXTURE), fixture_bytes=FIXTURE.stat().st_size,
        populations=by_site, all_claims=total, logged_codec_cells=log_cells,
        columns=columns, hashes_known=hashes, known_compressions=known,
        measured_kernel_layout=layout, derived_unpadded_suballocations=cells,
        derived_unpadded_subtotal=sum(cells.values()),
        padding_scenarios_estimates_not_bounds=padding,
        candidate_transport_estimates=dict(
            cap=16384,
            assumption="literal CL-1 K3a/K4.front claim prefix authenticated across B/C",
            prefix_cells=prefix_cells,
            raw_prefix_hash_lower_bound=raw_prefix_lower_bound,
            known_plus_raw_prefix=known + raw_prefix_lower_bound,
            prefix_only=dict(claim_reads=prefix_reads, door_write=door_write_estimate,
                compressions=known + prefix_reads + door_write_estimate,
                unpadded_main_subtotal=sum(cells.values()) + (prefix_reads + door_write_estimate) * 19893,
                fits=known + prefix_reads + door_write_estimate <= 16384),
            all_logged=dict(claim_reads=claim_read_estimate, door_write=door_write_estimate,
                compressions=known + claim_read_estimate + door_write_estimate,
                unpadded_main_subtotal=sum(cells.values()) + (claim_read_estimate + door_write_estimate) * 19893,
                fits=known + claim_read_estimate + door_write_estimate <= 16384)),
        full_circuit_measured=False, full_chunk_fit_established=False,
        excluded=["equation construction", "claim weight powers", "address routing",
                  "remaining test circuits", "K1/K3b/K9 caller rows", "cut encoding/hashes",
                  "padding and balancing", "LogUp and quotient traces", "LDE"],
        notes=["Counts come from actual generated stored-proof claims.",
               "Kernel widths are measured in CLean; the full add/test layout is absent.",
               "Isolated rows repeat operands; the future shared layout may differ.",
               "Transport is a candidate ten-cell-block layout, an estimate.",
               "No full-chunk Plonky3 witness or proof was generated."],
        source_hashes={name: sha(ROOT / name) for name in
            ["tools/k8_preclaim.lean", "tools/k8_kernel_cost.lean", "tools/k8_measure.py",
             "fixtures/k8/payload.json", "fixtures/k8/draw-words.json"]})
    (ROOT / "fixtures/k8/preclaim-cost.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in
          ["fixture_bytes", "all_claims", "logged_codec_cells", "known_compressions",
           "derived_unpadded_subtotal", "candidate_transport_estimates"]}, indent=2))


if __name__ == "__main__":
    main()
