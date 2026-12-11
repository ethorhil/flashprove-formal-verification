"""Measure CL-1e's every-E3 split of the stored 532-claim B/C prefix.

Requires ijson==3.4.0.post0. First run k8_bc_skeleton.lean into ../out/
bc-skeleton.json. This tool reads preclaim.json without modifying its symlink
target. It checks every skeleton cell against three public-plan reconstructions,
round-trips every claim through the split, and records payload fingerprints.
No AIR/proof or exact cut-core layout is claimed by these runtime checks.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct

import ijson

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT.parent / "upstream/FlashProve"
P = 18446744069414584321
EXPECTED_SHA = "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2"


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as source:
        for b in iter(lambda: source.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def packed(cells):
    assert all(type(c) is int and 0 <= c < P for c in cells)
    return b"".join(struct.pack("<Q", c) for c in cells)


def split_claim(claim):
    """Return literal CL-1 cells, skeleton/value projection, and position mask.

    Run2.w0 is a Nat in the pinned codec, not an E3. These 532 claims have no
    runs, so the handoff's ambiguous mention of w0 has zero effect here.
    """
    assert set(claim) == {"eqFirst", "form", "runs"}
    form = claim["form"]
    assert set(form) == {"const", "ents", "slots"}
    assert claim["eqFirst"] is None and claim["runs"] == []
    cells, mask, fields = [], [], Counter()

    def put(name, values, value=False):
        if value:
            assert len(values) == 3
        packed(values)  # Canonical numbers/E3 coordinates, no silent reduction.
        cells.extend(values)
        mask.extend([value] * len(values))
        fields[name] += len(values)

    put("skeleton.eqFirst", [0])
    put("skeleton.counts", [len(form["ents"]), len(form["slots"]), 0])
    put("value.const", form["const"], True)
    for ent in form["ents"]:
        assert set(ent) == {"tree", "row", "idx", "coef"}
        for name in ("tree", "row", "idx"):
            put("skeleton.ent." + name, [ent[name]])
        put("value.ent.coef", ent["coef"], True)
    for slot, coef in form["slots"]:
        put("skeleton.slot.number", [slot])
        put("value.slot.coef", coef, True)
    skel = [c for c, value in zip(cells, mask) if not value]
    vals = [c for c, value in zip(cells, mask) if value]
    assert len(cells) == 7 + 6 * len(form["ents"]) + 4 * len(form["slots"])
    # Interleave both streams in the original CL-1 positions, without loss.
    si, vi = iter(skel), iter(vals)
    rebuilt = [next(vi) if value else next(si) for value in mask]
    assert rebuilt == cells
    assert next(si, None) is None and next(vi, None) is None
    return cells, skel, vals, fields


def prefix_claims(fixture):
    result = []
    expected = [([1, "objects"], 0, 81), ([1, "guests"], 81, 0),
                ([2, "front"], 81, 451)]
    with fixture.open("rb") as source:
        runs = ijson.items(source, "claim_runs.item")
        for site, base, count in expected:
            run = next(runs)
            assert run["site"] == site and run["base"] == base
            assert len(run["claims"]) == count
            result.extend((site, claim) for claim in run["claims"])
    assert len(result) == 532
    return result


def measure(audit_file):
    fixture = ROOT / "fixtures/k8/preclaim.json"
    assert sha(fixture) == EXPECTED_SHA, "unexpected stored-proof fixture"
    old = json.loads((ROOT / "fixtures/k8/preclaim-cost.json").read_text())
    assert old["fixture_sha256"] == EXPECTED_SHA
    cases = json.loads(audit_file.read_text())["cases"]
    assert len(cases) == 3
    claims = prefix_claims(fixture)
    assert all(len(c["skeletons"]) == len(c["values"]) == len(claims) for c in cases)
    all_fields, sites = Counter(), {}
    all_cells, all_skel, all_vals = [], [], []
    changed = [0] * len(cases)
    for i, (site, cl) in enumerate(claims):
        cells, skel, vals, fields = split_claim(cl)
        for j, case in enumerate(cases):
            assert skel == case["skeletons"][i], f"skeleton mismatch: claim {i}, case {j}"
            assert len(vals) == len(case["values"][i])
            changed[j] += sum(x != y for x, y in zip(vals, case["values"][i]))
        all_fields.update(fields)
        all_cells.extend(cells)
        all_skel.extend(skel)
        all_vals.extend(vals)
        name = "K3a.objects" if site[0] == 1 else "K4.front"
        row = sites.setdefault(name, Counter())
        row.update(claims=1, codec_cells=len(cells), skeleton_cells=len(skel), value_cells=len(vals))
    # Different inputs must exercise different values; equal skeletons alone
    # could otherwise be an accidentally duplicated reconstruction.
    synthetic_changes = [sum(x != y for xs, ys in zip(cases[0]["values"], c["values"])
                             for x, y in zip(xs, ys)) for c in cases[1:]]
    assert all(changed) and all(synthetic_changes)
    assert len(all_cells) == 84124 and len(all_vals) == 44475 and len(all_skel) == 39649
    assert sum(all_fields.values()) == len(all_cells)
    blob = packed(all_vals)
    # Existing absorb: 16-byte label + 32-byte previous digest + 10*8
    # payload bytes = exactly one 128-byte BLAKE2b block. Pad the last
    # five data cells; bind the true length/count in the cut/handle.
    blocks, tail = divmod(len(all_vals), 10)
    padded_blocks = blocks + bool(tail)
    padded = blob + bytes((10 - tail) % 10 * 8)
    assert len(padded) == padded_blocks * 80
    assert 16 + 32 + 80 == 128
    known = old["known_compressions"]
    door = old["candidate_transport_estimates"]["prefix_only"]["door_write"]
    assert known == 14395 and door == 1218
    # 12,177 cells = 4,059 E3 door entries in this instance, not the
    # approximate two-sided 1.54k number from the flat-blob contract.
    with fixture.open("rb") as source:
        for path, event, value in ijson.parse(source):
            if path == "checkpoint.preclaim.F.ns" and event == "number":
                ns = value
                break
        else:
            raise AssertionError("missing slot count")
    assert 3 * ns == 12177 and (3 * ns + 9) // 10 == door
    result = {
        "schema": 1, "instance": old["instance"], "split": "CL-1e: all E3 coordinates are values",
        "fixture_sha256": EXPECTED_SHA, "claims": 532, "sites": sites,
        "codec_cells": len(all_cells), "skeleton_cells": len(all_skel),
        "value_elements_E3": len(all_vals) // 3,
        "value_cells": len(all_vals), "value_bytes": len(blob), "field_cells": all_fields,
        "codec_cells_sha256": hashlib.sha256(packed(all_cells)).hexdigest(),
        "skeleton_cells_sha256": hashlib.sha256(packed(all_skel)).hexdigest(),
        "value_bytes_sha256": hashlib.sha256(blob).hexdigest(),
        "plan_audit": {"status": "tested; not a universal theorem", "cases": len(cases),
            "all_skeleton_cells_compared_per_case": len(all_skel),
            "skeleton_mismatches": 0, "prover_dependent_skeleton_fields_found": [],
            "extra_value_cells_required": 0,
            "value_coordinate_changes_vs_stored": changed,
            "value_coordinate_changes_vs_first_synthetic": synthetic_changes,
            "proof_read_by_reconstruction": False,
            "messages_coins_tokens": [{k: c[k] for k in ("sent", "coin", "token")} for c in cases]},
        "absorb_allocation": {"status": "derived from measured value length and existing allocation",
            "blake2b_block_bytes": 128, "label_bytes": 16, "previous_digest_bytes": 32,
            "data_cells_per_block": 10, "full_blocks": blocks, "tail_data_cells": tail,
            "final_zero_pad_cells": (10 - tail) % 10, "padded_payload_bytes": len(padded),
            "write_in_B_compressions": padded_blocks, "read_in_C_compressions": padded_blocks,
            "both_sides_compressions": 2 * padded_blocks,
            "closure": "candidate zero-padded final absorb, with true length bound; not yet CL-1e AIR"},
        "chunk_C": {"cap": 16384, "known_compressions": known,
            "known_status": "inherited census; not full chunk export",
            "value_read_compressions": padded_blocks,
            "known_plus_value_read": known + padded_blocks,
            "door_cells": 3 * ns, "door_write_compressions": door,
            "door_status": "estimated ten-cell absorb layout; length measured",
            "cut_in_compressions": None, "cut_out_compressions": None,
            "cut_status": "unmeasured: K8-7 gives no selected core encoding/size",
            "subtotal_excluding_cut_digests": known + padded_blocks + door,
            "subtotal_over_cap": known + padded_blocks + door - 16384,
            "exact_total_compressions": None,
            "exact_total_formula": f"{known + padded_blocks + door} + cut_in + cut_out",
            "fits": False,
            "minimum_over_cap_before_door_or_cut_estimates": known + padded_blocks - 16384},
        "notes": ["Counts include constant and challenge-derived E3s under the exact requested split.",
            "No Run2 occurs: coef, w and Nat w0 all have zero population here.",
            "K3b/K4-back stay local to C and are excluded from the boundary blob.",
            "Only one stored proof is used; compare three plan-only fabricated replays instead.",
            "The known subtotal omits unfinished circuits; this is not a measured full C AIR."],
        "source_hashes": {name: sha(ROOT / name) for name in
            ("tools/k8_bc_values.py", "tools/k8_bc_skeleton.lean", "FlashVerify/Lane/Batch/Claims.lean",
             "FlashVerify/Lane/Batch/Codec.lean", "FlashVerify/Log/Absorb.lean",
             "fixtures/k8/preclaim-cost.json")},
        "public_input_hashes": {name: sha(UPSTREAM / "examples/full-size/config" / name)
                                for name in ("policy.txt", "layout.txt", "KL.bin")},
        "upstream_source_hashes": {name: sha(UPSTREAM / "lean" / name) for name in
            ("Johnson/Desc/First/Look/Via/Via.lean", "Johnson/Desc/First/Look/Via/Rounds.lean",
             "Johnson/Desc/Part/MaskedSum4.lean", "Johnson/Desc/First/K4/AtC.lean",
             "OnBytes/Desc/First/K4/Plain.lean", "OnBytes/Desc/First/K4/Claims.lean",
             "OnBytes/Model/LayerForms.lean", "OnBytes/Model/Hide.lean",
             "OnBytes/Model/Psc.lean", "OnBytes/Model/Trees.lean")},
    }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, default=ROOT.parent / "out/bc-skeleton.json")
    parser.add_argument("--check", action="store_true", help="compare the existing JSON without writing")
    args = parser.parse_args()
    result = measure(args.audit)
    output = ROOT / "fixtures/k8/bc-values.json"
    if args.check:
        assert json.loads(output.read_text()) == result, "measurement JSON is stale"
    else:
        output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("claims", "skeleton_cells", "value_cells", "value_bytes",
                                           "absorb_allocation", "chunk_C")}, indent=2))
    print("PASS: every codec cell classified; all three plan skeletons and split round-trips match")


if __name__ == "__main__":
    main()
