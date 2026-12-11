# Census evidence

> **In this repo** (imported 7 Nov 2026 from Codex `9fa21be`): the audit of the census theorems is
> in `FlashVerify/Axioms.lean` (Codex's `Census/Axioms.lean` was merged there, not copied), plus the
> lead's `FlashVerify/Census/Total.lean`. `../logs/`, `../interim/` and `../serial-lean` below are
> Codex's build server task folder (`<census-workdir>`), not here.

Generated for step 4.2 at project base `ce0bd8c`, upstream
`9e2bdd8ff5bf9c62f18263d7dac189b0400b260c`. See `docs/census.md` for conclusions.
JSON/CSV are discovery data. Only the propositions in `FlashVerify/Census/`
are Lean theorems; none proves that this entire evidence directory describes
an accepting `executableVerifier` run.

| File | Meaning |
|---|---|
| `inputs/proof-steps.json`, `proof-claim-sites.json`, `proof-summary.json` | Reused M4 `codex-pack/evidence/schedule` output; no new proof-arm extraction |
| `inputs/link-record-entries.json` | Reused M4 link-plan extraction, including the leading RECORD entry (excluded from the chain census) |
| `key-link-steps.{csv,json}` | 43 instances, zero-based chain offsets with exclusive ends; chain numbers 1/2/3; `link = null` outside a model/lookup link |
| `key-link-claims.{csv,json}` | Six named runs; exact body/seat/consumer references; no claim sites in link |
| `key-lookup-parameters.json` | Full literal WfLookup records, including all part/run arrays, for the two key lookups |
| `source-definitions.json` | 70 exact upstream definitions without comments; keyed by path and local name, with line and full-source hash |
| `run-tests.json` | Block, chain, slot, start, seal and end obligations; source-reviewed, not proved |
| `link-evaluated.json`, `key-k14-evaluated.json` | Compiled evaluation of actual link blocks and eight blocks at the stated typed key parameters |
| `openings-evaluated.json` | Written proof/key opening rounds, evaluated in Lean; no public-file success assertion |
| `ownership.{csv,json}` | Every one of 417 instances assigned to a lane, including roundless steps and frames |
| `transcript-cost.{csv,json}` | Python full-row FS allocation, one row per transcript round; hypothetical first-try savings separate |
| `merkle-cost.{csv,json}` | Per-tree opening slots, leaf/internal compressions; expectation and independent-path envelope |
| `size-by-kind.csv`, `size-estimate.{json,md}` | Hash attribution and explicit arithmetic/layout assumptions; estimates only |
| `kernel-measurements.{csv,json}` | Each original theorem body rechecked separately; cumulative profiler type-checking time, process wall time and RSS |
| `axioms.txt` | Output for all 36 new theorem names from `Census.Axioms` |
| `source-manifest.json`, `validation.json` | Source pins, reused-input hashes, cross-representation and mutation checks |
| `build-validation.json` | Successful targeted/default builds, individual audit totals and resource-monitor result |
| `missing-*.json` | Initial uncached import inventories, before small cache repairs; not failed proof attempts |
| `untraced.json` | No untraced/unassigned step instances; explicit unresolved proof bindings and omitted stretch work |

Round entries in key `entry_runs` are
`[name,count,work,msg,roots,answers,drawE,drawNZ,poss,logN,trits,rows]`.
Compiled exports use `[name,[the eleven numeric fields]]`. Entry runs have
explicit repetition counts. Shape tuples are Lean's nested product JSON:
`[depth,[width,[stored,tree]]]`. `open_refs` preserve the source representation:
written `Fmt.Src` is an object with `own` or `given_root`/`given_start`; actual
block `Fmt.TreeSource` is its printed constructor, including carried references.
Stored parts separately give item, salt bytes, draw offset and draw count.
Draw positions are witness-dependent; these are shapes and maximum slots.

`before` names messages, not a list of digest values. Multiple messages can
share a tree. `state_reads`/`state_writes` are source-reviewed subtree lenses;
`none` means no persistent state access/change there, not no validation.
They are not a formal effect system. No K-kind law or state relation was
replaced by this metadata.

To reproduce in the supplied private checkout, first source the environment
from BRIEF.md and set XDG_CACHE_HOME inside this task. Run at most two Lean
processes and keep the whole task under 20 GB. A single Lake command can launch
parallel dependency builds: enforce a process semaphore before using these
commands with an incomplete cache. The supplied task's final default build
uses `LEAN_SYSROOT=../serial-lean` (absolute path), whose private launcher holds
one `flock`; installed tools are untouched. Do not expand a large missing
closure blindly. Per-theorem rechecks already run sequentially.

```sh
lake build FlashVerify.Census.Proof
lake build FlashVerify.Census.Key
lake build FlashVerify.Census.Link
lake build FlashVerify.Census.Draws
lake build FlashVerify.Census.Axioms
lake env lean --tstack=262144 tools/CensusDiscover.lean > ../logs/discover-final.log
python3 - <<'PY'
import json
from pathlib import Path
rows = [json.loads(x) for x in Path('../logs/discover-final.log').read_text().splitlines()
        if x.startswith('[')]
assert len(rows) == 3
for name, row in zip(['link-evaluated', 'openings-evaluated', 'key-k14-evaluated'], rows):
    Path('evidence/census/' + name + '.json').write_text(json.dumps(row, indent=2) + '\n')
PY
python3 tools/census_sources.py
python3 tools/census_size.py
python3 tools/census_merkle.py
python3 tools/census_key_link.py
python3 tools/census_report_size.py
python3 tools/census_validate.py
python3 tools/census_measure.py
```

The size reporter also writes `../interim/1-size.md`; create `../interim/` on
a fresh checkout. `tools/census_generate_ties.py` reproduces `Census/Proof.lean`
from the reused inputs; the other Lean files are maintained source. Generating
a theorem candidate is not checking it. `census_literals.py` reuses the narrow
literal reader from the M4 pack and rejects unsupported syntax.

Raw build, profiler and `/usr/bin/time` logs stay in the task's `../logs/`.
The profiler's `type checking` measures kernel checking of the fresh theorem,
not imports or an independent rebuild of every upstream theorem. Peak RSS is
for the complete process, including imports. No kernel-only RSS claim is made.
The original statements, proof bodies and upstream bodies were not weakened
to obtain the measurements.
