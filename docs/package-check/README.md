# Package check, 11 December 2026

Records of the build described in the top-level README under "What was checked for this package".

| File | What |
|---|---|
| `job-log.txt` | the steps of the job with times, exit codes, wall time and peak memory. The working folder is shown as `<workdir>` |
| `built-modules.txt` | every "Built" line of the Lake log: 1,077 `FlashVerify` modules and 92 `vendor/clean` modules, with compile times |

The commit hash in `job-log.txt` is a preliminary commit that held the Lean files, the build
configuration, `vendor/` and the fixture files `fixtures/k8/draw-words.json` and
`fixtures/k8/payload.json`. It is not in this repository's history.

The full Lake log (about 110,000 `#print axioms` lines, most of them replayed from FlashProve's
library) is not kept here.
