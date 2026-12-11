# Check of the comment and document cleanup, 11 December 2026

A second pass over this package removed references to the project's internal process from the
comments of the Lean files and from the documents: numbered decision records, who decided,
reviewed or was to do what, session and model names, internal commit ids and branch names, machine
talk, and citations of working notes that are not in the package. This file records what was
changed and how it was checked. The first check of the package is in [README.md](README.md).

## What changed

| | Files |
|---|---|
| Lean files with edited comments (`FlashVerify/` 403, `tools/` and `slice-k5/` 12) | 415 |
| Documents (`PLAN.md`, `STATUS.md`, `README.md`, `docs/*.md`, four notes beside data) | 29 |
| Comments or docstrings in two Python tools and one list of root names | 3 |

No Lean code and no string literal was changed. `vendor/`, `backport/`, `docs/audit/`, the build
configuration and the two earlier records in this folder were not touched.

## 1. Lean code is unchanged

Every Lean file of the package (1,329) was compared with commit `6865ab4c` of the private working
repository using `tools/lean_code_text.py compare`, which sets comments aside:

- 914 files are byte-identical;
- 415 differ in comments only;
- none differs in code.

Checked separately: the code lines that hold a string literal (4,080 lines) are the same, line for
line, in all 1,329 files; and for every changed file, the sequence of code tokens with each comment
replaced by a space is the same. No declaration docstring was added, removed or left empty; one one-line module comment and three
line comments that held only a process reference were deleted.
`lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, `FlashVerify.lean`, `vendor/`, `backport/`
and the two fixture files the build reads are byte-identical to `6865ab4c`.

## 2. Scan before and after

Lines of Lean comments (1,120 files outside `vendor/`) and of the documents (26 files: `PLAN.md`,
`STATUS.md`, `README.md`, `docs/*.md`) that match a group of search patterns. The patterns are
broad on purpose, so most groups also catch technical words; the last column says what the
remaining matches are.

| Group | Lean before | Lean after | Docs before | Docs after | What remains |
|---|---|---|---|---|---|
| numbered decision records ("ruling N") | 410 | 0 | 4 | 0 | |
| "lead" | 201 | 37 | 6 | 3 | the sumcheck's lead term and variables named `lead` |
| seat, owner, hand-off, assignment | 488 | 341 | 56 | 8 | `seat` as the protocol's state field (`seat.put`, `.lay`), hand-off of data between chunks |
| agent and session names | 48 | 0 | 30 | 14 | the verifier's "session" (a set of files) in `merkle-design.md`; "agent" in README, STATUS and PLAN where it describes how the work was done |
| model names | 47 | 0 | 37 | 0 | |
| paths of working notes | 2 | 0 | 0 | 0 | |
| machines | 53 | 2 | 36 | 16 | "spot's name" (a protocol term); hardware of the recorded measurements in the result documents |
| commit ids | 104 | 14 | 131 | 23 | the public pins of FlashProve (`9e2bdd8f`), CLean (`f3abad7`), Mathlib and Plonky3; the source commit `6865ab4c` named as the base of the comparison; two file checksums |
| branch and merge words | 315 | 211 | 45 | 33 | branches of a case split, Merkle branches, merge of sorted lists, "gate" as a circuit term |
| cited files that are not in the package | 201 | 8 | 27 | 12 | upstream FlashProve files (`docs/format/FORMAT.md`), output paths of generator scripts |
| other process words (gate, audit, review, status, TODO) | 444 | 206 | 89 | 71 | circuit gates, the axiom audit files, status of a proof |
| dates | 226 | 4 | 200 | 68 | status dates in `Contract/Ledger.lean`; dates of documents and measurements |
| any group | 1,944 | 823 | 567 | 236 | |

A second, narrower set of patterns was run over the Lean comments after the first pass, for kinds
the first set had missed:

| Group | Before | After | What remains |
|---|---|---|---|
| branch names (`lane/…`, `draft/…`) | 99 | 0 | |
| "on main", "on this branch" | 54 | 3 | "main tables" (twice), a branch of a case split |
| work-item cards, registers, note citations | 128 | 0 | |
| assignment words (unowned, approved, owner of record) | 81 | 0 | |
| names of note files that are not in the package | 225 | 0 | |
| name of an earlier private project | 2 | 0 | |

Left on purpose:

- Labels of work pieces (`K3-7`, `HA-1`, `RC-2`, `SW-3d`, `K12-CI` and the like), step numbers
  ("4.6", "4.7") and FORMAT rule labels (`R4.9`). They are names used across files, and several
  are defined in `docs/`.
- The names of the parts of the work (Head, Batch, Lookup, Layers, Enc, Prox, Front, Composition)
  and the word "lane" for them. They are folder and namespace names (`Lane/Prox`).
- Identifiers and string literals, because changing them is a code change: names such as
  `Handover`, `SeatOk` or `Hand336`, the "owner" fields of the census data, and three string
  literals in fixture generators that name the machine a fixture was made on.
- "PROVED, NOT WIRED", "open", "parked", TODO and similar state words. They describe the state of
  the proof.
- Statements that were already out of date at `6865ab4c` (a "not wired" or "unchecked" note on a
  piece that was finished later, a few line numbers that cite other files). The cleanup removed
  process references; it did not re-verify every technical claim in the comments. Where a comment
  disagrees with the code or with STATUS.md, the code and STATUS.md hold.
- `docs/audit/` (published as it is) and the earlier records in this folder.

Line citations of the form `File.lean:123` were re-pointed where the cleanup moved the cited line;
one citation needed it.

## 3. Rebuild

Run on 11 December 2026 on the same build server (8 threads, 30 GiB, Linux), from a fresh
`git clone`, with the commands of the top-level README. Nothing else was building on the machine.

- `tools/fetch-upstream.sh` cloned FlashProve at the pin; `lake exe cache get` exited 0 and left
  the working tree unchanged.
- `lake build $(tools/all-modules)` (1,077 targets) exited 0: "Build completed successfully
  (37278 jobs)". Wall time 1 h 31 min; the largest compiler process peaked at 15.2 GB.
- Compiled from source: all 1,077 listed modules of `FlashVerify` and the 92 modules of
  `vendor/clean` they import, the same set as in the first check.
- No error, no "declaration uses `sorry`" warning, no `sorryAx`. The 11,483 `#print axioms`
  results for this repository name only `propext`, `Quot.sound` and `Classical.choice`, as before.
  1,513 linter warnings for `FlashVerify`, as before.
- FlashProve's own library was again not compiled from source: its compiled files came from the
  build of the same pin made on this server in November 2026, and Lake reused them.

| File | What |
|---|---|
| `job-log-2.txt` | the steps of the job with times, exit codes, wall time, peak memory and the counts above. The working folder is shown as `<workdir>` |
| `built-modules-2.txt` | every "Built" line of the Lake log, with compile times |

The commit hash in `job-log-2.txt` is a preliminary commit. It held the same Lean files, build
configuration, `vendor/`, `backport/` and fixture files as this repository's commit; this file,
the two files of the table, the paragraphs of the top-level README that report this check and
one sentence of `docs/lean-pitfalls.md` were changed afterwards. It is not in this repository's
history. The final content was then cloned fresh on the same server (from a commit with the same
git tree as this repository's commit): the Lean files, `vendor/`, `backport/`, the build
configuration and the two fixture files have the same git tree hashes as in the preliminary
commit, and a build there on top of the first build's output recompiled no `FlashVerify` module.
