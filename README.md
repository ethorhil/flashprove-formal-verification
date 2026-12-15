# FlashProve verifier circuit in Lean: an unfinished formal verification attempt

> [!WARNING]
> **Status: stopped for now.** Work on this project was paused on 16 November 2026 and is not
> being continued at present. It is unfinished and proves no end result. What follows describes
> the state at the pause.

**This work is unfinished and proves no end result.** From 6 to 16 November 2026 a fleet of AI
agent sessions tried to build a circuit that checks [FlashProve](https://github.com/anthropics/FlashProve)
inference proofs, and to prove in Lean 4 that the circuit accepts only what FlashProve's own
reference verifier accepts. The work was paused on 16 November 2026. The main theorem is stated
but not proved, no kind of check is finished end to end, and the later steps were never started.

## Known issue with the verification statement

A review after the project paused found that **even a circuit that accepts every proof would
satisfy this project's [main statement](FlashVerify/Contract/Statement.lean#L184-L221)**.
It allows either the reference verifier to accept or a BLAKE2b collision to exist anywhere.
There are more possible inputs than hash outputs, so some pair of different inputs must share
a hash. The statement never requires that pair to occur in the run being checked.

This issue is in our circuit verification work. Anthropic's original FlashProve soundness
theorem has no such exception. Before resuming, narrow the exception to collisions between
inputs used in the specific run and revisit the intermediate proofs that rely on it, including
[`stepS`](FlashVerify/Lane/Batch/K10ChunkSound.lean#L239-L250).

## Status at the pause

- **Goal.** One theorem: if the circuit accepts, FlashProve's `executableVerifier` accepts, or
  there is a BLAKE2b collision. Then prove the circuit with Plonky3 and wrap it for Ethereum.
  See [PLAN.md](PLAN.md).
- **How far it got.** The project's own progress audit ([docs/audit/](docs/audit/)) puts the main
  step (4.6, building and proving the 15 kinds of check) at **about 29%, likely between 23% and
  35%**, with **0 of 15 kinds finished end to end**. The steps after it (joining the pieces, the
  main theorem, a first end-to-end proof, the Ethereum wrap) were not started.
- **What is proved and compiles.** About 292,000 lines of Lean in 1,078 files under
  `FlashVerify/`, with no `sorry`: the building blocks (BLAKE2b, field arithmetic, transcript,
  Merkle openings, tables), the contract layer, and rule proofs and circuit pieces for most kinds
  of check. Many of these theorems are conditional: they keep hypotheses that were meant to be
  discharged later.
- **What is not connected.** The pieces are not joined to each other or to the reference
  verifier, most cover one place of many, and about 55 proved facts are not yet used by the proof
  that needs them (audit).
- **What was never started.** The main theorem, the arm integration before it, any end-to-end
  proof, the SP1/Groth16 wrap and the on-chain check.

[STATUS.md](STATUS.md) has the detail, with the audit's figures.

## Target

| Item | Value |
|---|---|
| FlashProve | `github.com/anthropics/FlashProve` at `9e2bdd8ff5bf9c62f18263d7dac189b0400b260c` (public, Apache-2.0), exact-match policy, the stored full-size example |
| Specification | FlashProve's own Lean `executableVerifier`; no specification was written here |
| Lean | `v4.29.1`, Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (FlashProve's pin) |
| CLean | `Verified-zkEVM/clean` at `f3abad7c099e49f847836c1883dd9e7c539f06f9`, backported to Lean v4.29.1, vendored in `vendor/clean/` |

## Folders

| Path | What |
|---|---|
| `FlashVerify/`, `FlashVerify.lean` | the Lean proofs and circuits. `Contract/` holds the statement and the join layer, `Lane/` the per-kind work, `Axioms/` the axiom listings, the rest the building blocks |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | the build configuration |
| `vendor/clean/`, `backport/` | CLean, backported, and the backport as a patch |
| `PLAN.md`, `STATUS.md`, `docs/` | the plan, the state, design documents and results; `docs/audit/` is the progress audit |
| `fixtures/` | data computed from FlashProve's stored example. The build reads `fixtures/k8/` |
| `slice*/`, `forest/` | Rust harnesses that run exported circuit pieces on Plonky3, with their result logs |
| `evidence/census/` | the sizing census behind [docs/census.md](docs/census.md) |
| `tools/` | build helpers, generators for some Lean files, fixture and export scripts, closure listings |

The documents in `docs/` were written during the work and edited for this package: process notes,
who decided or reviewed what, internal commit and branch names, staffing estimates, machine details
and cost figures were removed. They describe plans and states of their dates. Where they disagree with STATUS.md, STATUS.md
holds.

## Build

```bash
git clone <this repository> flashprove-formal-verification
cd flashprove-formal-verification
tools/fetch-upstream.sh             # FlashProve at the pin, into ../upstream/FlashProve
lake exe cache get                  # prebuilt Mathlib
lake build $(tools/all-modules)     # every module of FlashVerify
```

`lakefile.lean` expects FlashProve's Lean library next to this repository, at
`../upstream/FlashProve/lean`. Plain `lake build` builds only what `FlashVerify.lean` imports;
`tools/all-modules` lists every module except the two in `tools/known-breaks`, which need a
fixture file that is not in this package.

**Machine.** The modules of this repository built on a machine with 8 threads and 30 GiB of
memory (figures below). They import a large part of FlashProve's Lean library, and Lake has to
compile that first. That part needs a large machine: upstream reports 4 h 26 min on 84 cores with
960 GiB for its full check, and one module peaking at 48.6 GiB
([docs/step0-report.md](docs/step0-report.md), section 3).

## What was checked for this package

Done on 11 December 2026 on a build server with 8 threads and 30 GiB of memory (Linux), in a
fresh `git clone`. The records are in [docs/package-check/](docs/package-check/). The package was
checked twice: when it was first assembled, and again after references to the project's internal
process were removed from the Lean comments and the documents
([record](docs/package-check/comment-cleanup-check.md)). The figures below are from the second
check, which built the Lean files as they are here.

- `tools/fetch-upstream.sh` cloned FlashProve at the pin from GitHub.
- `lake exe cache get` resolved `lake-manifest.json` without changing it and downloaded Mathlib's
  prebuilt files.
- `lake build $(tools/all-modules)` (1,077 targets) completed successfully. It compiled from
  source all 1,077 listed modules of `FlashVerify` and the 92 modules of `vendor/clean` that they
  import. Wall time 1 h 31 min; the largest compiler process peaked at 15.2 GB. (The first check:
  1 h 43 min, with another build sharing the machine.)
- The build printed no error and no "declaration uses `sorry`" warning. Its 11,483
  `#print axioms` results for this repository name no axiom other than `propext`,
  `Classical.choice` and `Quot.sound`. It printed 1,513 linter warnings for `FlashVerify`
  (unused `simp` arguments, unused variables and the like), which were left as they are.
- Every Lean file in this package (1,329) was compared with commit `6865ab4c` of the private
  working repository, using `tools/lean_code_text.py`, which sets comments aside: 914 files are
  byte-identical, 415 differ in comments only, none differs in code. The lines of code that hold
  a string literal are the same in every file. The working repository is private, so this
  comparison cannot be repeated from the package alone.

What was not built or run:

- **FlashProve's Lean library was not compiled from source for this check.** Its compiled files
  came from a build of the same pin made on the same server in November 2026. Lake checked them
  against the freshly cloned sources and reused them, and rebuilt none.
- The two modules in `tools/known-breaks`.
- The modules of `vendor/clean` that `FlashVerify` does not import. One of them, CLean's own test
  file `vendor/clean/Clean/Utils/Test/TestCircuitProofStart.lean`, contains `sorry`.
- The Rust harnesses, the scripts in `tools/` other than `all-modules` and `fetch-upstream.sh`,
  and the audit's scoring scripts.
- Each build ran on a preliminary commit that held the Lean files, the build configuration,
  `vendor/` and the two fixture files the build reads, all with the same content as here. The
  check records and the paragraphs that report them were added afterwards, so the commit hashes
  in the job logs are not commits of this repository.

## Limits

- Nothing here says anything verified about FlashProve or about a circuit for it. The proofs in
  this tree are partial steps toward a theorem that does not exist yet.
- The audit figures are judgement scores by one agent session under a fixed rubric, with a stated
  range of about ±6 points. They were not re-derived for this package.
- The Plonky3 harness runs ("tested" in the documents) are recorded in the result logs under
  `slice*/results/` and `forest/results/`. They were not re-run for this package.
- FlashProve's own limits carry over (exact-match policy only, the integer model, one commitment
  and one proof at a time); see [docs/step0-report.md](docs/step0-report.md), section 1.
- Comments in the Lean files were written by agents during the work. References to the project's
  internal process (decision records, working notes, session names, internal commits and branches)
  were removed from them for this package. Where such a reference carried context, a comment may
  now read tersely. Labels of work pieces (for example `K3-7`, `HA-1`, `RC-2`) remain as names.

## License

Apache License 2.0, see [LICENSE](LICENSE); third-party material is listed in [NOTICE](NOTICE).
FlashProve itself (Apache-2.0) is fetched at build time and not included. `vendor/clean/` is a
modified copy of [CLean](https://github.com/Verified-zkEVM/clean) (MIT, licence text in
`vendor/clean/LICENSE`). Mathlib (Apache-2.0) is fetched at build time.
