# Status at the pause (16 November 2026)

This file says how far the work got. The figures come from the project's own progress audit
([docs/audit/](docs/audit/), measured at commit `6865ab4c` of the working repository, which is the
state packaged here) and from counts anyone can repeat on this tree. Nothing here is a verified
result about FlashProve.

## The goal

One Lean theorem: *if our circuit accepts, then FlashProve's own reference verifier
(`executableVerifier`) accepts for the same commitment, prompt and output, or someone has found a
BLAKE2b collision.* Chained with FlashProve's own soundness theorem, one Lean kernel would check
the whole argument. The circuit would then be proved with Plonky3 and wrapped for Ethereum.
The plan is in [PLAN.md](PLAN.md); the exact statement is `MainStatementB` in
[FlashVerify/Contract/Statement.lean](FlashVerify/Contract/Statement.lean), described in
[docs/contract.md](docs/contract.md).

**That theorem is not proved.** `MainStatementB` is a definition (a statement). The tree contains a
generic composition lemma (`mainStatementB_ofList` in `FlashVerify/Contract/LaneBnd.lean`) that
would give the statement from a front piece and a list of per-block "duties", but the duties it
needs do not exist yet in unconditional form. A draft of the top theorem existed only on a side
branch of the working repository and is not part of this package.

## The steps and where each stands

| Step | What | State |
|---|---|---|
| 0 | Pin the target | done ([docs/step0-report.md](docs/step0-report.md)) |
| 1 | Three feasibility tests | done; the Ethereum test ran SP1's executor only (no SP1 proof, no Groth16, no on-chain check) |
| 2 | Map the verifier, one vertical slice | mostly done ([docs/verifier-map.md](docs/verifier-map.md), [docs/slice-vertex.md](docs/slice-vertex.md)) |
| 3 | Building blocks with proofs | done for what was needed so far |
| 4.0–4.5 | Contract, census, composition rules, front tests, pilot | done |
| **4.6** | **Build and prove all 15 kinds of check, in six lanes** | **about 29% (audit; likely range 23–35%)** |
| 4.7 | Plug the lanes' pieces into the three arms of the verifier | not started (a design note exists: [docs/step4-7-design.md](docs/step4-7-design.md)) |
| 4.8 | The main theorem | not started |
| 5 | First end-to-end proof, wrapped and checked as Ethereum would | not started |
| 6 | Cost tuning at full size | not started |

The project's own status note of 15 November ([docs/cutoff-report-2026-11-15.md](docs/cutoff-report-2026-11-15.md))
put step 4.6 at about 45%. The audit, made independently on the same day with a stricter measure,
put the same state at 26%, and at 29% one working day later. The audit is the figure to use.

## Step 4.6 in the audit's terms

The reference verifier performs 15 kinds of check (K1 to K15) over 417 steps. A kind counts as
finished only when it has climbed six rungs. Share done per rung at the pause (audit, 16 Nov):

| Rung | Meaning | Done |
|---|---|---|
| 1 Rule proofs | each small check is proved to match the reference verifier | 86% |
| 2 Piece built | the check exists as a piece of the circuit with its own soundness proof | 41% |
| 3 Coverage | that proof is instantiated at every place the check occurs | 30% |
| 4 Assumptions paid off | every hypothesis of the piece is proved and connected to its user | 15% |
| 5 Joins its neighbours | the piece is proved against the shared boundary format | 11% |
| 6 Exported and test-run | exported, run on the real stored proof, tampered inputs rejected | 27% |

Other facts from the same audit:

- **Kinds finished end to end: 0 of 15.**
- Kinds with a built piece on the main branch: 11 of 15. K8, K9, K14 and K15 have none.
- Kinds with a join proof: 5, and every one of them still has open hypotheses and no user.
- Pieces with an export theorem: 13. Pieces exported, run and negative-tested: 4 (plus one honest run).
- About 230 assumption items were listed per kind: about 18 fully closed, about 55 proved but not
  connected to the proof that needs them, the rest open.
- Per lane: Head and reply 41%, Layers 38%, Encoding 35%, Lookup and range 26%, Batch and close 26%,
  Proximity and link 21%.

## What is proved and compiles

Counted on this tree (see README.md for how the build was checked):

- 1,078 Lean files under `FlashVerify/`, about 292,000 lines, about 13,500 `theorem`/`lemma`
  declarations.
- No `sorry`, no `axiom` declaration and no `native_decide` in `FlashVerify/`.
- `FlashVerify/Axioms.lean` and `FlashVerify/Axioms/` hold about 11,700 `#print axioms` lines that
  print the axioms each listed theorem depends on.

What these proofs cover:

- **Building blocks** (PLAN.md step 3 lists theorem names): BLAKE2b compression and salted hashing,
  Goldilocks cubic-extension arithmetic, transcript draws and proof-of-work checks, Merkle forest
  openings, fixed function tables and token-indexed reads, each stated against FlashProve's own
  Lean definitions.
- **The contract layer** (`FlashVerify/Contract/`): the statement, the state relation, chunking with
  digest joins, the shared boundary between blocks.
- **Per-kind work** (`FlashVerify/Lane/`): rule proofs for most kinds, circuit pieces for 11 kinds.

"Compiles with no `sorry`" is weaker than it sounds. Many of these theorems are **conditional**:
they carry hypotheses (the project calls them premises) that another proof was meant to discharge.
A large part of the remaining work was exactly that connecting, and the audit counts it as rung 4.
A theorem in this tree therefore proves what its statement says, hypotheses included, and no more.

## What is not connected

- The per-kind pieces are not joined to each other. The shared boundary they join on landed on the
  main branch only on the last working day, and the five join proofs that use it are conditional.
- Most pieces cover one place of their kind, not all places (K1: 1 of 60, K2: 1 of 25, K3: 3 of 52,
  K4: 1 of 12, K12: 1 of 9).
- The pieces are not tied to the three arms of the reference verifier (step 4.7).
- Ensemble completeness (honest proofs are accepted) has no theorem.

## What was never started

- Steps 4.7 and 4.8: arm integration and the main theorem.
- Step 5: proving the stored full-size example end to end, our own proof inside SP1, a real SP1
  proof, the Groth16 wrap, the on-chain check, and the negative tests on the whole.
- Step 6: cost tuning.
- A circuit piece for K8, K9, K14 or K15: most of their rule proofs exist, no piece is built
  (K14 and K15 saw rule proofs only).
- A check of the final composed theorem together with FlashProve's `sound` in one build.

## What this package leaves out

The working repository also held the agents' process files: instructions, status logs, hand-offs,
numbered decision records, progress notes, a register of open obligations, working notes per part
of the work, and build and cloud tooling. They are not here.

The comments in the Lean files and the documents in `docs/` used to cite those files, and named
the sessions, internal commits and branches a piece came from. These references were removed in a
separate pass over comments and documents; no Lean code changed (README, "What was checked").
Where a comment leaned on a working note for a detail, the citation is gone and the detail is not
in this package. Labels of work pieces such as `K3-7`, `HA-1` or `RC-2` were kept as names.
