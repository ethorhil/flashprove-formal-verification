# Plan: a trustworthy FlashProve verifier circuit in CLean

**Goal.** Take a FlashProve inference proof and produce a small proof that Ethereum
can check. That small proof says: "FlashProve's verifier accepts this output for
this model and prompt". The circuit is written and proved in CLean (Lean), so we
trust a theorem, not hand-written constraints.

**Target.** `github.com/anthropics/FlashProve` at `9e2bdd8f`, exact-match policy,
at full size from the start (Maverick shape; the stored request has a prompt of 24 tokens and
1,001 checked output tokens, 1,025 together, pinned in Lean as `Front.promptLen`/`outputLen`). There is no small-example
stage: FlashProve's Lean verifier accepts only the full-size public files
([docs/verifier-map.md](docs/verifier-map.md)). Details and evidence:
[docs/step0-report.md](docs/step0-report.md).

## The idea in four layers

1. **Spec.** FlashProve's own Lean `executableVerifier`. It is proved equal to
   `leanVerifier`, which carries FlashProve's soundness theorem. We write no spec
   of our own, and the C++ verifier is not trusted.
2. **Circuit.** CLean components (BLAKE2b, Goldilocks E3 arithmetic, table lookups,
   transcript draws) in one fixed layout. The verifier's schedule is fixed by the
   public files, so no VM is needed. The parsed proof is the circuit's private
   input.
3. **Theorem.** "If the circuit accepts, `executableVerifier` accepts." Chained
   with upstream's `sound`, all of it is checked by one Lean kernel.
4. **Delivery.** Plonky3 proves the circuit. The Plonky3 verifier runs inside SP1,
   and SP1's Groth16 proof is checked on Ethereum (~250–300k gas). This is reuse,
   not a new wrapper.

## Steps

Rough effort for one experienced person with agent help. These are not dates.
Confidence is low until step 1 is done.

### 0. Pin the target — done 6 Nov 2026
See [docs/step0-report.md](docs/step0-report.md).

### 1. Three feasibility tests — done 6 Nov 2026 (the Ethereum test ran the executor only)
These test the things that could stop the project, before building anything big.
- **Lean toolchain — passed 6 Nov 2026** ([docs/lean-probe-results.md](docs/lean-probe-results.md)).
  FlashProve's `executableVerifier` closure built in 20 min (peak 20 GB). 185 of
  208 CLean files, including the AIR layer, BLAKE3 and the Plonky3 printer,
  compile on Lean 4.29.1 with a small patch.
  - **Joint import — done** (commit `1e0c836`): FlashProve's definitions and the
    backported CLean build in one Lean 4.29.1 project.
  - **`native_decide` — avoided.** `Clean/Utils/Primes.lean` still uses it and is in
    the build closure (through `Clean.Types.U64`), but no audited theorem depends on
    it: `FlashVerify/Axioms.lean` shows no `Lean.ofReduceBool`. Goldilocks primality
    comes from FlashProve's own kernel-checked `Code.pGold_prime` (Lucas test).
- **Cost — passed 6 Nov 2026** ([docs/blake2b-cost-results.md](docs/blake2b-cost-results.md)).
  A CLean BLAKE2b ensemble, exported by CLean's own tools with no adapter, proves
  1,024–16,384 compressions. Prove time is linear at about 24.5 ms per
  compression, the same speed as the earlier hand-written circuit; proofs are
  1.8 MB and tampering is rejected. By the test's extrapolation the full-size
  BLAKE2b work costs about as much to prove as the SP1 route, not less.
  **Finding:** CLean's verified gadgets use old-style lookups that its exporter
  rejects; a proved converter is now on the critical path.
- **Ethereum — tested with SP1's executor only, 6 Nov 2026** ([docs/sp1-wrapper-results.md](docs/sp1-wrapper-results.md)).
  The earlier study's real 3.4 MB Plonky3 proof verifies inside the SP1 6.8.1
  executor in 475M instructions; tampered proofs
  are rejected. **Not done:** our own proof inside SP1, a real SP1 proof, the
  Groth16 wrapping and an `eth_call` check.

### 2. De-risk the main theorem (about 2–3 weeks) — started 6 Nov 2026
1. **Map `executableVerifier` — done** ([docs/verifier-map.md](docs/verifier-map.md)).
   It is the only concrete layer fully tied to FlashProve's soundness; no flatter
   proved layer exists. The schedule is fixed by the public files. The work is
   front tests, decoding, 12 results and three arms; the arms are chain replay,
   Merkle forests and a fold over blocks of 15 kinds. **The Lean verifier accepts
   only at full size**: there is no small end-to-end case.
2. **Architecture — decided:** a fixed layout specialised to the pinned
   full-size public files, one gadget per block kind, and a per-block refinement
   lemma against FlashProve's own `decide`. Not a VM. **Re-estimate:** step 4 is
   roughly 6–18 months of agent-heavy work (low confidence), not 6–12 weeks.
3. **Vertical slice — in progress** ([docs/slice-vertex.md](docs/slice-vertex.md)):
   one Merkle vertex hash (`vertexW`, through `Fmt.oracle`) as an exportable CLean
   circuit, proved equal to FlashProve's definition in one Lean 4.29.1
   environment, proved on Plonky3, and checked against the full-size proof. It
   also measures proof effort per line of FlashProve definition.
   - **Proved:** BLAKE2b G, round, compression and padding (`1e52b81`–`9eba59d`);
     byte layer `Bytes.formatHash_vertex` (`f21fca5`); vertex circuit
     `Vertex.soundness`/`completeness` and `Vertex.spec_vertexW` against
     `vertexW (HO Fmt.oracle)` (`cb2dbc0`); exportable ensemble `Slice.soundness`
     (`32459a3`).
   - **Tested:** Plonky3 proves 103 real vertex hashes from `examples/full-size`
     (accepted); a changed trace cell and a changed public digest are both
     rejected by the verifier. Proof 36 MB (one 14k-column row per vertex).
   - **Measured:** about 8 Lean lines per line of FlashProve definition; see
     docs/slice-vertex.md.
   - **Not done:** ensemble completeness (no CLean theorem for it yet).

### 3. Building blocks with proofs (about 4–6 weeks) — started 6 Nov 2026
Each block is a CLean circuit with soundness and completeness proofs, stated
against FlashProve's own Lean definitions where they exist. Status (theorem → commit):
- **BLAKE2b compression — proved** (`Compress.soundness`/`completeness`, `b053880`),
  and the vertex hash (`Vertex.spec_vertexW`, `cb2dbc0`). **Salted hash of any
  length — proved as a lemma** (`Chain.salted_chain`, `5235ddb`): constant counters
  and flags per block; and every `Fmt.formatHash` (numbers 162, 166, 174 …) as such a
  chain, with the first chaining value from 32 start cells (`FormatChain.formatHash_chain`,
  `h0_toBA`, `363b9b0`). **Narrow layout — proved** (docs/layout-narrow.md): the
  `blake2b_f` compression row `fRow`/`fComponent` (865 columns; `fRow_soundness`,
  `fRow_completeness`), `FPull.circuit` (one compression pulled, its 804-step witness program
  proved to compute FlashProve's `compress`, `11f630b`), and the narrow vertex ensemble
  `NVertex.ensemble_soundness` against the slice spec (`b0429a2`). **Tested** (`7f38795`): on
  Plonky3 the 103 real vertex tuples are accepted, proof **2.24 MB** (estimate 2.4 MB; wide slice
  36.2 MB), prove 4.5 s, verify 0.06 s; the Rust builds at opt-level 3; tampered rows of every
  chip and a wrong public digest are rejected by the verifier (docs/layout-narrow.md).
- **E3 arithmetic — proved** (`E3.Mul`, `MAdd`, `FoldPair`, `Inv`, specs in
  FlashProve's `Cb.Gl.E`; `mul_words` etc. against `Fmt.Fld.two.*E`; `1036d26`).
  Native over Goldilocks: 3 cells and 3 constraints each. 5.5 Lean lines per
  definition line. The earlier `E53b` theorem was not needed. **Horner** for any
  number of coefficients (`E3.Horner`, `5dcfd19`) and the **equality polynomial**
  (`E3.EqEval`, `2733b1a`), against the closed forms of FlashProve's `polyEval` and
  `eqEval` — the first generic-n compositions of proved gadgets.
- **Transcript draws and work — proved** (`Draw.DrawF` with `drawE_first`
  against `Fmt.drawE`; `Draw.Work` for 20, 28, 32 bits with `passesA_of_spec`;
  `b99900b`). Design choice: a draw must accept on its first word (complete
  except with chance about 2^-32 per word). Also `drawNZ_first`, `drawPos_eq`
  (`8594c88`). **Transcript call — proved:** `Transcript.Call.circuit`, one call j of round
  i = `Fmt.call … j` (number 162; word-aligned, chained `FPull`s; `11f630b`). **One round —
  proved:** `Transcript.Query.circuit` = `Fmt.Chain.queryW` (`f5413d7`); draws from its message
  words `Transcript.Draws` (`b40ee81`). **Chain of rounds — proved:** `Rounds.chainCircuit` for any
  fixed list of rounds, spec = FlashProve's `queryW` chain (`chainCircuit_spec`, completeness
  `chainCircuit_honest`). **Tied to the executable's chain replay:** `TieExec.exec_draws_of_circuit`
  (accepted circuit ⇒ `chainBX` succeeds at `Fmt.oracle` with our draws; `9c75ad3`), under upstream
  `pi_chain`'s hypotheses. **Step 4.0 finding:** the executable replays the proof file's three chains
  at `famFQ`, not one `pi_chain` chain; tied as `Transcript.TieRide.armB_draws` (`02b4d32`) under
  upstream `ReadL`, with `SpeaksQ`/`GRows` at `famFQ` proved (`SpeaksExec.Exec.famFQ_grows`, `409fe6c`);
  premises left in docs/step4-0-results.md. All draw kinds have gadgets (positions, trits, seeds, seals; `06a9c30`).
- Design studies running in parallel (6 Nov, night): narrow layout
  (docs/layout-narrow.md), Merkle multi-openings, fixed tables and token lookups.
- **Merkle openings — designed** (docs/merkle-design.md, `3224f68`): an "ancestor
  grid" (one slot row per opening with the draws sorted, one level row per depth,
  sibling values routed by a suffix scan, vertex hashes from the proved `vertex`
  channel); about 1.4–1.7k Lean lines. FlashProve proves only "accepted ⇒ paths";
  the converse needs one lemma about `octF` (`walk_id`/`walk_full` are equations).
  **Proved:** T1–T3 against FlashProve's own definitions (`Merkle.octF_of_cons`,
  `readOpeningW_of_cons`, `listOf_eq`, …, `6dce317`). **T4 proved** for a prototype (2 slots,
  depth 3: `Proto.soundness`, `readOpening_of_openG`) and the rows for any number of slots and
  depth (`GridRow.rowN`, `slotN`, `rootRowN`, `readOpening_of_openGN`; `c64df97`).
  **Finding (merkle-design.md section 6):** `executableVerifier` checks openings with the
  compiled forest check `runForest` (`verifyBSX` → `afterBOX` → `forestsOfX`), not
  `readOpeningW`, and keeps no shared-root record, so R7.14 needs no circuit.
  **Against the verifier's own forest check — proved:** the forest ensemble (any N, depth, roots;
  witness generation `ForestGen`, tested on Plonky3) accepts ⇒ `runForest` at the executable's
  hash family says yes (`Merkle.NodeLaw.Exec.soundness_runForest_famFQ`, `e3d16b4`), with leaf
  circuits discharging the leaf premise (`LeafLaw.Exec.spellsLeaf_of_circuit`, `f4b6e0d`); stored-table
  leaves (174, `LeafLaw.Exec.runForest_famFQ_leavesAll`) and the verifier's own reads
  (`ForestMatch.Exec.runForests_famFQ_match`, `soundness_runForest_famFQ_reads`) in step 4.0 (`02b4d32`);
  premises left (sibling cells = path digests needs a layout change; parsed-forest match):
  docs/step4-0-results.md.
- **Fixed function tables — designed** (docs/tables-design.md): the verifier never
  checks table membership; each K3 lookup evaluates a table as a multilinear
  polynomial, Σ_t τ[t]·eq(u)[t], with τ built from FlashProve's definitions. The
  policy digests are checked on the public files only, and FlashProve already proves
  they pass at the stored files. Needed: an eq-table gadget and a constant-word dot
  product (~1.0–1.8k Lean lines). **Proved:** `E3.EqTable k` (all 2^k weights, = FlashProve's
  `eqW`, `82e9b3d`) and `E3.DotConst` (Σ w_t·e_t with constant words). **Tie to
  `Forest.tableAt` proved** (`6061607`) for the call kinds FL, FS, FC (`Tables.tableAt_FL/FS/FC`),
  the head's FE, FC (`Tables.Head.tableAt_FE/FC`) and KR, WH, KFD (`Tables.Att.tableAt_*`), with
  the layer facts of upstream's `tables_at_scan` as premises, reduced to the layer shape
  (`7c396ae`). **One K3 place proved** (`Tables.Join.PlaceAt` = `joinedTableAt`; range tables in
  3 cells; `7641c8b`). **At the stored files:** `Tables.Stored.tableAt_FL/FS/FC/KR/WH/KFD_stored`
  (`4bad2da`), closed with no premise but the call and the circuit's readings
  (`Tables.Closed.tableAt_FL/FS/FC`, `att_tables_stored`). Step 4.0 (`02b4d32`, `409fe6c`): head FE/FC
  (`Tables.HeadStored.tableAt_FE/FC`) and every kind of K3 place at the stored files
  (`Tables.PlaceS.layer_place`, `head_place`, `att_place`, `TailS.tail_place_pad`); premises left in
  docs/step4-0-results.md.
- **Token-indexed reads — designed** (same doc): embedding and output-head claims add
  weights at token indices (dynamic). **Open question answered** (tables-design.md B3,
  `6061607`): the token index sits on the weight matrix's columns, so a claim is
  Σ_t eq_t · L(token_t), with L an eq-product over the token id's bits (about 20k E3 products per
  claim; no vocabulary-sized vector). **Proved:** the fibre lemma
  `Tables.TokenRead.readE_dot_psi` and `readE_dot_psi_eqTab` (on written-out copies of `claimE`
  and `wsDot`). **Circuits proved:** `Tables.Tok.TokenClaim` (~154k cells per claim) and the
  head's dense term `Tables.DenseC.DenseCirc` (~1,000 E3 products), tied to FlashProve's
  `claimE`, `wsDot`, `ewOf` (`Tables.Real.*`, `7c396ae`).
- Tooling notes for all of this: docs/lean-pitfalls.md.

### 4. Wiring and the main theorem (about 6–18 months, research risk; re-estimated 6 Nov 2026, low confidence)
Broken down in [docs/step4-plan.md](docs/step4-plan.md) (7 Nov 2026). 4.0 done (`690f7ae`);
4.1 contract approved (`9991d08`, Q7 in `6d21b44`); 4.2 census done on Codex's branch, not imported.
- One theorem: circuit accepts ⇒ some proof file `B` with `executableVerifier` = `some true`,
  for the stored public files and the circuit's public commitment, prompt and output, **or** an
  explicit BLAKE2b collision, `HashCollision` (decision 10).
- Pieces: 4.0 step-3 leftovers; 4.1 contract (statement, state relation, channels, premise
  ledger; serial, Fable review); 4.2 census tied to the kernel; 4.3 composition rules and one
  shared sumcheck round gadget; 4.4 front tests; 4.5 pilot (K7 and one K3 place, end to end, then
  re-estimate); 4.6 six lanes; 4.7 arm integration; 4.8 main theorem.
- Model part (key, leaf) and request part are separated by a digest boundary inside one circuit
  and one theorem (decision 5 below). **Checked 7 Nov:** the key and leaf files are fixed and
  public per commitment, but reach Lean inside the prover's `B`. The request arm (`armB`) reads
  only `(c, e.cm, e.rcd)` from them, and most of the circuit is per request.

### 5. First end-to-end proof (at full size; FlashProve's Lean verifier rejects the small example)
- Prove the stored full-size example on Plonky3 and verify it in a fresh process.
- Wrap it in SP1/Groth16 and run the `eth_call` check.
- Negative tests: change the commitment, prompt, output, public files or proof.
  Each must yield a proof that is then rejected.
- Run the final composed theorem check on a large machine.

### 6. Full size (about 3–6 weeks)
- Chunk and aggregate as needed, then measure real cost.
- Optimize only behind the theorem.

**Total, rough (revised 6 Nov 2026, low confidence):** about 8–22 months of
agent-heavy work: the sum of steps 2, 3, 4 and 6 above, dominated by step 4.
Step 5 is not estimated yet. The vertical slice will give a measured estimate. A
production audit is extra.

## How we work
- One repo, one plan, one short status file. No dashboards.
- Every result keeps three things apart: proved in Lean, tested, trusted
  ([docs/trust-model.md](docs/trust-model.md)).
- No placeholder channels and no hand-written adapters on the trusted path.
- Measure at realistic sizes.
- **The theorem is fixed, the layout is free** (7 Nov 2026). Chunking, tables, columns and gadget
  choice may change at any time, by hand or by autoresearch, as long as the same main theorem
  still builds with clean axioms. No formal gap anywhere. A physical split into separate proofs
  needs a proof that the parts compose; until then it is one proof, chunked inside the theorem.
- **Portability:** field-specific code stays in a few gadgets (E3, range checks, word
  decomposition). Block-kind proofs use only those gadgets' specs.

## Decisions (6 Nov 2026)
1. **Both tracks run in parallel.** The SP1 track goes for the Ethereum
   result, and probably wins on cost too. This
   track goes for a result backed by a theorem.
2. **Wrapper:** SP1 guest running the Plonky3 verifier, then Groth16. Fallback:
   RISC Zero. Halo2 is not viable. Plonky3-recursion is an optional later step to
   shrink proofs; it is unaudited.
3. **Upstream contributions** to CLean: later, once we have footing.
4. **Scope: the full circuit, fully proved** (the owner, 6 Nov 2026). No partial
   theorem and no trusted block logic: every part of `executableVerifier` is
   covered by the circuit and the Lean proof. The vertical slice is the first
   building step toward that, not a go/no-go test.

## Decisions (7 Nov 2026, step 4)
5. **Stage split: one composed theorem** with a digest boundary inside the circuit between the
   model-only part (key, leaf) and the request part. Physical split only later, with a
   composition proof.
6. **Soundness fully proved, plus completeness for honest proofs**; nothing stronger. Accepted
   exception: draws take FlashProve's first try only, so an honest proof fails to prove with
   chance about 2^-32 per drawn word (never a security issue). State it explicitly in the
   theorem's docs. Ensemble completeness still needs a proof.
7. **Zero knowledge** is a step-5 setting. Open: what must stay secret, and from whom.
8. (Removed for the public package: operational note.)
9. (Removed for the public package: operational note.)
10. **Chunking: digest-joined chunks (contract Q7 = B).** N chunk proofs, each stock Plonky3,
    joined by BLAKE2b digests of the carried state. The theorem's conclusion is "FlashProve
    accepts, or there is a BLAKE2b collision". That adds no trust, since FlashProve's own soundness
    already rests on BLAKE2b. Chunks must be closed (no lookups across a cut). Data that won't
    change again goes to a hashed side log rather than the carried state (contract.md section 14).
    The disjunct is `HashCollision` (any length). Cost: about 10% more hashing (6–22%).
11. **Contract Q1–Q6 approved as recommended** (docs/step4-plan.md section 3, item 8).
12. **Chunk overhead (CS-0, contract.md section 16; the owner, 8 Nov 2026): keep B with BLAKE2b only.**
    - No `Statement.lean` change, and no option A.
    - The chunk size is a free layout parameter, chosen in step 5 from measured prover memory and
      cost. B's overhead is about 27–36% at 8k-compression chunks and 16–24% at 16k.
    - The hash used for cut digests and blobs must be swappable.
    - Lower bound found by 4.6, measured 9 Nov (Lookup, 8456951): chunk C on K8 links needs about
      **20.1k compressions plus its cuts**:
      - 14,395 known;
      - 4,448 to read the B/C claim value blob (2,780 as a flat blob, Batch CL-1e 1bba2c4, so chunk C
        ≈ 18.4k plus cuts);
      - about 1.2k door writes.
      K12's `c` (contract 17) also wants even links' chunks C+D fused at 24k, to keep the total
      overhead near 20%.
      So the cap on K8 links is about **24k** (~90 GB per chunk proof). Below that, K8's recompute
      or the claim blob would have to be split across a cut. This is a step-5 hardware and cost
      input, for the owner.
    - Step 5 reconsiders Poseidon2 for those, if the overhead matters. Before switching, re-check its
      cryptanalysis and use standard parameters. Adding `∨ Poseidon2Collision` needs the owner's OK.

13. **The collision clause covers any BLAKE2b collision** (the owner, 9 Nov 2026). `MainStatementB`'s
    disjunct becomes "two different inputs with the same `Fmt.formatHash` value **under the same
    label and parameters**", for any label. Today's `HashCollision` (stateHash, label 255) and Merkle
    vertex collisions (label 166) are both cases of it. No new trust: BLAKE2b only. This lets a
    Merkle forest split across rows or chunks (RC-2 route B).

## Machines
- Development: a machine with about 32 GB RAM or more. The verifier closure peaked
  at 20 GB.
- Final full check of FlashProve's `sound` proof: a large machine (4.5 h on
  84 cores / 960 GiB upstream), once.
