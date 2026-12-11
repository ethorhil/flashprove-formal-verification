# Step 4 plan: wiring and the main theorem (draft, 7 Nov 2026)

Status: **draft for the owner's review. Nothing started.** PLAN.md stays the source of truth; this file
breaks its step 4 into pieces with exit conditions.

Inputs read: PLAN.md, verifier-map.md, trust-model.md, merkle-design.md section 10, and
Codex's separate preparation folder ("the Codex pack" below; checked by Codex against `2edad71`,
not imported).

## 1. The fixed theorem

One Lean theorem, checked by one kernel together with upstream's `sound`:

> For the pinned stored public files `Z`, exact-match policy, and any public inputs
> `(commitment, prompt, output)`: if the exported CLean ensemble accepts with those public inputs,
> then there is a proof file `B` with `executableVerifier Z commitment prompt output B = some true`,
> **or** someone has found two different byte strings (any length) with the same BLAKE2b
> `stateHash` (`HashCollision`; decision Q7 = B, 7 Nov 2026; contract.md sections 13–14).

- **The collision case adds no trust.** FlashProve's own soundness already fails on a BLAKE2b
  collision (Merkle binding, transcript). The proof is chunked into N chunk ensembles joined by
  digests of the carried state; one composition theorem (induction over the cuts) gives the one
  disjunct for every N. It can be lowered to a `compress` collision if wanted.

- `B` is existential. It is built from the circuit's private witness (`B = encode d`, with
  `decodeD (encode d) = ok d` proved once). `commitment`, `prompt` and `output` are public inputs
  of the circuit, so a private witness can never change them.
- We lift it to `leanVerifier` with upstream's `executableVerifier = leanVerifier` and the stored-setup
  equality (the executable alone does not check the exact-match policy).
- **"Works as intended" = soundness fully proved, plus completeness for honest proofs.** Nothing
  stronger is wanted. Completeness has one known, accepted exception: our draws take FlashProve's
  first try only, so an honest proof fails to prove with chance about 2^-32 per drawn word. This
  is never a security issue, and the theorem's docs must state it explicitly (decision 5).
- Intermediate milestone, as in verifier-map.md: `stepsFullAllAt … = some s ∧ s.yes` plus the front
  tests; it lifts to `verify` by `tie_tenth`.

**Rule (7 Nov 2026): the theorem is fixed, the layout is free.** Chunking, table sizes, column
layout and gadget choice may change at any time (by hand or by autoresearch), as long as the same
theorem still builds with clean axioms. There is no formal gap anywhere: no trusted block logic, no
hand-written adapter, no premise left open in the final statement.

## 2. Model part and request part (decision 4, option C)

- One composed theorem (above). Inside the circuit, a **digest boundary** separates the model-only
  part (key, leaf stages) from the request part. The request part sees the model part only through
  named digests, which are values in the circuit, so both parts are covered by the same theorem.
- A physical split into separate proofs (model proof once, request proof per request) comes only
  later, and only with a proof that the parts compose (for example the model proof's verifier inside
  the request circuit, with its own theorem). Until then: one proof, chunked inside the theorem.
- **First check: are the key and link files fixed and public per model?** See section 2a.

### 2a. Key and link files (checked 7 Nov 2026)

A static read of upstream, nothing built. Paths are relative to `lean/`; doc paths are relative to the repo root.

**Answer: yes, fixed and public per commitment.**
- `cp_commit` makes the key file and all M leaf tables in one call, once per commitment. Leaf tables
  cannot be added later (`docs/protocol.md:74,83,127`). Both are public (`ivk/` is "the public key
  directory"). The full-size example has one `ivk/key.bin`, one `ivk/leaf/0.bin` and one proof per
  request.
- They carry the committer's random bytes, so they are fixed per **commitment**, not per model weights
  alone. No request transcript enters them.
- **In Lean they are not in `Z`.** `PublicFiles` is only pol, lay and KL (`Ladder/Stored.lean:253`).
  The key and leaf files arrive inside the prover's `B`: `FormBytes = ⟨aux, kb, sb, leaf, seeds, pb⟩`
  (`Johnson/Goal/Tie/DescriptionOnBytes.lean:124`). For the theorem they are witness, which is fine,
  since `B` is existential anyway.

**The 12 results split cleanly in meaning** (`VerifyVFastStepsD.lean:103–131`):
- **Model part (per commitment, and per leaf table k):** `encOk`, `idOk`, `laidT`, `laidL`, `seed0`,
  `seedJ`, `armT`, `armL`.
- **Request part:** `buildOk`, `laidB`, `num`, `armB`.
- In the code `buildOk` comes first and gates the rest, so the split holds in meaning but not in the
  code's structure. The hash family is shared by all of them and depends only on public data.

**What crosses the boundary:** the request part (`armB`) reads only the configuration digest `c` and
the leaf table's root and record `(e.cm, e.rcd)`. It never reads the anchor or the commitment. The
model part has to vouch for that same tuple: `idOk` ties `commitment` to `(c, cm, rcd)`, and `armL`
ties the anchor to leaf k. So the boundary digest is `(commitment, c, k, e.cm, e.rcd)`.

**What this means for the plan:**
- The model part is `armT` (35 places) plus `armL` (8 steps, mostly K12 proximity), plus the key and
  leaf front checks. The request part is `armB`, the 374 steps above. Most of the circuit is per
  request, but the model part is not small. Per the 4.2 census, the key arm has 18,949
  rounds (two K3 steps of 9,581 and 9,220; chain sums kernel-tied by `Census.key_rounds_dry`), about
  28% of all 67,381 rounds and about 15% of
  Fiat-Shamir compressions. A later physical split would save that share on every request.
- 4.1 fixes the boundary channel as `(commitment, c, k, e.cm, e.rcd)`.
- Two upstream oddities, not ours to fix (we follow `executableVerifier` exactly): `num` looks
  tautological (both copies are the same field of `proof.parsed.bin`), and `decodeD` never uses the
  proof file's own root. Recorded in case they matter for upstream's soundness argument.

## 3. Decisions (7 Nov 2026) and what stays open

1. (Removed for the public package: operational notes. Single Lean modules peak at about 2.6–4 GB.)
2. (Removed for the public package: operational notes.)
3. (Removed for the public package: operational notes.)
4. **Stage split: option C** (section 2).
5. **Soundness plus completeness for honest proofs.** Draws keep FlashProve's first try only. An
   honest proof fails to prove with chance about 2^-32 per drawn word; this is accepted, not a
   security issue, and must be stated explicitly in the theorem's docs. No retry paths.
   **Still owed:** an ensemble completeness proof (CLean has no theorem for it yet).
6. **Zero knowledge** is a step-5 setting, not a step-4 design issue. Plonky3's hiding commitments
   should cost little; SP1's final Groth16 may already hide the witness (to check). Open: what must
   stay secret, and from whom (the public only, or also the prover machine)?
7. **Portability rule:** field-specific code lives in a few gadgets (E3, range checks, word
   decomposition). Block-kind proofs use only those gadgets' specs, never their constraints. Porting
   to another Goldilocks STARK is then easy; to a smaller field (BabyBear, M31) it means redoing
   those gadgets and re-proving the blocks that use them.
8. **Contract questions (contract.md sections 9 and 13), decided 7 Nov 2026:**
   - Q1: build the missing upstream closures (`ExecutableVerifierIsLeanVerifier`, `LiveAtFull`).
   - Q2: one fixed prompt/output shape (the stored example's) for steps 4–5; pin the exact token
     counts in Lean (PLAN says 1,001, upstream 1,025: settle it). **Settled (4.4):** both are right:
     the stored request is a prompt of 24 and an output of 1,001 tokens (r = 23, e = 1024), 1,025
     together = `ppref.T + 1`; `Front.promptLen`, `outputLen`, `shape_fills`, `stored_shape_of_build`.
   - Q3: no extra token range check; FlashProve's instance test decides.
   - Q4: the boundary record travels as cells inside a chunk; across a cut it is in the digest.
   - Q5: completeness at the deployed balance check, with the exact "minimum words" first-try clause.
   - Q6: State/Channels/Boundary/Chunking may change with a note in contract.md; changes to
     `Statement.lean` need the owner's approval.
   - **Q7: option B, strong form.** Chunks joined by digests; theorem "accepts ∨ `StateCollision`".
     Stock Plonky3 per chunk, chunks independent. Cost: about 3–8% more hashing. Layout rule:
     **closed chunks** (every fact a chunk pulls is pushed in the same chunk; a table that straddles
     a cut is split, with its state in the digest). Back to A only if 4.3 measures carried state
     above ~20k cells per cut, or cross-chunk lookups prove essential.
   - **Q7 revised (same day, after 4.3 counted ≥135k carried cells at late cuts):** B with **(a) a
     side log** for frozen data (append-only, 10-cell blocks; the state keeps a digest, a count and
     the open block; the consuming chunk re-hashes the log) and **(b) compact in-link state** (about
     0.4–0.5k cells per cut). Disjunct is `HashCollision`, any length. Cost about 10% (6–22%).
     Rules: one log per consumer; no cut between `theta` and the door. contract.md section 14.
   - **Cut placement (7 Nov 2026, after the 4.5 pilot's first check):** cut at proof-file
     link boundaries (no in-link log needed). Cut inside a link only for the two key-file K3s:
     a cut inside a K3 place logs about 20–29% of that place's own hashing. The chunk size stays a
     free layout parameter. It is not fixed now: ≥8k-compression chunks (~30 GB each) keep the
     total near 10%, but don't fit 16 GB machines and are tight on the build server; 4k chunks fit but
     cut most links. Decide in step 5 with measured prover memory, since it sets the proving
     hardware.

## 4. What step 4 has to cover

From verifier-map.md and the 4.2 census (docs/census.md). Steps, rounds and roundless steps per
kind are read off the lists that `FlashVerify.Census.proofFirst_tie`/`proofShared_tie`/`proofThird_tie`
tie to upstream's written cuts (checked 7 Nov 2026: every row of this table matches); the split of
the 215 claim-list and 62 after-check sites by kind is from the census evidence (Python); their
totals are `proofClaims_size`/`proofAfter_size`:

| Kind | Steps | Rounds | Claim-list sites | After-check sites | Upstream source (lines, mostly proofs) |
|---|---|---|---|---|---|
| K1 encoding | 54 | 108 | 0 | 0 | 54k |
| K2 code switch | 25 | 50 | 0 | 0 | 28k |
| K3 lookup (product tree) | 50 | **43,730** | 113 | 0 | in `Kinds/` (90k shared) |
| K4 layer sumcheck | 12 | 2,018 | 24 | 12 | 6k |
| K5 attention | 12 | 1,944 | 48 | 0 | 37k |
| K6 output head | 1 | 82 | 4 | 0 | 10k |
| K7 next token | 1 | 1 | 0 | 0 | in `Reply/` |
| K8 range proof | 25 | 25 | 25 | 50 | 40k |
| K9 batching | 75 (50 roundless) | 25 | 0 | 0 | 3k |
| K10 link closing | 25 | 238 | 0 | 0 | 9k |
| K11 merge | 1 | 22 | 1 | 0 | 7k |
| K12 proximity test | 4 | 122 | 0 | 0 | 92k |
| K13 claim combining | 1 | 20 | 0 | 0 | 36k |
| K14 linear constraints | 7 (3 roundless) | 4 | 0 | 0 | 94k |
| frames | 81 (79 roundless) | 2 | 0 | 0 | — |
| **proof arm total** | **374** | **48,391** | 215 | 62 | |

Plus: the key file (35 steps, 18,949 rounds: K3 2 steps / 18,801 rounds, K1 5/10, K12 4/112, K13
1/20, K14 7/4, frames 16/2; chains 19/12/4 steps, 18,851/68/30 rounds), the link file (8 steps, 41
rounds: K12 1/36, K15 4/3, K1 1/2, frames 2/0; `Census.link_size`). All arms: 417 steps, 67,381
rounds (`Census.census_total`), the front tests, decoding and the 9 non-arm results of `fastSteps`.

What this table says:
- **K3 is 90% of the proof arm's rounds** (93% of all 67,381 with the key file's two K3 steps). Most rounds are sumcheck-style rounds. One shared, well-optimised round
  gadget decides most of the circuit's size.
- **K8 is big in data, not in rounds:** 25 rounds hold 1.73M packed words (55M trits), about 110M
  cells for the trit bits alone with today's gadget.
- **K12 and K14 are big in Lean** (about 92k and 94k upstream lines) but small in rounds.
- A block is more than its `decide`: `Block.step` checks, claim order and counts
  (`claimsInStep`), after-batching checks, frames, `chainAt`'s "nothing left over", and
  `runCore`'s start and end tests. These are all in scope (Codex pack, M4-WORKPLAN section 3).

## 5. The breakdown

Each piece has exclusive files and an exit condition. "Proved" means: builds with no `sorry` and
clean axioms.

### 4.0 Close what step 3 left for step 4 (small)
- Stored-table leaves (number 174); remaining head table kinds via `joinedTableAt` at the stored files.
- Merkle: parsed-forest match and siblings from the proof's paths (merkle-design.md section 10).
- Transcript: discharge `LaxFacts`/`KitFits` via upstream `pi_facts`; trace `verdictThe` down to
  `pi_chain`'s arguments.
- Exit: each item proved, or moved into a 4.x piece below with its premise written down.

### 4.1 Contract (serial, critical path)
Nothing parallel starts before this is fixed.
- The main statement as a Lean `def MainStatement : Prop` (compiles, no `sorry`).
- Public inputs and their cells; the private witness format (`d`, bytes, words, E3, positions,
  presence flags, fixed lengths).
- **The state relation**: circuit state ↔ upstream block state, claim ledger and transcript
  position, for each of the three chains.
- **The channel catalogue**, each with real `Guarantees`/`Requirements`: transcript messages and
  draws, roots, opened values (position, leaf, root), claims, tables, the model digest boundary.
- The **premise ledger**: one Lean file listing every open premise as a named structure. A piece is
  done when it removes entries, not when its own theorem builds.
- The completeness statement, with the first-try exception written out (decision 5), and the
  list of field-specific gadgets (decision 7).
- Exit: the statement and signatures are approved; they compile.

### 4.2 Census to the kernel (parallel with 4.1)
- Key arm (35 places) and link arm (8 steps) at the same detail as the proof arm.
- Every block instance, its variant, fixed parameters, rounds, reads, claims, after-checks and frames.
- The constants the theorem uses come from upstream definitions by `rfl`/`decide`, or from upstream's
  own public-file theorems (`theLive_zFull`, `theProofLaid_zFull_returns`, `layoutRead_full`), not
  from the Python count.
- Exit: every `runCore` step has an owner lane; any instance not traced is listed.
- **Status (7 Nov 2026): imported** from Codex `9fa21be` Proved: written cuts, key and
  link schedules and their sizes (`FlashVerify.Census.*`, 38 theorems with `census_total`). Tested,
  not proved: all 417 steps have exactly one owner lane (`evidence/census/ownership.csv`), none
  untraced. Open: the live-file bindings (`cutIs_of_laid`, `rows_in_scope`, `theLive_zFull`; Ledger
  section I) and `key_first_wanted`'s numeric premises.

### 4.3 Composition rules and the shared round gadget (after 4.1)
- Generic lemmas for `Block.step`, the state update, `claimsInStep`, `Link.blocksInOrder`,
  `foldBlocks`, `chainAt` and `runCore`; a frame lemma (fields a block does not touch stay unchanged).
- **One sumcheck round gadget** with its spec, used by K3, K4, K5, K10, K12, …, designed once
  and measured for size, since K3's 43,730 rounds multiply it.
- Generic over the number of rounds: a fixed list of rounds is instantiated, never unrolled in Lean
  elaboration (48k rounds cannot be elaborated one by one).
- **The chunk composition theorem** (contract.md 13.4 item 4): `SeqSpec` segments, the glue lemma,
  and "all chunks accept ⇒ whole run ∨ `StateCollision`". Generic, about 150–250 lines, and provable
  before any layout exists, so it can start at once.
- The closed-chunk rule and the carried-state size at typical cuts (measured; the Q7 = B check).
- Exit: upstream's `BlockToy` and one small real block go through the rules without assuming their
  own result.
- **Status (7 Nov 2026, late):** proved, axioms clean.
  - Laws (`ee279c7`, `FlashVerify/Compose/Laws.lean`): `chainAt_of_steps` (nothing left over by the
    views' construction; Ledger `ViewsAreReads` removed), `chainAt_of_runs`, `claimSeq_runs_iff`,
    `afterSeq_runs_iff`, `link_steps`, `chain_steps`, `steps_flatMap`, frame lemmas `lift_frame`,
    `lift_blockStep`, `steps_keeps`, `one_run_of_fold` (link file), `run_of_steps` (three chains to
    `F.run`). `Compose.stateBytesFor`: Ledger `StateBytesFor` for every `StateRel`.
  - Round gadget (`176c047`, `FlashVerify/Round/Psc.lean`): `PscRound n f` = upstream's `pscRound`
    for any weight with `fixedInv = 1` (`round_tie`, `round_spec_tie`); `pscSeq` over any fixed
    weight list (`pscSeq_step_of_spec`). The round tests nothing, it only
    completes one coefficient and evaluates.
  - Exit (`36b22c3`, `FlashVerify/Compose/Exit.lean`): `toy_run` (BlockToy's yes from its blocks'
    steps, claims and runs behind the batching through the sequence device; the decision is never
    evaluated); `reply_step`, `reply_frame`, `reply_chain` (the real K7 block at any record).
  - Carried state: counted, above 20k per cut; Q7 revised to B
    with a side log (contract.md section 14).
  - Side log (`af3dd98`, `FlashVerify/Log/Absorb.lean`): `Absorb.circuit` (ten cells, one
    `blake2b_f` pull; spec = `Compose.logStep` on the output words; `CellWord`: a cell to its
    canonical word), `readSeq_runs_iff` (reading = a run of absorb rows ending at `logDigest`).
  - Compact state (`ca70138`, `FlashVerify/Log/Split.lean`): `splitOf` (a one-to-one `LogSplit`
    from a compact core and a frozen stream; core `C ⊕ S`), the round sequence with its challenges
    logged (`roundLogState : Ledger.LogStateFor`, 23 cells per cut).
  - **Not done:** the full `Fork`/`Psc` relation of a real link (fields listed in contract 14.8),
    the between-links core count, an end-to-end overhead measurement.

### 4.4 Front tests and the non-arm results (after 4.1)
- `tiePremB`, `decodeD (encode d) = ok d`, `buildOk`, `encOk`/`idOk` (code hash to the commitment),
  `laidT`/`laidL`/`laidB`, `num`, `seed0`/`seedJ`.
- Exit: each is proved from circuit facts, or is a public-file fact closed by an upstream theorem.

### 4.5 Pilot wave (after 4.3): two contrasting kinds, end to end
- **K7** (1 step, 1 round; Codex has a candidate circuit with reference vectors) and **one K3
  place** (`proof:c1:l0:p2`, 1,046 rounds; start with its first three-round tie).
- Each wired through 4.3's rules and the real channels, with export, a Plonky3 run on values from the
  stored full-size proof, and produced-then-rejected negative tests at the seams (message, root, draw,
  state), not only local arithmetic.
- **Measure:** Lean lines, agent hours, build time and peak memory, cells per round.
- Exit: both proved and tested; **re-estimate step 4** from these numbers; decide the fan-out size.
- **Status (7 Nov 2026, night; first pilot milestone, not the exit).** Proved, axioms clean:
  - K7 (`0fe398a`, `FlashVerify/Pilot/K7.lean`): `k7_step` — the real `Reply.blockAt` at any
    `First.S` with the head entered and unopened steps on the round view to the record with the
    reply written, round-shape check included; `Row.circuit` (the round's three message words →
    `DWord` → `DrawL` → payload), sound and complete, `row_step` (row spec ⇒ real step, and the
    view's message bytes are the round fact's words). **63 cells** at `V = 202048`
    (`row_localLength`: 27 + 2·nb). Payload from Codex's prep (`reference/K7Payload.lean`),
    reviewed; Codex's `K7Concrete`/`K7Entry`/… not imported (same result through `Compose`).
  - K3 rounds (`d3fd4ea`, `FlashVerify/Pilot/K3Rounds.lean`): `masked_round` — every
    `Part.MaskedSum` round is `Round.PscRound`'s `roundM`; `maskedSeq_runs` — a call's whole run is
    upstream's `MaskedSum.after`, generic over the variable list; `masked_step_of_spec`.
  - **Not done:** the first tie step's ledger bookkeeping (`MaskedSum.hear`/`row`: `hideRun`,
    `publicPart`, `onSlots`, `hidingAt`), the place's other hearing parts (`partsV`, `keysV`,
    `ProdV` levels, table and leaves, bits, `quietLook`), the real `Fork`/`Psc` `LogStateFor`, the
    round-fact table pushing `roundChannel`, chunk ensembles with cut digests, export, runs on
    stored values, seam negatives. Values from `example.proof` need a decoder run (Codex parsed
    only `policy.txt` and `example.y`).
  - **Prerequisite found:** `ChunkSoundR` is over the arm state `First.S`, which has no cell
    encoding. An injective serializer for it touches ~75 type names in `First/State.lean` alone,
    ~80–120 record types transitively (`Statement`, `TreeBook`, `Fork`, `Aff`, `Row`, `Tensor`,
    heard records…). Mechanical, ~1.5–3.5k Lean lines; it belongs to 4.7 but every chunk needs it.
    Until then blocks are proved at the part they touch and lifted (`Compose.lift_frame`).
- **Measured so far (4.3 + pilot, 7 Nov):** 2.5k Lean lines (`Compose/`, `Round/`, `Log/`,
  `Pilot/`) in about 4 agent-hours including design; single-module checks 4–75 s, Lean peak
  3.3 GB (K7) to 4.8 GB (absorb); round gadget 12 cells per eq2 round; K7 row 63 cells; absorb
  106 cells + one compression per 10 logged cells; 23 cells per cut inside a sumcheck.
- **First check against the 25% line (estimate, from counts):** a cut *inside* a K3 place logs its
  frozen data — the heard rows' coefficients (about one E3 per slot) or the challenges (one E3 per
  round). For `proof:c1:l0:p2` (1,046 rounds, ~3 FS compressions each ≈ 62M cells) that is
  ~3–4.5k cells, written and read once at ~2k cells per cell per pass: **≈ 12–18M cells, 20–29% of
  the place's own hashing**. Cuts at link boundaries need no in-link log. So: cut inside a link
  only where a link exceeds a chunk (the two key-file K3s, ~40k compressions each: ≈ 22% of their
  own hashing, ≈ 2% of the total). Total overhead stays near contract 14.4's ~10% **if chunks hold
  a whole proof-file link (≈ 4–6k compressions, i.e. ≥ 8k-compression chunks, ~30 GB)**; at 4k
  chunks most links are cut and the overhead heads to ~20–30% on those links. A chunk-size
  decision, not a reason for A.

- **Status (8 Nov 2026; second pilot milestone).** Proved, axioms clean, full `lake build`:
  - **Chunk-ensemble template, K7** (`56bdd1e`, `FlashVerify/Pilot/K7Ensemble.lean`):
    `ensemble_soundness` (7 tables: K7 chunk row, the `REPLY` round-fact row pushing
    `roundChannel`, `blake2b_f`/`g`/`xor64`, `bytes`, `byte_xor`; the verifier pulls the chunk fact)
    gives `Compose.ChunkSpecR` at every balance check; `chunkSoundR` is `Ledger.ChunkSoundR R7.toR`
    for the one-chunk family. Per chunk kind only the row list and the R0..Rk lemmas change. Padding
    row = a valid dummy round (`chunkPad`, `034c77f`); `ExportK7.exported_soundness`: the same for
    the printed `withProverInput` ensemble.
  - **K3 tie ledger** (`eaf4fce`, `FlashVerify/Pilot/K3Tie.lean`): `whole_eq`, for **any** masked
    sumcheck with ends (every `Op.sum` of the K3 hearing; K4/K5's), `MaskedSum.whole` touches the
    `Fork` only by slot writes `(slot, shown, factor)` and the counter (`hideRun_eq`,
    `runW_frame`); `tie_eq`/`tieW_eq`: the tie's first `sumV` = seven writes; `tie_row`: its row in
    the field (coefficients `1, β, β², β³`, constant `−(c − ε(v₀ − a v₁² v₂))`); `tieClaim_round`.
  - **Key-K3 in-link `LogStateFor`** (`4430b6a`, `FlashVerify/Pilot/K3Log.lean`, part level):
    `KState` = slot counter, running claim, one append-only event log (writes, challenges, rows;
    `Pilot.Ser` codes, `flat_inj`); `kLogState` by `Log.splitOf`, **24 cells per cut**; `Rep`
    (link-start base + counter + logged writes), `kRound_rep`, `tie_step`. Log cells: challenge 5,
    write 8, tie row 23. A whole-state cut still needs the base and the rest of `First.S` behind a
    digest (4.7 serializer). Design note: the challenge log (~0.5 compressions per
    round in key-K3 links) could go if the relation could name the public transcript (a 4.1
    `StateRelR` change).
  - **Export and run** (`ec22fe3`, `7a04602`, `034c77f`): `ExportK7.exportK7` (hint table
    `k7chunk`, 29 cells), `tools/k7_fixture.lean` (cells, digests by `Contract.stateHash`, next
    chain value re-computed by upstream `queryW`), harness `slice-k7/rust`.
  - **Stored-value run (8 Nov), tested:** the stored proof's `REPLY` round (first chain,
    label `0x46524d01`, round 46287, token 52599; `fixtures/k7/reply-round.json` by
    `tools/k7_reply_values.lean`, checked against upstream's parser: run value, 81 opening
    positions, binding root) with the real claim (nP = 24, nO = 1000, commitment from `ID.txt`):
    **accepted**, witness 0.34 s, prove 2.3 s, verify 0.20 s, proof 3.10 MB, peak 0.2 GB, heights
    `[4, 8, 8, 1024, 128, 256, 65536]`, widths `[1495, 43, 865, 193, 25, 1, 1]`, 280k main cells.
    **Seam negatives, each a proof produced and then rejected by the verifier:** message (chunk
    row's words → OOD mismatch; round row's words → LogUp sum ≠ 0), chain value (chunk / round
    side), next chain value, cut cell `ent` (OOD), public `digIn`/`digOut` and output token proved
    for (LogUp ≠ 0), inside `blake2b_f` (LogUp ≠ 0); the honest proof against a changed `digIn` is
    rejected at the PoW check (binding only). Draw/root/log-digest seams: none in K7 (K3's run).
    Results `slice-k7/results/k7-stored-*`. **Build cost:** 3 min with nP = nO = 1, but
    **7 h 20 min / 6.4 GB** at nP = 24, nO = 1000 on a loaded build server capped at 6 GB: the 1,056
    pass-through public cells make the chunk row 1,495 wide and its generated `complete` ~230 KB.
    Fix for the fan-out: chunk rows should carry the claim as a digest, not cell by cell.
  - Measured (pilot files): `K7Ensemble` 20 s / 4.6 GB, `K3Tie` 4 s / 3.4 GB, `K3Log`
    5 s / 4.5 GB; ≈ 1.8k new Lean lines since the first milestone (`K7Ensemble` 0.3k, `K3Tie`
    0.4k, `K3Log` 0.24k, export/fixture 0.13k, plus the round-fact row, cut hash, K7 chunk before).

### Re-estimate of step 4 (7 Nov 2026, night; **preliminary** until the pilot exit)

Basis: 4.1–4.4 and the pilot's first milestone took one evening; the
generic pieces (laws, round gadget, side log) are done once. What dominates now is not per-round
work (one gadget covers all 67k rounds) but **per-kind hearing structure** and **state encoding**.

| Item | Estimate (agent-days) | Basis |
|---|---|---|
| Shared infra, serial: round-fact table (`roundChannel` pusher), chunk-ensemble template with cut digests and `ChunkSoundR`, export at full size | 5–10 | NVertex/Slice ensembles as templates; nothing new in kind |
| **`First.S` serializer (4.7)**, generic route | 2–4 | counted (`tools/count_state_types.lean`): **117 project types** reachable from `First.S` (108 structures, 9 inductives, 786 fields), no function-typed field (`tools/count_state_funs.lean`). Generic class `Pilot.Ser` (combinators for ℕ, Int, Bool, UInt8/32/64, Char, String, ×, ⊕, Option, List, Array; `enc_inj` proved once) leaves one `ofEquiv` instance per record: **≈ 0.5–0.6k lines** (≈ 4 per structure, ≈ 10 per inductive), or ≈ 0.3k with a `deriving Ser` handler (≈ 200 lines of metaprogram). Hand-written serializers with their own decode proofs: ≈ 20–30 lines per type, **≈ 2.3–3.5k lines**. Key/link states not counted yet |
| Compact cores and logs per cut kind (4.7, with the lanes) | 3–6 | `splitOf` per logged part; in-link cuts only in the two key-file K3s (decision of 7 Nov) |
| K3 lane (50 places + 2 key places: tie, parts, keys, ProdV, table, leaves, bits, ledger) | 8–15 | rounds done generically; the hearing has ~8 routines over the `Fork`/`Aff` ledger |
| K4/K5 layers, K6/K7/K11 head and reply | 10–20 | K7 took < 0.5 day with Codex's prep; K4/K5 are larger sumcheck drivers |
| K8 range, K9/K10/K13 batch and close | 10–20 | K8's data size (1.7M words) is a layout problem, not Lean |
| K12/K14/K15 proximity and link | 15–30 | 92k/94k upstream lines (mostly proofs); definitions smaller |
| Arm integration (4.7) and main theorem (4.8) | 10–20 | chain replay ties exist (4.0); 12 results and front (4.4) partly done |
| Stored-value runs, Plonky3, negatives, per-chunk proving | 5–10 | per chunk ~minutes on the build server; 200+ chunks |
| **Total** | **≈ 67–133 agent-days** | preliminary |

With **4–6 lanes in parallel** after the serial infra (≈ 2 weeks) and the state encoding, that is
**about 2–5 calendar months**, against the plan's 6–18. Fan-out: 6 lanes as section 4.6, started only
after the round-fact table, the chunk template and the `First.S` encoding land (they are every lane's
interface). Risks that keep confidence low: K12/K14 proof size, K8's layout, Lean memory at full
upstream scale (4.7), and the pilot's unfinished stored-value run (prover time and memory per
chunk are not measured yet).

### Re-estimate, second pass (8 Nov 2026; still **preliminary**: K3 is not exported or run yet)

What the second milestone changed: the chunk template, the round-fact row, the cut digest, the
export path (with the padding rule) and one Plonky3 run exist; the K3 ledger step is one generic
lemma (`whole_eq`) for every masked sumcheck with ends, and the in-link state is one log with a
24-cell cut. Measured: a full chunk kind (K7: rows, ensemble, soundness, export, harness, run)
took **about one agent-day** with these pieces partly missing; the build server builds a generated crate in
~3 min and proves the K7 chunk in ~2 s.

| Item | Before | Now | Why it moved |
|---|---|---|---|
| Shared infra (round rows with draws, counter as a cell in `Query`, log absorb inside a chunk, many-row chunk tables) | 5–10 | **3–6** | template, round-fact row (no draws), cut digest, export and padding done |
| `First.S` serializer (4.7) | 2–4 | 2–4 | unchanged; `Ev`'s instances show the per-record line count (≈ 4) holds |
| Compact cores and logs per cut kind | 3–6 | **2–4** | the key-K3 part is done at part level; between-link cuts use the serializer |
| K3 lane | 8–15 | **6–12** | `whole_eq` covers every `sumV`; `openV`/`ProdV.run`/leaves/bits still to state |
| K4/K5, K6/K7/K11 | 10–20 | 10–18 | K7 done end to end |
| K8; K9/K10/K13; K12/K14/K15 | 25–50 | 25–50 | not touched |
| Arm integration, main theorem | 10–20 | 10–20 | not touched |
| Stored-value runs, negatives, per-chunk proving | 5–10 | **3–6** | pipeline and harness exist; per chunk kind ≈ half a day |
| **Total** | 67–133 | **≈ 61–120 agent-days** | |

Calendar, with 4–6 lanes after the serial infra (now ≈ 1–1.5 weeks): **about 2–4.5 months**. Open
risks unchanged (K12/K14 size, K8 layout, Lean memory at full scale), plus one new measured fact:
padding rows must be valid rows for every demand table that pulls, so each chunk kind needs a dummy
input (cheap, but every table needs one).

### 4.5 pilot exit (8 Nov 2026): K3 place chunk proved and tested
- **Proved** (full `lake build`, no `sorry`, axioms only `propext`, `Classical.choice`,
  `Quot.sound`): `Pilot.K3Ensemble.ensemble_soundness` (9 tables: K3 chunk row, the round-fact rows
  "PSC epsilon"/"PSC Y"/"PSC values", `blake2b_f`/`g`, `xor64`, `bytes`, `byte_xor`) gives
  `Compose.ChunkSpecR` for chunk 1 of `cuts3` (the first tie's three rounds of `proof:c1:l0:p2`);
  `Pilot.K3Chunk0.ensemble_soundness` (`a8add9f`, chunk 0, the empty start segment);
  `Pilot.K3Family.chunkSoundR`: the two-chunk family meets `Ledger.ChunkSoundR`;
  `Pilot.ExportK3.exported_soundness` (the printed ensemble is the proved one).
- **Tested on stored values** (`fixtures/k3/input.json`, proof chain 1 rounds 3–7, label
  `1179798785`; arm64 laptop; results `slice-k3/results/k3-stored-*`): honest proof **accepted**.
  Witness 0.33 s, prove 1.39 s, verify 0.07 s, peak 0.53 GB, proof 5.6 MB, 1.74M main cells, heights
  `[4, 8, 8, 8, 64, 8192, 1024, 256, 65536]`, widths `[2253, 96, 159, 57, 865, 193, 25, 1, 1]`.
  **15 seam negatives, each a proof produced and then rejected by the verifier:** message (chunk
  row's PSC Y words: OOD mismatch; round row's: LogUp ≠ 0), chain value (chunk side, round side,
  between rounds 2 and 3), draws (ε, β), state (factor, log digest in), public `digIn`/`digOut`
  proved for (LogUp ≠ 0), honest proof against a changed `digIn` (PoW check), **log digest**
  (LogAppend's output digest; an event cell's bytes: OOD mismatch), inside `blake2b_f` (LogUp ≠ 0).
  With K7 this is the pilot exit: both kinds proved and tested.
- **Side-log overhead, measured** (compressions per chunk, from the generated AIR's `blake2b_f`
  pulls): the place's own transcript hashing for the three rounds is **9** (3 + 5 + 1); the side
  log adds **8** absorbs (89 event cells: seven slot writes, ε, β, the tie row) and the two cut
  digests **6** (3 each, 42-cell cut). The tie is the place's most event-dense step (89 cells for
  3 rounds; a plain round logs one challenge, 5 cells). Unit cost confirmed: one compression per
  10 logged cells, as the estimate assumed. Over the whole place (1,046 rounds, ~3.1k own
  compressions; ~3–4.5k logged cells, written and read once) that gives **≈ 600–900 compressions,
  19–29 %** of the place's own hashing, the same band as the count-based check: **at the 25 % line
  for in-link cuts**, so the rule stands: cut inside a link only where a link exceeds a chunk
  (the two key-file K3s). Cut digests: 6 compressions per chunk, ≈ 0.15 % at 4k-compression
  chunks. Total overhead stays near contract 14.4's ~10 % with whole-link chunks.
- **Lean cost, measured (build server):** `K3Chunk` (row with in-row `LogAppend` and two `CutHash`es)
  builds in **11.6 min at 18.8 GB peak**; `K3Ensemble` + `ExportK3` + `K3Family` + export together
  45 s / 5.6 GB. The chunk row module is the memory hot spot: it does **not fit in 16 GB**.
  Harness crate (3 MB generated) builds on an arm64 laptop in ~11 min.

### Re-estimate of step 4, final (8 Nov 2026, at the pilot exit)

What the K3 part added: a chunk kind with draws, a counter cell, an in-chunk log absorb and two
cuts took **about one agent-day** (chunk 0 and chunk 1), as K7 did. The
pipeline (template, export, padding, harness, negatives) is reused unchanged; per chunk kind the
ensemble file is ~0.4k lines, mostly the same channel bookkeeping.

| Item | 2nd pass | Final | Why |
|---|---|---|---|
| Shared infra | 3–6 | **2–4** | draws in round rows, counter cell, in-chunk log absorb, cut digests done; left: many-row chunk tables, claim as a digest (K7 finding), `LogAppend` as its own table (memory, see below) |
| `First.S` serializer (4.7) | 2–4 | 2–4 | unchanged |
| Compact cores and logs per cut kind | 2–4 | 2–4 | overhead measured at the 25 % line; no change of plan |
| K3 lane | 6–12 | **5–10** | first tie end to end; the rest of the hearing (`openV`, `ProdV`, leaves, bits) still to state |
| K4/K5, K6/K7/K11 | 10–18 | 10–18 | |
| K8; K9/K10/K13; K12/K14/K15 | 25–50 | 25–50 | not touched |
| Arm integration, main theorem | 10–20 | 10–20 | not touched |
| Stored-value runs, negatives, per-chunk proving | 3–6 | 3–6 | per chunk kind ≈ half a day; proving a pilot chunk takes seconds |
| **Total** | 61–120 | **≈ 59–116 agent-days** | |

Calendar, with 4–6 lanes after the serial infra (≈ 1 week): **about 2–4 months**. **Fan-out: 6
lanes as in 4.6**, but Lean builds of chunk-row modules need ~19 GB, so chunk-row modules are checked
on a machine with more than 16 GB of RAM (one at a time), not on a 16 GB one, until `LogAppend` moves to its own table
(then rows are K7-sized, ~5 GB). The estimate is no longer preliminary for the parts the pilot
covered; K12/K14 size, K8's layout and Lean memory at full upstream scale remain the open risks.

### 4.6 Lanes (after the pilot)
Six lanes, filled with small tasks (one variant or one lemma each), not one per kind:

| Lane | Kinds | Reuses |
|---|---|---|
| Encoding | K1, K2 | transcript, E3, opened columns |
| Lookup and range | K3, K8 | round gadget, `Tables.Join.PlaceAt`, `DrawKinds.Trits32` |
| Layers | K4, K5 | round gadget, E3, attention tables |
| Head and reply | K6, K7, K11 | token reads, dense head, claim format |
| Batch and close | K9, K10, K13 | claim ledger, round gadget |
| Proximity and link | K12, K14, K15 | split further after 4.2; K12's switch semantics must agree with K2 |

Every lane covers all its variants plus their claims and after-checks.

### 4.7 Arm integration
- armB: chain replay → positions → shape checks → Merkle forests → block fold → `accept`.
- armT (key) and armL (link), behind the model digest boundary.
- Bindings: every block's input state is its predecessor's output; transcript rows are the exact
  cells the blocks and Merkle circuits use; opened values and positions match the same leaf, root
  and config; table evaluations and token reads use the same challenges and indices.

### 4.8 Main theorem
- The 12 results → `stepsFullAllAt` → `rideOf` → `verdictThe` → `executableVerifier` → `leanVerifier`.
- Completeness: an honest proof whose draws all pass on the first try yields an accepting witness;
  this needs ensemble completeness, which does not exist yet.
- Exit: `MainStatement` and the completeness theorem proved, premise ledger empty, axioms clean,
  and the first-try exception stated in the theorem's docs.

### Size tracker (runs alongside)
Every piece reports cells, columns and rows here. The sum tells us early whether one proof is
realistic or chunking (still inside the theorem) is needed in step 6.

**Estimate (4.2 final, Codex `9fa21be`, 7 Nov 2026; Python counts and allowances, not measured;
details in docs/census.md and evidence/census/size-estimate.md):**
- Rounds: proof arm 48,391; key 18,949; link 41.
- Compressions: **0.86–1.0M** in total.
  - Fiat-Shamir 454,742; of that, K3 190k and K8 216k.
  - Merkle 0.40–0.55M; K2 is most of it.
- Cells: hash at 19,893 per compression gives 22.6–26.4B; arithmetic 0.3–1.24B (K8 277–942M).
  **Total about 23–30B main cells.** Hash proving takes about 5.8–6.8 h at 24.5 ms per compression.
- **One physical Plonky3 proof is not plausible** (memory extrapolates to TBs). Chunking inside the
  one theorem is required. Hash-only chunk counts:
  - 53–62 chunks of 16,384 compressions (about 62 GB each);
  - 210–245 chunks of 4,096 (about 15.6 GB each, which fits in 16 GB).
  4.1's chunking and transcript binding are a core requirement; the chunk size stays a free layout
  parameter. **Chosen (Q7 = B):** chunks joined by digests of the carried state, about 0.7k–6k
  cells per cut, 5k–220k extra compressions in total (3–8%).
- **Merkle layout finding:** today's forest grid (`GridRow.LRowN`) has two N² arrays per level row.
  That is about 269M cells and up to 143,477 columns. A sorted-neighbour layout (41–200 cells per
  slot per level) is needed (4.3).
- Kernel ties are cheap: 36 `FlashVerify.Census` theorems, each under 1 s of kernel time; the four
  modules build in under 10 s each on a laptop. Imported from Codex `9fa21be` with
  `Census.Total` (`census_total`, `key_rounds_dry`); all in `FlashVerify/Axioms.lean`.

| Piece | Cells | Notes |
|---|---|---|
| K3 chunk row, log as its own table (G1, a0aa19e) | 1423 main columns (was 2253); log table row 956 columns × 8 rows; honest K3 proof 1.82M main cells (was 1.74M), prove 2.20 s, 0.48 GB | Lean build of K3Chunk: 494 s at **19.35 GB** (`circuit_proof_start` alone 16.1 GB). Doesn't fit in 16 GB: needs a larger machine, or move the round pulls' message words and the two CutHashes into tables |
| Sumcheck round gadget `PscRound n f` (4.3, `176c047`) | **3 + 3(n+1) per round**: 12 at eq2/sum2 (n = 2), 15 at sum3 | proved for every n (`round_localLength`); one degree-2 triple + Horner. Next to ~3 FS compressions per K3 round (190k / 62.5k, ≈ 60k cells) it is ~0.02% |
| Round row (sequence device, `pscSeq`) | ≈ 3·(3 + 3m) + (3n + 3) + 1 + 12 ≈ 0.35k at m = 37 challenges | estimate, not measured: the row carries (k, x, xEnd), x = claim + challenge vector; drops to ~30 if the challenges go to a side log (contract 14.2) |
| Carried state, model/request boundary | ~6.3k | counted from types (not evaluated) |
| Carried state inside a link, naive | ≥ 50k (key K3: 5,289 / 5,020 slots × 10) | counted; `Fork` arrays; plus `Psc.r`/`vars` ≈ 30–40k at a key lookup's end (contract 14.3) |
| Carried state between links, proof-file first chain | ~~≥ 135–143k~~ K10 output 24.6k (old mask vector) or 49.2k (with fresh weights) per link | corrected 8 Nov (4.6 prep job 3): each link's mask rows end at its K10; its output goes to the next K2 (contract 14.3) |
| Carried state after side log + compact encoding | ≈ 0.4–3k per cut | contract 14.2 design |
| Side-log absorb `Absorb.circuit` (4.3, `af3dd98`) | **106 cells per 10 logged cells** + one `blake2b_f` row (≈ 19.9k) | proved (`absorb_localLength`); ≈ 2k cells per logged cell per pass, write + read = 2 passes |
| Cut inside a sumcheck, challenges logged (`roundLogState`, `ca70138`) | **23 cells** (claim 3, digest 8, count 1, tail 10, length 1) | proved (`roundCut_size`); was 3 + 3·len (≈ 0.11k at len 37) |
| Per log carried at a cut | 20 cells (digest as 4 words, count, 10-cell tail, length) | 4.1's 14.2 counted 44 with a 32-byte digest |
| Cut inside a link, whole compact state | ≈ 0.2–0.5k | estimate: compact `Fork` core ~150 + hot tail ≤ 100 + 2–3 logs × 20 + round state 23 + chain carry ~10; `Fork`/`Psc` relation not built |
| Cut between links (proof file, first chain) | ≈ 0.1–1.3k + uncounted | chain carry, roots ≤ 1.2k (or a log), mask-row and `pending` logs 20 each; 4.6 prep job 2: `sampleRows` 9,075, table key 6,234 (K15 ×2), key K14 120, link K15 33; K12 dense accumulator 98k–197k must not be cut (contract 14.7) |
| Model/request boundary | 6.3k now; ≈ 40 if `e.rcd` goes to a log | `e.rcd` is frozen data (written once by the model side) |
| K1 send chunk (K1-C, `proof:c1:l0:p1`, `a067739`; generated `slice-k1/out/k1.rs`) | cut cells **142**; step row **7,583** columns (297 inputs; adapter + `Send.circuit` range bits most of the rest); entry / exit rows **1,605** each (143 inputs, cut digest); `round:SEND seed` row **1,879** (K = 144 blocks); `round:SEND answer` row **63**; one row per table at this instance | measured from the export (lowering 57 s, 3.0 GB); compressions per chunk not yet counted from `--stats` |
| K2 position chunk (K2-C part 1, enc-k12 21266c5..75f03b6) | **319 cells per position**, 65-cell cut; fixture 219 positions = 2 chunks at cap 110 | measured (fixture). Column log ≈ 22 compressions per position (≈ 4.8k per block), not in contract 16.2 |
| K8 chunk C (K8-7, lookup 76f72f7, a3fa81d, 8456951) | 14,395 known compressions, **376.2M cells**; add kernels 17.7M; with the B/C value blob (44,475 cells, 4,448 write + 4,448 read compressions) chunk C = **20,061 + cuts > 16,384** | measured by export/replay; **over the 16k cap by ≈ 3.7k + cuts** (Batch, CL-1e). 19,893 cells per compression measured (K8Cost) |
| K8 consumer cut (K8-5, lookup f77eb44) | 8 cells | proved |
| K3 key blob cut (K3-10 state part, lookup 210daa9) | KBCut **29 cells**; ≈ 5.0k compressions per cut | measured; contract 16.2's vp/Psc.r sizes are low (53.5k/27.3k, not 15.9k/28.7k) |
| K13 pile, recipe payload (K13-5b, batch bd3158a) | ≤ ≈ 2.2k cells per link (cap 22k); pile ≤ ≈ 28k cells (≈ 0.6% of the run); 21 cells per cut | upper estimate from planner numbers. The full-row payload (K13-5) was ≈ 7.1M cells/row and is dropped |
| K10 forms by value (FV-2, batch a97e875) | c tensors over all closings 760,915 → **74,569** (9.8%); fixLow ≈ 1.14G → ≈ 0.11G cells | tensor count computed by `decide`; cells estimated |
| K10 c by recipe (FV-1, batch 8adca2c) | ≤ 3(2+k) ≤ 36 cells per link | proved (`cells_le`) |
| BX-1 batch row (batch a986ab0) | 6 + 3D cells per row (BatStep + MaskStep) | proved; the maskSum table is unpriced |
| K7 reply chunk (K7-1b, head 34f0e1d) | slice-k7 at nP 24, nO 1001: prove 1.21 s, verify 0.11 s, proof 2.55 MB (arm64 laptop) | measured; honest accepted, 15 negatives rejected |
| G2 counter chain (slice-cnt, head) | prove 0.49 s at n = 4 to 6.2 s at n = 262,144; proof ≈ 2.05 MB | measured; below ≈ 16k steps the 65,536-row byte_xor table dominates |
| Switch fragment (SW-0i, enc-sw a187a83) | **1,413 cells** | per contract 17 (relational c, AtR) |
| Merkle grid row (RC-2, head e17341b) | **971 / 1641 / 1512 cells per row** (cursor dropped) | from the row circuit; replaces the forest grid's ≈ 269M cells, up to 143k columns |
| Lean: full build of main (9 Nov) | 36,463 jobs, peak **18.0–19.4 GB** | `Pilot.K3Chunk` alone > 12 GB; full builds need about 20 GB of memory |

## 6. Parallelism and resources

**Critical path:** 4.0 → 4.1 → 4.3 → 4.5 → 4.6 → 4.7 → 4.8. 4.2 runs in parallel with 4.1, and 4.4
in parallel with 4.3. Real parallelism starts only at 4.6.

**Bottlenecks:** 4.1 is serial; Lean memory (a cold upstream build peaked near 197 GiB). Compute for
proving matters only from step 5 on.

(Removed for the public package: operational notes.)

## 7. The Codex pack: what to import, and when

(Removed for the public package: operational notes.)

## 8. Risks

- **Effort:** measured at the 4.5 pilot exit: ≈ 59–116 agent-days, about 2–4 calendar months (section 5, final re-estimate).
- **K12/K14:** large upstream proofs; split them after 4.2, not before.
- **Circuit size:** K3's rounds and K8's words; the size tracker shows it early.
- **Lean scale:** schedule constants and 48k rounds must go through generic lemmas and upstream's
  public-file theorems, not elaboration of every instance.
- **Upstream builds:** `Johnson.PV.MFullQ` overflows the stack on a 16 GB laptop (`Slice.EntryRunAny`). Any upstream module we cannot build is a risk to 4.7.
- **Side log (Q7 = B), open flags from 4.3 (contract.md 14.7–14.8, 7 Nov 2026).** None forces A
  yet; each is checked when the piece that owns it lands:
  - ~~the mask rows' consumer reads at least 143k cells across more than one chunk~~ **answered
    (8 Nov, 4.6 prep job 3):** the rows are consumed by each link's
    K10 in the first chain, not the second chain. The real risks are K10's output carried to the next
    K2 (24.6k–49.2k cells per link; logging it at all 25 closings is 8.2–14.2% or 16.4–28.3% of the
    baseline) and K12's dense, non-streaming accumulator (98k cells in the first chain's last test).
    Doesn't force A. **Task CS-0** (cut schedule and certifying the overhead) owns it;
  - cores counted in part by 4.6 prep job 2: sample rows 9,075,
    table key 6,234 (K15 holds two), key K14 120, link K15 33; full expansion of key pending vectors
    fails (188–326%), the recipe form doesn't. 25% is open until CS-0's cut schedule;
  - the real Fork/Psc relation (`Psc.start`, weights, `trees.L`, `gotF`, hot tail) is mechanical
    with `splitOf` but laborious; the 4.5 K3 pilot builds the first one and measures it;
  - overhead measured at the 4.5 pilot exit (8 Nov): in-link side log ≈ 19–29 % of a K3 place's
    own hashing (at the 25% line), cut digests ≈ 0.15 % per chunk; whole-link chunks keep the total
    near ~10 %.
- **Later optimization, not now (8 Nov 2026):** key-K3 in-link cuts log the challenges, at
  about 0.5 compressions per round. Over the key file's ~18.8k K3 rounds that is about 9.4k
  compressions, about 1% of the total. The challenges are functions of the public transcript, so a
  `StateRelR` that can see the transcript (or its digest) could drop them. That is a Compose change,
  worth doing only if step 6 needs the last percent.
