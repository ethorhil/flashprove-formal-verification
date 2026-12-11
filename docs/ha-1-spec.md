# HA-1: the hear arithmetic of K3, K4 and K5 — inventory and gadget spec

Card HA-1 (decision of 9 Nov: "Multi-shape chunks and the hear arithmetic").
This file is the **inventory and the gadget list**, not the gadgets. Nothing here is proved or built.
Tags: **[read]** = read off upstream or our files; **[derived]** = counted from the stored plans
(`K5Chain.planStrS`, Lookup's `K3ChunkKey.planStr0` (commit 68edee1 of the working repository), `fixtures/k4/payload.json`)
and the stage scripts; **[guess]** = an estimate.

Instances counted:
- **K5**: one group step, `proof:c1:l1:p3`, own rounds `armAW.2.1` (lt 10, lgk 3, NP 20, Lam 4,
  planeMessages 2, score [(17,20),(14,20)], e 13, valueM 16, valueD 13, attained 20, bits 17;
  `Johnson/AtFull/Public/Owners.lean:135`). 162 rounds. All 12 groups are the same shape.
- **K4**: one layer step, `proof:c1:l0:p3` (group 0, so the embedding's extras are present). 170 rounds.
- **K3**: one place, `key:c1:l0:p2`. 9,581 rounds, 12 shapes.

Upstream paths are relative to `../upstream/FlashProve/lean`.

## 0. Findings first

1. **Two upstream engines, one arithmetic.** K3 and K5 run `Johnson/Desc/Part/MaskedSum4.lean`
   (`hear`/`row`/`whole`, `Var`, `hidingAt`, `powersFrom`). K4 runs the engine
   `OnBytes/K/Kc/Flat.lean` (`pscBegin`/`pscRound`/`pscEnds`/`pscRow` over `Model.Psc`, `Weight`,
   `Psc.hidingWalk`, `Model.powers`). They compute the same things (begin claim `mu + eps·T`, the
   rounds, `hideRun` writes, the row form). Upstream has the bridge `toPsc`/`weightOf`
   (`Johnson/Desc/First/Look/Via/Rounds.lean:297-309`). One gadget set serves both; the spec side
   needs one bridge file (gadget G0 below).
2. **Most ledger writes are plan data.** Each sumcheck writes its hiding polynomial's coefficients
   as `(0 shown, factor −1)` under a plan-fixed slot range. Only two kinds of write carry a prover
   value: scalars taken outside a sumcheck (`take`/`claimsIn`, factor 1) and end values (factor β).
   - K3 place: 982 value writes and 16,835 skeleton writes.
   - K5 group: 543 value writes and 529 skeleton writes.
   - K4 layer step: 473 value writes and 293 skeleton writes.

   This fits the B/C rule ("skeleton plus value blob") and contract rule 3 ("recipes carry
   no cells"). The skeleton costs no cells.
3. **The round coefficients never reach the ledger as values.** Their slots hold the hiding
   coefficients (0 shown). So the `vp` blob at a cut holds only the value writes. Lookup's K3-C cut
   table (`3·scalars` cells) is an upper bound. For K3 the real `vp` blob is ~982 E3 per place
   [derived]. It still needs the challenges `r`, if rows are kept as recipes (item 5).
4. **K5's hear makes no row.** `sum` calls `MaskedSum.row h 0 {} G` and drops the form; only its
   skeleton writes stay (`K5AttentionKind.lean:131`). K5's row forms are made later, by its claim
   runs (K5-4). So K5's hear is ledger writes, begins, rounds, end values, batch powers and
   batched forms only. That makes it the easiest first user.
5. **Rows dominate K3.** 491 rows are made during hear, with about 8.2k E3 products for the hiding
   walk. That is 8.2k of the ~11.8k HA gadgets per place [derived]. The rows are claims (K3
   "objects"), used only where claims are batched. Recommendation: lay a row on the step as a
   **recipe** (first slot, plan-fixed variables, the challenges already in the heard table, the
   claim, eps, S0, T). Compute the coefficients with the same RowForm gadget where the claim is
   used.
6. **Corrections to the earlier K5-C notes.** A K5 group step runs **8** masked sums, not seven:
   2 score units, division, below, on, atIndex, key, cells. It draws **4** batch elements, not
   three: gam (2 rows), om, om′, om″ (20 rows each). The other counts there (1,072 slots,
   162 rounds) agree.
7. **`decide` adds no arithmetic** for any of the three kinds. Beyond `hear`, it only tests state
   flags and plan constants:
   - K3: `F.next == p.first`, `F.ns == p.ns` (`Via/Rounds.lean:364-367`).
   - K4: owed, table fit, strict reading, the lookup's return.
   - K5: owed, ledger, left-over, the lay conditions.

   **`lay` is pure state assembly** in all three: K5 `Seat.lay` → `K5Seat.laid`; K4 `laidS`;
   K3 `seat.put`.
8. **Ledger reads cross step rows.** Values are read rounds after they are written. Examples:
   K5's key sum reads atIndex's end values; K4's merge reads 33 claim slots [guess]. A VM table may
   pull a finished channel but not push to one (docs/lean-pitfalls.md, "Chains of rows"). So the
   ledger cannot be a channel that step rows push. Proposal (G1): a **prover-filled, index-keyed
   ledger table**, finished, which step rows pull for both writes and reads. Its content is the
   value blob hashed at the exit cut.

## 1. Inventory: every arithmetic operation in `hear` / `decide` / `lay` beyond the plain Psc round

"Psc round" (the running claim through one round, `Round.PscRound`, `pscSeq`) is covered by
`FlashVerify/Round/Psc.lean` and is not listed. Its counts are given for scale only: K5 141, K4 144
and K3 8,155 rounds per step [derived].

Counts are **per K5 group step / per K4 layer step / per K3 place** [derived unless tagged].

| # | Operation | Upstream (file:line) | Kinds | K5 | K4 | K3 |
|---|-----------|----------------------|-------|----|----|----|
| 1 | **Value write, factor 1** (take / claimsIn): `hideRun first v 1` | MaskedSum-K5 `K5AttentionKind.lean:116-124` (`take`); Fl `Flat.lean:210-215` (`claimsIn`) | K4, K5 | 59 scalars in 9 takes | 131 (sW 72, sPv 56, 2×sCl, sVE) | 0 (lead 0) |
| 2 | **Value write, factor β** (end values) | `MaskedSum4.lean:240` (`hear` step 5); `Flat.lean:257-258` (`pscEnds`) | all | 484 (7×40 + 204) | 342 (2+32+266+37+2+2+1) | 982 |
| 3 | **Skeleton write** `(0, −1)` on the H-coefficient range | `MaskedSum4.lean:249` (`row` step 7); `Flat.lean:264` (`pscRow`) | all | 529 (8 sums, rows dropped) | 232 in hear (5 rows) + 61 in CLAIMS | 16,835 (incl. the leaves' sum, written in `planesV`) |
| 4 | **Slot counter / room** (`next` moves, `FreeIn`, `ns`) | `Flat.lean:201` (`takeSlots`); `Hide.lean:252-270` (`hide`, `hideRun`) | all | 1,072 slots | 766 slots | 17,817 slots |
| 5 | **Slot read** `shown j` | `Hide.lean:272`; `MaskedSum4.lean:256` (`shownEnds`); `Flat.lean:308` (`shownRun`) | all | 46 (6 single + 2×20 batched) | ~110+ [guess: 72 norms, ~33 merge, stack shownRun NVIRT+NCLp, fvp, single slots] | ~1.5k [derived: 2 per level step-down × 440, 40 in cT, end values read for S0 ~982] |
| 6 | **Form value** `publicPart C = const + Σ coef·shown` | `Hide.lean:277` | all | 8 (6 one-slot, 2 of 20 terms) | 7 (norms 72 terms, merge ~33, routed LamM, 4 one-slot) | 492 (most 1–2 terms; table root cT 64 terms) |
| 7 | **Begin claim** `mu + eps·T` | `MaskedSum4.lean:237`; `Flat.lean:224` (`pscBeginAt`) | all | 8 | 7 | 492 |
| 8 | **End round** (Y, equality weight at 0, `atZero (dY+1)`) | `MaskedSum4.lean:88-92` (`Call.all`); `Flat.lean:250-260` | all | 8 (7 with dY = 2, key dY = 11) | 7 (dY 2,2,1,2,2,2,1) | 491 (452 dY = 2, 39 dY = 3) |
| 9 | **End term S0** (summand on the shown ends) | K3: `Via/Rounds.lean:167-177` (tie `v0 − a·v1²·v2`, squares `v0²·v1`), `:179` (parts `v0·v1`), `ProdV/Level.lean:85` (levels `v0·v1`), `:262` (bits `x² − x`); K4: `Flat.lean:282` (`levelIn` `vL·vR`), `Hear.lean:146` (`As·Bs`), `:98` (S0 = 0) | K3, K4 | — (S0 = 0, row dropped) | 5 (norms, stack, gated, routed products; terms 0) | 491 (440 levels, 1 tie, 38 squares, 11 parts, 1 bits) |
| 10 | **Hiding walk** `hidingAt` / `Psc.walk` (u(r) and P) | `MaskedSum4.lean:137-150`; `Iop/Psc.lean:171`; `Model/Psc.lean:176` | K3, K4 (K5 in CLAIMS) | — | 5 walks, 232 coefficients (stack: plain, so suffix products) | 491 walks, ~16.8k coefficients, all point vars (P = 1) |
| 11 | **Row form** `−(c − eps·S0) + ⟨u, H⟩ + eps·P·(T − C) + eps·kept` | `MaskedSum4.lean:247-253`; `Model/Psc.lean:179-183` | K3, K4 (K5 in CLAIMS) | — | 5 in hear (+2 in CLAIMS) | 491 in hear (+1 in `planesV`) |
| 12 | **Batch powers** (one drawn x, powers from power 0) | `MaskedSum4.lean:137` (`powersFrom`), `K5AttentionKind.lean:145-148`; `Flat.lean:186-189` → `Model/Frame.lean:84` (`powers`) | K4, K5 | 4 (2 + 20 + 20 + 20 members) | 4 (gp 9, omV 56, om 2, rho NCL ~33 [guess]) | 0 |
| 13 | **Batched affine form** Σ w_b·slot(first + step·b + off) | `K5AttentionKind.lean:151`; K4 `Merge.lean:60` (`wsForkStart`), `Hear.lean:160-162` (`gatedC`), `Layer.lean:109` (`normsStart`) | K4, K5 | 2 (atIndex: step 1; key: step 2, off 1) | 3 (+ joinStart, kind-specific) | ~1 (cT, `Via/Rounds.lean:247`) |
| 14 | **Equality table** `eqTab z` | `Model/Frame.lean:112` | K3, K4 | — | 3 (rhoI 3 coords, rhoM 1, zy in joinStart) | 1 (rhoT, mu = 6: 64 entries) |
| 15 | **Nonzero test** ("coin-zero" eps ≠ 0; Y's β ≠ 0) | K4 `Hear.lean:97`; K3 `Via/Rounds.lean:151`, `ProdV/Level.lean:90` | K3, K4 | 0 (β ≠ 0 "tested by nobody") | 1 | 491 (may be free: the "PSC Y" entry is never-0, see the note on row 15) |
| 16 | **Form scale** `KT = row·(−1/eps)` | K4 `Hear.lean:99` | K4 | — | 1 (22 slots + const) | — |
| 17 | **Step down** (next point `xi :: r`, next form `(1−xi)·sL + xi·sR`) | `ProdV/Level.lean:106` | K3 | — | (K4's LINE `tau` goes to CLAIMS) | 440 |
| 18 | **Merge / fork values** (`wsForkMerge`: powers rho, form, sumcheck, `fvp = shown sFv`) | `Merge.lean:73-80`; `QuietLink.lean:63` (`flatForkEnd`) | K4 | — | 1 | — |
| 19 | **Point / draw store** (drawn elements kept, no arithmetic) | `K5AttentionKind.lean:136` (`close`); `Flat.lean:181` (`point`); `Via/Rounds.lean:128` (`drawsV`) | all | 30 + 4 batch x | 10+16+7+3+1 points, 4 x, 3 LINE tau | 6 + 14 + 440 xi + 1 alpha |
| 20 | **Kind-specific form builders** | K4 `Hear.lean:107` (`joinStart`: `joinPart`, padding sum), `:144` (`stackEnd`, panels), `:77` (merged-point equality), `:189` (`weightClaims`); K3 `f.factor θ α` (`Via/Rounds.lean:240`) | K3, K4 | — | 4 (sizes not counted: open) | 1 |
| 21 | **Owed-claim entries** (`Hr.owe`, a counter) | `Via/Rounds.lean:233-235` | K3 | — | — | 3 |
| 22 | **decide tests** (flags and plan constants, no arithmetic) | K5 `K5AttentionKind.lean:191-196`; K4 `Block.lean` `hearAt`; K3 `Via/Rounds.lean:362-369` | all | 5 tests | 6 tests | 5 tests |
| 23 | **lay** (state assembly: ledger G and the heard record) | K5 `K5AttentionKind.lean:184-189` → `K5Seat.laid`; K4 `K4Decide.laidS`; K3 `seat.put` | all | 1 | 1 | 1 |

Notes:
- Row 3 for K4: the rows of sumchecks 2 (row products) and 7 (merge) are made in CLAIMS
  (`formsFront`/`formsBack`, `K4Hear.lean` table). Their 61 skeleton slots are written there.
- Row 15 for K3: upstream's general step asks only that a drawn element is not all-zero words, and
  the Y entry declares `never0 = 1` (`K3ChunkKey.s3/s4`, the fourth `ent` argument). If
  `RoundFactD`'s drawn-element guarantee carries "≠ 0", K3's 491 tests are free. Otherwise each
  needs an `E3.Inv` (3 cells). To check in G10.
- K5 slot count check: 59 + 529 + 484 = 1,072 = `slotsOf (script armAW.2.1)` (tested in K5-C).
  K4: 131 + 342 + 293 = 766 [derived]. K3: 0 + 982 + 16,835 = 17,817 [derived].

## 2. The merged gadget list

Field cells: E3 = 3 cells. `E3.Mul`, `E3.MAdd`, `E3.FoldPair` and `E3.Inv` (`FlashVerify/Field/E3.lean`)
are **3 witness cells and 3 degree-2 constraints** each. Every gadget below is degree ≤ 2. Lookup
messages are linear in cells (`(j, v)` tuples), well under the rule: lookups ≤ 2, rows ≤ 3. The one place degree 3 helps is the end term `v0·v1²·v2` (G9). It can be one
degree-3 row constraint instead of three Mul gadgets.

"Spec side" names the lemma that already states what the gadget must meet. **to add** = not yet
written; hours are inside the gadget's estimate.

| id | Gadget | Inputs → outputs (cells) | Spec it meets | Spec side (existing / to add) | Cost | Est. h |
|----|--------|--------------------------|---------------|-------------------------------|------|--------|
| G0 | **Engine bridge** (spec only) | — | `MaskedSum.hear/row` ↔ `Fl.pscBegin/pscEnds/pscRow`; `Var` ↔ `Weight`; `hidingAt` ↔ `Psc.hidingWalk`; `powersFrom` ↔ `Model.powers` | upstream `toPsc`, `weightOf` (`Via/Rounds.lean:297-309`); K4Hear `Sc`/`beginP`/`endedP`; **to add**: `powers_eq_powersFrom`, `hidingAt_eq_walk` | 0 | 2–3 |
| G1 | **LedgerTable**: prover-filled table, row k = value slot `j_k` (plan map), cells `(k, vp)`; finished; step rows pull it | write: `(k, vp)` pull by the writer step (vp = its computed or read value); content → exit blob through `CutHashI` | write-once ledger: `hide`/`hideRun` on free slots; `shown j = vp` after the write | K3Tie `setW`, `applyW`, `runW`, `hideRun_eq`, `steps_eq`, `freeIn_setW`, `runW_frame`, `applyW_ns/next/sizes`; **to add**: `take_eq` (K5 `take` = `runW F.next v 1`, via `hideRun_eq`), the "function table" lemma (one value per index) | per value slot: 1 table row (4 cells + multiplicity); 4 cells per pull; blob ≈ 3 cells per slot hashed (~1 compression per 5 E3) | 6–8 |
| G2 | **SlotRead** | `j` (plan) → `vp` (3) | `F.shown j = some vp` | K3Tie `whole_eq`'s `shownEnds` step (`hsh`), `runW_frame`; **to add**: `shown_applyW` (read after a run) and the entry-blob seeding for slots written before the chunk | 4 cells per pull | 1–2 |
| G3 | **FormValue** (publicPart of a plan-shaped form) | k reads `v_b`, weights `w_b` (cells or consts), const → T (3) | `F.publicPart C = some T`, C = const + Σ w_b·slot(s_b) | K5Sum `batched_eq/_zero/_succ` (form shape); **to add**: `publicPart_eq` (foldlM = sum of `coef·shown`) | k MAdd = 3k cells (+ k G2) | 2–3 |
| G4 | **Begin** | mu (3, from the message), eps (3, drawn), T (3) → c0 (3) | `claim = mu + eps·T`; record start/target/eps/first | K4Hear `beginP`, `Sc`; K4Decide `pscBegin_out`; K3Tie `heardOf` | 1 MAdd = 3 cells | 1 |
| G5 | **EndRound + EndValues** | c (3), dY sent (3dY), β (3) → c' (3); n end values (3n) → n G1 writes with factor β | `Round.PscRound dY 0` at moments `(1,0,…,0)` (equality at 0); `hideRun sEnd v β` | Round/Psc `round_spec_tie`, `equality_fixedInv`; K3Tie `tieClaim_round` (pattern), `whole_eq` (`wholeW` first part); K4Hear `sc_endP`, `endedP_same` | PscRound(dY) + n G1 pulls; factor β is a recipe (per-sum β in the heard table) | 2 |
| G6 | **Powers** | x (3), n (plan) → n members (3n) | `powersFrom x n 1` (= `Model.powers x n`) | K5Sum `batch_eq`, `batch_iff`, `powersFrom_getD`, `powersFrom_length`; Batch K13Batt `tw_powersLoop`; G0 bridge | n − 1 Mul = 3(n−1) cells | 2 |
| G7 | **HidingWalk** | the sum's challenges (from the heard table), plan vars → u (3·|u|), P (3) | `hidingAt (vars.zip r)` / `Psc.walk` read in the field | Batch K13Batt `hideM`, `tw_hidingWalk` (plain 3 only); K3Tie `tie_hiding` (one var); **to add**: `tw_hidingAt` for mixed point/plain vars | point var: d − 2 Mul; plain var: d − 1 Mul + 1 for the suffix product P (needs a reverse pass or one Inv per var, below) | 5–7 |
| G8 | **RowForm** | first (plan), c, eps, S0, T, C's coefficients (plan or cells), u, P → row record: const (3) + slot coefficients, or the recipe (no cells) | `MaskedSum.row` / `Psc.rowForm` and its skeleton writes | K3Tie `whole_eq` (form = `rowForm …`), `tie_row`, `onSlots_eq`, `addMul_ents/slots/const`; K4Decide `pscRow_out`; **to add**: generic `rowForm_tw` (ents, slots, const in the field) | const: 2–3 Mul (+1 per C slot); coefficients: G7 | 4–6 |
| G9 | **EndTerm** (menu: `a·b`, `a²·b`, `v0 − k·v1²·v2`, `x² − x`, 0) | ≤ 3 end values (3 each), const → S0 (3) | the caller's `endTerm` | K3Tie `tieEnd`; upstream `ProdV.level`, `tieV`, `partsV`, `bitsCall`, `levelIn` | 1–3 Mul (or one degree-3 row) | 1–2 |
| G10 | **NonZero + Scale** | a (3) → a⁻¹ (3); optional form scale by −a⁻¹ | `isZeroE a = false`; `KT = row.scale (−1/eps)` | E3 `invSpec`; K4Hear `HearRuns.terms` | Inv = 3 cells; scale = 1 Mul per coefficient | 1–2 |
| G11 | **StepDown** (K3 levels) | vL, vR (G2), xi (drawn) → next T (3); next form and point as recipe | `ProdV.stepDown` then `publicPart` | E3 `foldSpec` (a + g·(b − a)); **to add**: `stepDown_publicPart` | 1 FoldPair = 3 cells | 1 |
| G12 | **EqTab** (exists) | k coords → 2^k entries | `eqTab z` | `FlashVerify/Field/EqTable.lean` (`EqTable k`) | 2^k − 1 Mul | 0.5 (wiring) |
| G13 | **HeardTable + Lay**: challenges r, eps, claim, T, β and points, indexed by position or sum (same table pattern as G1); the step's lay writes the record's value fields | drawn and computed values → table rows; plan fields (first, sEnd, vars, forms' shapes) are recipes | K5 `laid` (Heard + G); K4 `laidS`; K3 `seat.put` | K5Seat `laid`, `lay_some_iff`, `decide_iff`, `decide_frame`; K4Decide `laidS`, `decide_iff`, `decide_frame`; K4Hear `HearRuns`; Lookup K3-8 seat | per value: 1 table row, 4 cells | 4–6 |
| G14 | **Counter / Room** | entry cut's `next` and `ns` → equality with the plan constants | `F.next = p.first + offset(pos)`, `FreeIn F next (next + k)`, `next ≤ ns` | K3Tie `FreeIn` lemmas; K5HearOk "free slots" premise; K4 `hear_returns` room | 1 linear constraint per chunk + 1 range check | 1–2 |

Total for the generic set: **33–48 h** [guess]. That is the gadgets with their spec ties. It leaves
out each kind's small-step `hear` (next section).

### Composites (no new cells: wiring of the gadgets)
- **Sum** = G4 → `pscSeq` rounds (Round/Psc) → G5 → (optionally) G9 + G8. The spec side for the
  whole sum already exists for each engine:
  - K3Tie `whole_eq` (MaskedSum: K3 and K5's `sum`, via K5Sum `sum_of_whole`/`sum_eq`);
  - K4Hear `Sc`, `sc_endP`, `levelIn_run`, `tscIn_run`, `hearStack_run`, `flatForkEnd_run` (Fl).
- **Take** (K5 `take`, K4 `claimsIn`) = n G1 writes with factor 1, read off the message.
- **Batch** = G6 on the round's one drawn element. The batched start form = G3 over G6's members.
- **Merge** (K4) = G6 (rho) + G3 (`wsForkStart`) + Sum (dY 1, 1 value) + G2 (`fvp`).
- **Level** (K3 `ProdV.level`) = Sum with G9 `vL·vR` + G10 (β) + G11.

### Per-step HA cost (rough)
Counts cover HA gadgets and table pulls, not the Psc rounds, the message parse or the chain.

| | K5 group | K4 layer step | K3 place |
|---|---|---|---|
| arithmetic gadgets | ~106 (8 G4, 40 G3, 58 G6) → ~0.3k cells | ~600 (7 G4, ~150 G3, ~10 G12, 96 G6, ~250 G7/G8, ~25 G10, ~5 G9) → ~1.8k cells, + joinStart/stackEnd (open) | ~11.8k (492 G4, 8.2k G7, ~1.5k G8 consts, 531 G9, 440 G11, ≤ 491 G10, 63 G12, ~100 G3) → ~35k cells; ~6k cells if rows are recipes (finding 5) |
| ledger table rows (G1) | 543 | 473 | 982 |
| heard-table rows (G13, E3 values) | ~200 (141 r, 30 point, 4 x, 8×(eps, claim, T)) | ~200 [guess] | ~9.6k (8,155 r + 492×(eps, claim, T)) |
| for scale: Psc rounds | 141 × 12–15 ≈ 2k cells | 144 × 12 ≈ 1.7k cells | 8,155 × 12 ≈ 98k cells |

## 3. Shared vs kind-specific

- **Shared by all three**: G1, G2, G3, G4, G5, G13, G14. G7 and G8 are used by all three as well:
  K3 and K4 in hear, K5 in its claim runs.
- **K4 + K5**: G6 batch powers. K3 uses G6 too, inside G7: `hidingAt` is built on `powersFrom`.
- **K3 + K4**: G9 end terms, G10 nonzero, G12 eqTab.
- **K3 only**: G11 step-down; the tie's end terms; `f.factor θ α`; `planesV` (CLAIMS, not hear).
- **K4 only** (owner K4-C; they use G3/G12, but their content is K4's): `joinStart` (`joinPart`
  per call, padding sum over `eqTab zy`), `stackEnd` (panels), `normsStart`'s weight products,
  `KT` (G10 scale), the merged-point equality (`Hear.lean:77`), `weightClaims`/`wsForkEnd` recs,
  `pointsOf`/`funsOf` (point assembly, no arithmetic).
- **K5 only**: nothing. K5's hear is G1/G3/G4/G5/G6/G13 plus the rounds.

## 4. Interface with MS-1 (what HA-1 needs from the multi-shape kind)

- **Per position**, the plan table (`planL`, Lookup's K3-C) should give the round shape and the HA
  micro-op constants. These are: the slot offset, the form-recipe id, the weight kind and moments,
  the sum's index, and the value-slot index. Today the plan table carries only `(p, shape + 1)`.
  Extra columns, or a second fixed table keyed by `p`, would carry the rest. Rule 3 holds: these
  are constants, so no witness cells.
- **Micro-ops per round shape** (K5 example, letters of `K5Chain.planStrS`):
  - `a`/`e`/`f`/`h`/`i` (PSC epsilon with a lead): Take writes, then G3 + G4.
  - `b`/`l`/`m`/`n`: PscRound.
  - `c`/`o`: G5 Y round.
  - `d`/`p`: end values (G1 with β).
  - `g`: G6.
  - `j`: point store (G13).
  - `k`: Take + G6 + G3 (atIndex's T can be made in the same step: the maxima are that round's
    lead, om is its draw).

  K3 and K4 map the same way: `LINE` → G11 / tau store; `BAT-sigma` → Take + G6; `JOIN`/`ZERO` →
  point store.
- **Carried VM state** for HA: the running claim c, eps, T and β of the open sum, and the next slot
  counter (≈ 13 cells). Challenges, points and values go to the G1/G13 tables, not the state, so
  the state does not grow with the shape.
- **Rows with plain variables** (K4 stack and merge; K5 in CLAIMS) need the suffix products
  Π_{j>l} r_j. Options:
  - (a) a closing row step that reads the sum's r's back from G13 (|vars| pulls, one pass);
  - (b) the row kept as a recipe and computed where the claim is used.

  Recommendation: (b), consistent with finding 5. Point-variable rows (all of K3; K4's eq2 sums)
  have P = 1 and coefficients `r_l^t`, so they can also be made in-step.

## 5. Suggested build order

1. **G1 + G2 + G14** (ledger table, reads, counter): every other gadget writes or reads it. Settle
   the "prover-filled indexed table" pattern and its blob digest through `CutHashI` first.
   - Its interface with MS-1's cut cells (entry-blob seeding of pre-chunk slots) is the first
     review point.
2. **G4, G5, G3, G0** → the Sum composite without row.
3. **G6, G13** → K5's whole hear as micro-ops. This is the first complete user: no rows, no
   nonzero, no kind-specific forms.
   - Check it on K5-C's PSC-round kind (`K5RunSeq/Step`) and the stored group.
4. **G7, G8, G9, G10** → K3's `sumV` and K4's five hear rows. Do the recipe vs value decision for
   rows before G8's circuit.
5. **G11, G12** → K3 levels and table root; K4 `normsStart`, `gatedC`.
6. Hand the kind-specific builders to their owners. K4-C gets `joinStart`, `stackEnd`, `KT` and the
   merged point. Lookup/K3-C gets the tie terms and `factor`.

**Not in HA-1, but needed after it** [guess]: each kind's small-step `hear` (the micro-op run) and
its equivalence with upstream `hear`.
- K5: 6–10 h (K5Rounds' `Cons` algebra and `hear_cons` give the stage structure).
- K4: 10–15 h (`hearFl_runs`/`HearRuns` give the seven sums).
- K3: 8–12 h (Lookup; `Via/Rounds.lean`'s pieces).

## 6. Hours summary

| Gadget | h |
|--------|---|
| G0 engine bridge | 2–3 |
| G1 ledger table | 6–8 |
| G2 slot read | 1–2 |
| G3 form value | 2–3 |
| G4 begin | 1 |
| G5 end round + values | 2 |
| G6 powers | 2 |
| G7 hiding walk | 5–7 |
| G8 row form | 4–6 |
| G9 end terms | 1–2 |
| G10 nonzero + scale | 1–2 |
| G11 step down | 1 |
| G12 eqTab wiring | 0.5 |
| G13 heard table + lay | 4–6 |
| G14 counter / room | 1–2 |
| **Total** | **≈ 33–48 h** [guess] |

## 7. Built (first batch, 9 Nov, `FlashVerify/Lane/Layers/HA/`)

**MS-1 r2 overrides sections 2 and 4 here (Fable review, commit 6e0e842): inside a chunk the ledger is
write-only.** There is no ledger table, no heard table and no pull-to-read. A writer absorbs its
writes into the running log handle carried in `C`, in 10-cell blocks through the pilot's
`LogAppend`/`LogTable.Pull`. A value read later in the same chunk rides in `C` (or is a premise
from an entry blob). So G1 is "absorb (slot, v, factor)", G2 is not a gadget (a carried cell), and
G13 logs the heard values into the same handle (as the pilot's `K3Log` stream mixes writes and
challenges). The skeleton writes (0, −1) are plan data and are not logged.

| id | file | circuit | soundness / completeness | spec side |
|----|------|---------|--------------------------|-----------|
| G1 | `LogWrite.lean` | `LogWrite t n` (one `LogTable.Pull t (8n)`, writes coded as `Ev.write`: 8 cells), `LogWriteTail t n` (`t + 8n < 10`: no cell) | `LogWrite.soundness`/`.completeness`, `LogWriteTail.soundness`/`.completeness` | `view_append` (new digest, `+ (t+L)/10` blocks, new tail of any `splitOf` state), `evF_enc` (cells = `Ser` codes of `us.map evOfW`), `writesOf_enc` |
| G1, capped (9 Nov) | `PullN.lean` | `PullN B m L` (`(m+1) B = L`, `B % 10 = 0`): one update of `L` cells as `m + 1` `pullIf en` of `log:0:B`, chained through `m` hint digests (`Dig`); `en` boolean asserted inside | `soundness`/`completeness` (`PullN` bundles them) | `NSpec`: on an enabled row `LogAppend.Spec 0` of the whole update, the same spec as one `LogTable.Pull 0 L`, so a row proof keeps its statement; `spec_chain` (pieces of whole blocks compose, `chunks10_append`); `NHonest`: the `mid` are the digests after each piece. Same cells in the same order, so the log stream, its decode (`writesOf`, `chalsOf`) and `view_append` are unchanged. Used by K5's values codes `d`/`p` with `B = 10` |
| G14 | `Counter.lean` | `CounterAt` (`FormalAssertion`, 1 linear constraint, 0 cells) | in the bundle | `next_val`, `freeIn_next`, `freeIn_runW`, `take_eq` (K5 `take` = `runW F.next v 1`) |
| G4, G5 (+ plain rounds) | `Begin.lean` | **lifted from commit c727439 of the working repository** (`K11HaLocal.lean`, names kept): `Begin`, `Plain n`, `EndRound n` | `plain_soundness`/`plain_completeness`, `end_soundness`/`end_completeness`; `Begin = MAdd` | `begin_tie`, `plain_tie`, `endRound_tie`; added `endRound_tie_ms` (MaskedSum form) |
| G3 | `FormValue.lean` | `FormValue k` (k MAdd) | `form_soundness`/`form_completeness` | `publicPart_eq`, `formValue_tie`, `batched_slots`/`batched_const`/`batched_value` |
| G0 | `Bridge.lean` | none | — | `tw_complete`, `tw_round`, `tw_after`, `powersFrom_eq`, `tw_powersFrom`, `tw_modelPowers`, `tw_hidingAt` (upstream `MaskedSumTie` at `Reading.gl`) |
| G6 | `Powers.lean` | `Powers k` (`k` hint cells checked by `k` products, `MulAssert`; output `1, x, m…`) | `pow_soundness`/`pow_completeness` | `powers_tie`, `batch_tie` (with `K5Sum.batch_iff`) |
| G13 | `Heard.lean` | `LogStep t nw nc` (one pull: `nw` writes then `nc` heard values as `Ev.chal`, 5 cells each) | `LogStep.soundness`/`.completeness` | `evH_enc`, `step_enc`, `chalsOf`, `step_readback`; lay: `heardOf_fields`, `laid_fields` (no arithmetic) |
| — | `K5Use.lean` | none (no step circuit) | — | `opsOf` (micro-ops per round), `opsOf_length`, `moves_eq`, `moves_ownC` (1072), `opsOf_ownC_length` (162), `auxOf` (slot, tail), `tail_lt` |

Degrees: every constraint is ≤ 2 (MAdd, PscRound, MulAssert); the pulls' messages are linear in
cells. Hours (actual, 9 Nov 01:42–02:45, ~1.1 h wall clock for the batch): G1 ~0.3 h, G14 ~0.1 h, G4/G5 lift ~0.1 h, G3 ~0.15 h,
G0 ~0.1 h, G6 ~0.2 h, G13 ~0.1 h, K5Use ~0.1 h. All far under the estimates (section 6).

Open after this batch: the represented ledger with plan-side skeleton writes (writes to distinct
slots commute; a `Rep` lemma for K5); the tail length `t` is a Lean constant per gadget, so a
shape step whose positions have different `t` needs one gated variant per `t` (≤ 10) or a step
per (shape, t); the `C` window for K5 (maxima + `om`, atIndex ends + `om'`). G7–G12: second batch below.

### Second batch (9 Nov, G7–G12, same directory)

**Rows are recipes (finding 5).** A hearing step lays a row as `RowRecipe` (plan data: `first`, the
variables' kinds and degrees, the start form's slots) plus values already logged or carried (claim,
`ε`, `T`, the challenges); `row_recipe`: `rowForm` reads nothing else. The coefficients are computed
**where the claim is used**: G7 blocks for `u` and `P`, G9 for `S0`, G8 `RowConst` for the constant and
the start slots. So G7/G8 are per-use gadgets, not hear-step gadgets.

| id | file | circuit (cells) | soundness / completeness | spec side |
|----|------|-----------------|--------------------------|-----------|
| G7 | `Walk.lean` | `Geo n` (run `s, s·r, …, s·r^n` from `n` hint cells, `n` `MulAssert`s, no cell); `WalkVar n` (one variable's block `P'·r^(t+1)`: 1 `E3.Mul` + `Geo n`) | `geo_soundness`/`geo_completeness`, `walk_soundness`/`walk_completeness` | `walkM` (the walk in the field), `tw_hidingAt_walk` (`hidingAt` read = `walkM`, **mixed plain/point**), `walkM_points` (all points: `P = 1`), `unit_tie`, `unitVar_tie` (K3: `Geo` at `s = r`, `d − 2` products per variable), `walkVar_tie` (general `P'`; plain: new `P` = the block's first member), `last_tie` |
| G8 | `Row.lean` | `RowConst k` (`εP`, constant `−(c − ε S0) + (T − C.const)·εP`, start coefficients `−w_b·εP`; `9 + 3k`) | `row_soundness`/`row_completeness` | `rowM`, `slotsM`, `rowForm_tw` (upstream `rowForm` read in the field: slots, constant, entries), `RowRecipe`/`recipeOf`/`row_recipe`, `rowConst_tie` (`kept = {}`: the row = `H` slots with `u`, start slots with `RowConst`'s coefficients, `RowConst`'s constant) |
| G9 | `EndTerm.lean` | `v₀·v₁` = `E3.Mul`; `Mul3` (`a·b·c`, one **degree-3** constraint per coordinate, 3 cells; squares at `(v₀, v₀, v₁)`); `EndTie` (`v₀ − a·v₁²·v₂`, 6); `EndBits` (`x² − x`, 3) | `mul3_`, `tie_`, `bits_soundness`/`completeness` | `endAB`/`endSq`/`endBits` (upstream's lambdas), `*_tw`, `tieEnd_tw`; `mul_end_tie`, `sq_end_tie`, `endTie_tie`, `endBits_tie` |
| G10 | `NonZero.lean` | `NzInv` (`a ≠ 0 ∧ c = a⁻¹` from `a·c = 1`, 3 cells, sound with no assumption; a `GeneralFormalCircuit`, `a ≠ 0` in `ProverAssumptions` only); `ScaleBy n` (`3n`) | `nzInv_gsoundness`, `nzInv_gcompleteness`, `scale_soundness`/`scale_completeness` | **K3's β: free** (`drawNZ_ne`, `times_spec`, `drawRound_elems`, `nz_of_roundOK`, `beta_ne_zero`); `isZeroE_of_tw`, `inv_tie`; `scale_tw`, `kt_tie` (K4 `KT = row.scale (−ε⁻¹)`) |
| G11 | `StepDown.lean` | `E3.FoldPair` at `(vL, vR, xi)` (3 cells); next point and form are a recipe | (`E3.fold_soundness`) | `stepDown_point`, `stepDown_form` (`(sL, 1 − xi)`, `(sR, xi)`, constant 0), `stepDown_publicPart`, `stepDown_tie` |
| G12 | `EqTab.lean` | `EqTab k` = `E3.EqTable k` fed the point reversed | (EqTable's) | `eqTab_tie` (entries = upstream `Model.eqTab z`, via `TokenRead.readV_eqTab`), `eqTab_draws_tie` (K3 `rhoT = ds.reverse`: cells = draws in drawn order) |

**The unchecked point (row 15) is settled: K3's 491 nonzero tests are free.** "PSC Y" has
`drawNZ = 1`; `RoundOK` says the drawn cells are `Fmt.drawRound` of the row, and `drawRound` draws
that element with `Fmt.drawNZ`, which never gives `(0, 0, 0)`. So a pulled round fact gives
`toE β ≠ 0` and `isZeroE (E.ofTriple β) = false` (the test `sumV`/`level` make) with no cell in the
hearing step (`nz_of_roundOK`, `beta_ne_zero`); `RoundFactD.row`'s `DrawNZE` pays for it once. K4's
`ε` (a plain draw) needs `NzInv` (3 cells).

Degrees: rows ≤ 3 (`Mul3` only), everything else ≤ 2; no lookup messages added. Hours (actual,
9 Nov 02:31–04:00, ~1.5 h wall clock): G7 ~0.35 h, G8 ~0.3 h, G9–G12 ~0.4 h together; all far under
the estimates (section 6: 12.5–18.5 h). Also: the layers branch was merged into main (c1eee92, for
the K3 files).

Open: a composite that chains the G7 blocks of one sum (the caller chains them; `walkM`'s equations
are the interface); `kept ≠ {}` in `RowConst` (no K3/K4 hear row has it; `rowForm_tw` covers it on the
spec side).
