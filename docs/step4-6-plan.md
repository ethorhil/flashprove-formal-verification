# Step 4.6 plan: the six lanes (draft, 8 Nov 2026)

Status: **plan for the owner's review. No lane work started.** PLAN.md and docs/step4-plan.md stay the
source of truth; this file breaks 4.6 into tasks. Hours are agent-hours; 1 agent-day = 8 agent-hours.

## Summary

- **Lane split** as in step4-plan.md 4.6: Encoding (K1, K2), Lookup and range (K3, K8), Layers
  (K4, K5), Head and reply (K6, K7, K11), Batch and close (K9, K10, K13), Proximity and link (K12,
  K14, K15). Each lane owns its own folder `FlashVerify/Lane/<Lane>/`, its fixtures, harness crates
  and tools (section 2). Two cross-lane pieces get one owner each: the **K1 send gadget** and the
  **shared switch gadgets** (Encoding), the **claim ledger** (Batch and close).
- **Fable's three decisions** (one design-review run, 8 Nov; section 3):
  1. **K8: lazy draws, fused consumer.** Never materialize the 55M trits. The RNG round hashes
     only the call that advances the chain and carries `rho`. The trit words are recomputed where
     they are consumed (`gam[c] = Σ_u t_{c,u}·θ^u` and the `gam ≠ 0` test, after θ is drawn), in the
     same chunk as their hash rows. About 120 cells per word, ≈ 210M cells in all (was ≈ 110M for
     the bits alone plus the consumer, counted as 277–942M), no side log, ~20 carried cells per cut.
  2. **K12/K14: one task per upstream executable part or block function.** Upstream's
     executables are the specs. No upstream soundness laws are re-proved (the ~150 `Coin/` files,
     `Shape/` are not our concern). K12 is one kind over a stage list; its proof is generic in the
     list.
  3. **K2 vs K12's switch: no agreement lemma.** Each lane proves its own step against its own
     upstream text (`Tw.K2.switchBehind` and `Tw.L9.switchBehind` differ, by upstream's own note).
     The sub-functions both call by name (`targetOk`, `rowsMade`, `locPositions`,
     `Positions.ofDraws`, `readOld`) are shared gadgets with one spec each. Encoding owns them and
     the cross-lane state layout (last K2's outputs = last K12's inputs).
- **First wave** (section 5): 12 tasks, chosen to front-load risk. Most need no chunk-row build, so
  they run before `LogAppend`-as-a-table lands: K8-0, K12-0, K14-0, SW-0, SW-1, K1-0, K3-1, K5-0,
  K13-0, CL-0, K6-0, K4-1.
- **Totals** (section 6, revised 8 Nov): 4.6 ≈ 770 agent-hours, **≈ 62–96 agent-days**; step 4 ≈ 76–132. **Calendar: 3–4.5 months for step 4, 7–10 weeks for 4.6** (Fable review): the serial chain G1 → Encoding → K2/K12 → blob interface → chunk kinds (cut schedule: contract 16, done) → 4.7/4.8 sets the length.
- **Open decisions** (section 7):
  1. K8: if K8-0 finds that `gam` is used at two transcript times, a second pass costs ≈ +15%
     cells; carrying `gam` through the side log costs about the same.
  2. Whether to allow degree-3 constraints, needed for K8's ~120 cells per word.

## 0. Where the groundwork stands (checked 8 Nov, ~14:15)

The step 4.5 K3 pilot had work uncommitted at this point: `FlashVerify/Pilot/LogTable.lean` (new, `logChannel`, `row`,
`Pull.circuit`) and edits to `K3Chunk`, `K3Ensemble`, `ExportK3`, `tools/k3_*`,
`fixtures/k3/input.json`. **Not landed yet:** `LogAppend` as its own table (no memory measurement
after it), many-row chunk tables, claim as a digest, `docs/lane-template.md`. Landed for 4.7 (they
help every lane): injective serializers for every chain state (`f5d9310`), the cell form and the
whole-state cut at a link boundary (`ebc8d44`).

**Gates:**
- **G1:** `LogTable` measured at ≤ ~6 GB for a chunk-row module (chunk-row modules were ~19 GB before it).
- **G2:** many-row chunk tables. Every lane's chunk kind copies these. (The claim digest moved to CL-1, owned by Batch. There is no G4: the orchestration plan's "G1–G4" means G1–G3 plus CS-0.)
- **CS-0: done** (contract.md section 16; PLAN decision 12, 8 Nov 2026). B stays, BLAKE2b only, no `Statement.lean` change; the chunk cap is a free parameter until step 5 (overhead ≈ 27–36 % at 8k-compression chunks, 16–24 % at 16k). **Every `-C` row follows its schedule (16.2):**
  - **Rule 0:** cuts only at block boundaries. The exceptions are Merkle openings (K2's LOC, K14's LOC, K15's LINK, K12's CS: split by position, for free) and K3/K4/K5 rounds (avoid). Never cut inside `Own.batch`, inside K10's fold, inside a K12 stage, or between θ and the door.
  - **Rule 1:** K8 is recomputed at the door. The relation holds `cfF` as ρ at K8 (8 cells); the door chunk hashes `SubM.trits ρ` and sums it.
  - **Rule 2:** frozen vectors are **blobs** (flat `stateHash`, 16 cells per compression, an 8-cell handle in the core): `d[0]`, the door row, a `vp` prefix, a K12 stage's `SingleRows`, a key lookup's `vp`/`r` prefix. Logs stay only for incremental data (a cut `Psc`, `pending`).
  - **Rule 3:** recipes carry no cells: `d[1]` from γ, `mf` from the plan and β, the K8 matrix from ρ, and **K12's and K10's form `c` from the challenge history** (16.3).
  - **Rule 4:** each first-chain link becomes four chunks, fused when they fit: **A** = K2 (position-split); **B** = K3a, K4/K5, K1; **C** = K1, K3b, K9 (θ, claims with the matrix recomputed, door); **D** = K10 (blobs in, BAT, FOLD, `d[0]` blob out).
  - No streaming `Own.batch` is needed: every batch stays inside one chunk.
  - Lean shared pieces (16.6 items 1–2): `Ledger.BlobFor` and blob components in `LogSplit` (~40 lines), recipes per component. **The hash for cut digests and blobs goes through one swappable interface** (PLAN decision 12; Poseidon2 may replace it in step 5, with the owner's OK).
- **G3:** `docs/lane-template.md`: the done steps of a chunk kind.

Tasks marked **(R)** below build a chunk row and wait for G1–G3. All other tasks are lemma or
gadget work, check with one module at ≤ 5 GB, and can start now.

## 1. Task cards (step 4.6-0)

Each row is the full brief; chunk kinds also follow `docs/lane-template.md`. Upstream paths are relative to `../upstream/FlashProve/lean/`; our paths to the repo root.

**Done checks, used by every row:**
- **D-N (note):** a short note per task `<Id>`, in simple words with file:line references. Mark each
  fact "read" or "guess", and give the next tasks' re-estimates.
- **D-L (lemma):** the module is under the lane's folder `FlashVerify/Lane/<Lane>/` and checks with
  `lake env lean <file>` (one module, ≤ 5 GB). It has no `sorry`. `#print axioms` gives only
  `propext`, `Classical.choice`, `Quot.sound`, and each new theorem is added to
  `FlashVerify/Axioms/<Lane>.lean` (S6). The spec is upstream's named executable, never a
  restatement: "circuit ⇒ upstream returns this state", plus completeness where the row says so.
- **D-C (chunk kind; needs G1–G3 and the blob interface `Ledger.BlobFor`):** cuts placed as contract 16.2 says (block boundaries, the four-chunk link split, blobs, recipes); **the hash for cut digests and blobs is the swappable interface, never a direct BLAKE2b call**; plus all of `lane-template.md`'s done steps: ensemble soundness to
  `Compose.ChunkSpecR`, export (`exported_soundness` in its own namespace), a Plonky3 run on values
  from the stored proof (accepted), produced-then-rejected negatives at every seam the kind has, and
  measurements in the size tracker.
- Every row records actual hours in the "h act." column.
- **Codex prep inputs (imported `fa89636`), implied in every row of kind K<n>:**
  - the pack `docs/lane-packs/K<n>.md`, with its "Lane risks" section, plus
    `COMMON.md`, `frames.md`, and `key-file.md` / `link-file.md` for key and link instances;
  - the instance list `evidence/lane-packs/K<n>-instances.json`, with `round-parameters.json` and
    `entry-catalogues.json`;
  - kernel ties in `FlashVerify/Lane/Prep/`: per-kind counts `KindCounts` (`proof_K1` …), round
    shapes `KindShapes` (`k1_rounds`, `k2_rounds`, `k10_rounds`, `k11_rounds`,
    `k12_round_formula`, `k13_rounds`, …), entry catalogues `KindEntries`, `KindTrees`,
    `LinkEntries`, carried-state encodings `CarriedEncoding`/`CarriedCounts`, and `MaskRows`;
  - **D-C stored values:** `fixtures/k<n>/payload.json` (the first proof-arm instance: rounds,
    draws, opening positions, columns, salts, given siblings, root), `fixtures/key/<instance>/`,
    `fixtures/link/<instance>/`, `fixtures/public-claim.json` (24 / 1001 tokens), index
    `fixtures/lanes-index.json`, schema `fixtures/LANES.md`. These are decoded inputs, not cell
    layouts: no state or cut digest is supplied.
  - Serializers: use `FlashVerify/Serial`.

**Columns:**
- **W** = wave (section 5). ⚑ = risk check-in: reviewed before the dependent rows start.

### 1.1 Encoding (K1, K2): ≈ 150 h; lane folder `FlashVerify/Lane/Enc/`

**Two sub-groups** (they are on the critical path): the SW-* rows (`Lane/Enc/Switch*.lean`, `Positions.lean`, `Loc.lean`, `ReadOld.lean`, `Target.lean`, `Rows.lean`) and K1/K2 (`Send.lean`, `K1*.lean`, `Slots.lean`, `K2*.lean`). The critical chain is SW-0 → SW-1 → SW-2..5 → K2-2..6 → K2-C, and it also gates K12-6 → K12-9/10 → K12-C and K14-7.

K1: 54 steps / 108 rounds (key 5/10, link 1/2), upstream `Johnson/Desc/K1/**`. K2: 25 steps / 50
rounds, two rounds per step `[rS, rL]`, `Johnson/Top/H0/Tw/K2/*`, `Tw/K2C/Kind.lean:169
codeSwitchKind`, three variants by `p.stands`.

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| K1-0 | 4 | 0.1 | 1 | — | `Desc/K1/**`, census (`FlashVerify/Census/*`, `evidence/census/`), send sites `sendAt` (`Desc/K14/Blocks.lean`), `sendByL8` (`Tw/K2/SendL8.lean:25`), `sendP` (`Desc/K12/Parts.lean`), K15's → list K1's variants with instance counts; say whether the send routines are one function; give the send gadget's spec signature and its link to `forestChannel` (`Contract/Channels.lean:144`) → D-N |
| K1-1 | 14 | | 2 | K1-0 | `Ground/Calls.lean:104 sendP G gp own d sent r1 r2`, `K1/Law/SendP3.lean:73 sendP_of_decide` → **K1 send gadget** `Lane/Enc/Send.lean`: one sending as rows, spec = `sendP` (both `own` values); sound + complete; shared, exported to K2/K12/K14/K15 → D-L |
| K1-2 | 5 | | 3 | K1-1 | variant A, plain send (`K1.sendOwn` + state adapter; 3 proof, 5 key, 1 link) → `Lane/Enc/K1Plain.lean`: rows ⇒ its `decide` → D-L |
| K1-3 | 9 | | 3 | K1-1 | variant B, later moment (`commitOwn`/`laterOwn`: frame test, `joinOwnP`, `commitStep`; 50 proof) → `Lane/Enc/K1Later.lean` → D-L |
| K1-4 | 7 | | 3 | K1-1 | variant C, first segment (`firstOwn`; 1 proof) → `Lane/Enc/K1First.lean` → D-L |
| K1-6 | 5 | | 3 | K1-1 | K1 reads no openings (`stateOf` sets `opened := []`); it lays tree and root slots → `Lane/Enc/Slots.lean`: the slots K1 writes are those `forestChannel`'s root carry reads (`Merkle/ForestMatch.lean`) → D-L |
| K1-C | 8 | | C | K1-2..4, K1-6, G1–G3 | K1 chunk kind per lane-template, stored values from one K1 send of the proof file → D-C |
| SW-0 ⚑ | 4 | 0.1 | 1 | — | `Desc/First/Borders.lean` `backRow` (~:424–510), `Serial/First*.lean` → `Lane/Enc/SwitchState.lean`: cell layout and abstraction of group n's rows (carried, sample-0, position) and pin n 0 — the last K2's outs = the last K12's ins; carried, not logged; cell count → D-L + D-N |
| SW-0b | 3 | 0.8 | 1 | SW-0 | `Lane/Enc/SwitchState.lean`, PLAN decision 2 (fixed layout for the pinned files) → fixed widths: each row's term count and the number of positions taken from the pinned stored plan, as constants tied to upstream definitions by `rfl`/`decide` where cheap (never Python numbers); `Frag` becomes a fixed-width `ProvableType` → D-L |
| SW-1 | 6 | 0.1 | 1 | SW-0 | `Transcript/Positions.lean`, `Tw/K2C/Kind.lean:139` (G34) → `Lane/Enc/Positions.lean`: gadget for `Positions.ofDraws logN drawn.poss` and every position `< 2^logN`, sound against upstream → D-L |
| SW-2 | 8 | | 2 | SW-1 | `K2C/Closed.lean:51 locOk` → `Lane/Enc/Loc.lean`: `locPositions` with LOC checks G1–G7 → D-L |
| SW-3 | 12 | | 3 | SW-1, K1-1 | `Tw/K2/Switch.lean readOld`, `Lane/Enc/Positions.lean` (draws as cells; the sorted, each-once `all` is computed outside today) → `Lane/Enc/ReadOld.lean`: open the old copies at the positions, book update; add a sort/dedup gadget if `all`/`indexOf` are used inside → D-L |
| SW-4 | 4 | | 2 | SW-0 | `Tw/K2/Target.lean targetOk` [G0] → `Lane/Enc/Target.lean` → D-L |
| SW-5 | 10 | | 2 | SW-0 | `Tw/K2/RowsMade.lean` `rowsL`/`rowsCan`/`rowsMade` [G32/G33] → `Lane/Enc/Rows.lean` → D-L |
| K2-1 | 8 | | 3 | K1-1, SW-4 | `Tw/K2/Step.lean:99 switchE` → `Lane/Enc/K2Step.lean`: guards S3–S6, `switchGuard`, sending through K1-1, `roots' = roots + eSeed.roots` → D-L |
| K2-2 | 16 | | 4 | SW-2..5 | `Tw/K2/Switch.lean:234 switchBehind` → `Lane/Enc/K2Behind.lean`: the rest (`closeLedgerG`, `joinG`, `addRowsG`, `Own.swRows`, G30) on the SW gadgets → D-L |
| K2-3..5 | 3×8 | | 5 | K2-1, K2-2 | `K2C/Kind.lean:139 decideWith`, one row each for `chainFirstEW`, `headSwitchEW`, `finishSwitchEW`, plus `allTaken`, G35 `rightGroup` → `Lane/Enc/K2<Variant>.lean`: rows ⇒ `decide` → D-L |
| K2-6 | 3 | | 5 | K2-3..5 | `Lane/Prep/KindCounts.proof_K2`, `KindShapes.k2_rounds`/`k2_bare`, `evidence/lane-packs/K2-instances.json` → `planOk` and the 25 instances by `rfl`/`decide` → D-L |
| K2-C | 10 | | C | K2-6, G1–G3 | chunk **A**: K2 (SEND seed, LOC), split by positions above the cap (cursor and partial sample rows in the core); stored values `fixtures/k2/payload.json` → D-C |

### 1.2 Lookup and range (K3, K8): ≈ 154 h; lane folder `FlashVerify/Lane/Lookup/`

K3: 50 places + 2 key places; rounds generic (`Pilot/K3Rounds`, `K3Tie.whole_eq`), first tie end to
end (`Pilot/K3Chunk*`, `K3Ensemble`). K8: 25 blocks, one RNG round each (`Desc/First/K8/Hear.lean:138`,
`Whole.lean:48`, `First/TailClaims/K8Claims.lean`); 1,730,844 words, 32 trits per word
(`Fmt/Rules6.lean:129`), tau = 128. Layout: section 3 (lazy draws).

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| K3-1 | 4 | 0.1 | 1 | — | step4-plan.md 4.5 "Not done", `Pilot/K3*.lean`, upstream K3 hearing → for each remaining part (`partsV`, `keysV`, `openV`, `ProdV` levels, table and leaves, bits, `quietLook`, others found): upstream def, state read/write, draws, the spec to prove, gadgets to reuse, proof vs key place difference → D-N |
| K3-2 | 6 | | 2 | K3-1 | the K3-1 note (spec target `messagesV`, `Via/Rounds.lean:230`) `partsV` + the tie's other w−2 sumchecks, draws, `owe`, counts → `Lane/Lookup/K3Parts.lean`, each `sumV` by `K3Tie.whole_eq` → D-L |
| K3-3 | 3 | | 3 | K3-5 | `keysV` entry → `Lane/Lookup/K3Keys.lean` → D-L |
| K3-4 | 6 | | 2 | K3-1 | `openV` = `MaskedSum.hear` with no ends (a masked sumcheck left open, closed later by `row` in `planesV` (key) / in the tail claims (proof, K3-4b)) → `Lane/Lookup/K3Open.lean` → D-L |
| K3-4b | 4 | | 3 | K3-4, CL-1, CL-1b | **Decision (8 Nov, e28a530):** the proof file's K3 leaves close in the **tail claims**, not in `toHeard`: `eqPscRow g.leaves oneE` (`Johnson/Desc/First/TailClaims/Equations.lean:170`, factor eps·leavesA). Lookup owns it (it has the K3 leaves context) → `Lane/Lookup/K3Leaves.lean`: the close stated as a claim through CL-1's `ClaimAppend.Fact`; Batch's tail-claims rows (K9-2) cite it and don't re-prove it; the key file still closes in `planesV` (K3-4) → D-L |
| K3-5 | 12 | | 2 | K3-1 | `ProdV` entry, `Round/Psc.lean` → `Lane/Lookup/K3Prod.lean`: product-tree levels, generic in the level count → D-L |
| K3-6 | 8 | | 3 | K3-5 | table/leaves entry, `Tables.Join.PlaceAt`, `placeChannel` → `Lane/Lookup/K3Table.lean` → D-L |
| K3-7 | 5 | | 2 | K3-1 | bits, `quietLook` (proof only, no cells), `quietDigits`, `quietHead` → `Lane/Lookup/K3Bits.lean` → D-L |
| K3-7b | 4 | | 3 | K3-2..7 | the key-file bridge (`Top/H/K3Via/BridgeEntries.lean:194 hearV_hearG`, premises `entriesFit`, `staticT`) and the `toHeard` record → `Lane/Lookup/K3Bridge.lean` → D-L |
| K3-8 | 8 | | 3 | CL-1 | K3's 113 claim-list sites (census) through CL-1's channel → `Lane/Lookup/K3Claims.lean` → D-L |
| K3-9 | 10 | | 4 | K3-2..7b, K3-4b | census → `Lane/Lookup/K3Place.lean`: one generic place lemma; 52 instances from the census by `rfl`/`decide`, never unrolled → D-L |
| K3-10 | 10 | | C | G1–G3 | `Pilot/K3Log.lean`, contract 16.2 "Other arms" → key-K3 lookup chunks cut inside the place: `vp` (15.9k cells) and `Psc.r` (28.7k) prefixes as **blobs** at each cut (or the streaming log); `fixtures/key/` → D-C |
| K3-C | 6 | | C | K3-9, G1–G3 | whole-place chunk kind; stored run on `proof:c1:l0:p2` whole and one key place → D-C |
| K8-0 ⚑ | 4 | 0.2 | 1 | — | the K8 files above, `OnBytes/Model/Tail.lean:738-795`, `FormF.lean:211,:958`, `Fmt/Rules5.lean:172`, our harness crates and CLean exporter → every consumer of `gam` (`foldSums`, `Run2.w`, `Ent.coef`, `noneIsZero`, `tieRight`) and its transcript time; one time or two? if two, both fallback costs; check that draw calls ≠ 0 do not feed the chain; degree 3 at `log_blowup = 1` in our Plonky3 config → D-N; a "two times" or "no degree 3" finding is a design-level result |
| K8-1 | 4 | | 2 | K8-0 | `Rules5.lean:172 queryW` → `Lane/Lookup/K8Rng.lean`: RNG-round row hashing call 0 only, carrying `rho` → D-L |
| K8-2 | 8 | | 2 | K8-0 | test data `fixtures/k8/draw-words.json` (packed words from `queryW`, decoding checked upstream) and `fixtures/k8/payload.json` (signed trits); `Rules6.lean:129 tritAt`, `Transcript/DrawKinds.lean:293 tritsMain` → `Lane/Lookup/K8Word.lean`: 64 bits → four `I_q = Σ t·θ^i` → Horner `S` → accumulator `acc·θ^32 + S`; lemma against `foldSums` on 32 trits; degree ≤ 3 → D-L |
| K8-3 | 6 | | 3 | K8-2 | `readEnts` `noneIsZero` → `Lane/Lookup/K8Col.lean`: column finish, inverse witness, `gam ≠ 0` → D-L |
| K8-4 | 8 | | 3 | K8-2 | `Rules5.lean` `block`/`wordAt` → `Lane/Lookup/K8Call.lean`: hash pull → 8 words → 2 columns; lemma against `tritsOf ∘ wordAt ∘ block` → D-L |
| K8-5 | 10 | | 4 | K8-3, K8-4 | `Log/Split.lean`, contract 16.2 rule 1 → `Lane/Lookup/K8Consumer.lean`: the recompute-and-sum part of the **door chunk C**, `cfF` represented by ρ at K8 (8 cells; recipe `cfF = trits ρ_K8` via `Fmt.drawTrits`/`queryW`); no matrix data crosses a cut → D-L |
| K8-6 | 8 | | 2 | K8-0 | `K8/Hear.lean:138` `decide` → `Lane/Lookup/K8Decide.lean`: parts closed, nothing owed, not drawn, records equal the place's, `tabs`, `seat.lay`, with `cfF` abstract → D-L |
| K8-7 | 12 | | 4 | CL-1, CL-1b, K8-5 | the K8-0 note, `K8Claims.lean` (`k8Claims`, `k8LsTail`, `k8Tests`), `Batch/Kind.lean:159-180 addList` → `Lane/Lookup/K8Claims.lean`: 25 claim + 50 after sites; **decided 8 Nov**: K8's claims bypass the claim log: the consumer chunk does `addList` for them into the `L` rows and runs `K8.tests` (`tieWeightsHeld`) in the same pass; if adds-through-tests does not fit one chunk, its size is reported → D-L |
| K8-C | 10 | | C | K8-5..7, K9-2, G1–G3 | **door chunk C** (K1, K3b, K9's θ and claims with the K8 matrix recomputed, `settle`): owned by Lookup, with K9-2/K9-3 from Batch; ≥ 12.0k + 2.3k compressions on even links; the K8 RNG step is a segment any chunk can prove (`cfF := trits ρ`); stored run on `proof:c1:l0` → D-C |

### 1.3 Layers (K4, K5): ≈ 96 h; lane folder `FlashVerify/Lane/Layers/`

K4: 12 steps, 2,018 rounds, 24 claim / 12 after sites (`Desc/K4/**`, `Desc/First/K4/**`). K5: 12
steps, 1,944 rounds, 48 claim sites (`Desc/K5/**`).

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| K4-1 | 10 | 0.2 | 1 | — | `Round/Psc.lean`, `Pilot/K3Rounds.lean`, `K3Tie.whole_eq`, upstream K4 driver → `Lane/Layers/K4Rounds.lean`: K4's round loop = a run of `PscRound`s (or `whole_eq`), generic in the count → D-L (or the exact difference and the statements, if it is not a plain sumcheck) |
| K4-2 | 6 | | 2 | K4-1 | K4 `decide` and frame → `Lane/Layers/K4Decide.lean` → D-L |
| K4-3 | 10 | | 3 | CL-1 | K4's 24 claim + 12 after sites through CL-1 → `Lane/Layers/K4Claims.lean` → D-L |
| K4-C | 8 | | C | K4-2, K4-3, G1–G3 | K4 chunk kind, stored run on one layer step → D-C |
| K5-0 | 4 | 0.03 | 1 | — | `Desc/K5/**`, `Tables/TableAtAttention.lean`, `AttAtRef.lean` → K5's parts, which are sumcheck drivers, the attention tables → D-N |
| K5-1 | 12 | | 2 | K5-0 | `Tables/TableAtAttention.lean` → `Lane/Layers/K5Tables.lean`: the attention-table tie at the stored files → D-L |
| K5-2 | 16 | | 2 | K5-0 | `First/Att/K5AttentionKind.lean`, `SeatN.lean:52`, `Part/MaskedSum4.lean` (12 groups × 162 rounds, four stage types; upstream never shows `hear` and `script` agree: prove it here) → `Lane/Layers/K5Rounds.lean` → D-L |
| K5-3 | 2×8 | | 2 | K5-0 | one row per other part K5-0 lists → `Lane/Layers/K5<Part>.lean` → D-L |
| K5-4 | 10 | | 3 | CL-1 | 48 claim sites through CL-1 → `Lane/Layers/K5Claims.lean` → D-L |
| K5-C | 8 | | C | K5-1..4, G1–G3 | K5 chunk kind → D-C |

### 1.4 Head and reply (K6, K7, K11): ≈ 44 h; lane folder `FlashVerify/Lane/Head/`

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| K6-0 | 3 | 0.03 | 1 | — | `Desc/Kinds/Head*.lean`, `Desc/K6/**`, `Tables/HeadDense.lean`, `HeadStored.lean` → K6's parts (1 step, 82 rounds, 4 claims), dense head, token reads → D-N |
| K6-1 | 9 | | 2 | K6-0 | pack K6.md (keep the token path specialised; carry the claim's digest, never the claim cell by cell), `Tables/HeadDense.lean`, `HeadStored.lean` → `Lane/Head/K6Dense.lean`: the dense head against the stored tables → D-L |
| K6-2 | 9 | | 3 | K6-1, CL-1 | `Kinds/HeadKind.lean:25` (rounds 16 + 2·lPd + 4·lt = 82 with the stored shape lt = 10, lPd = 13, `TableAtShape.lean:21`; Head lane fix — lt = 14 would give 98), claims norm/join/policy/logits, `Tables/TokenRead.lean` → `Lane/Head/K6Step.lean` → D-L |
| K6-C | 6 | | C | K6-2, G1–G3 | K6 chunk kind → D-C |
| K7-1 | 4 | | C | G2, CL-1 | `Pilot/K7*.lean`, `slice-k7/`, `fixtures/public-claim.json` → K7's chunk rebuilt on the claim digest; **fix `fixtures/k7` to 1001 output tokens** (the last is `example.y`; the old fixture has 1000); stored run and negatives redone; build time at nP = 24, nO = 1000 measured → D-C |
| K11-0 | 1 | | 2 | — | `Desc/K11/**` → K11's executable kind, its rounds and claim, reusable gadgets → D-N |
| K11-1 | 10 | | 2 | K11-0 | `Desc/K11/**` (1 step, 22 rounds, 1 claim) → `Lane/Head/K11.lean`: driver and `decide` → D-L |
| K11-C | 5 | | C | K11-1, CL-1, G1–G3 | K11 chunk kind → D-C |

### 1.5 Batch and close (K9, K10, K13) and the claim ledger: ≈ 113 h; folder `FlashVerify/Lane/Batch/`

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| CL-0 | 4 | 0.05 | 1 | — | `Desc/Block.lean:97,391-414`, `Compose/Laws.lean` (`claimSeq_runs_iff`, `afterSeq_runs_iff`), contract 14, `Log/Split.lean` → claim cell layout (log or compact core, one log per consumer), cells per claim, per-cut cost, the CL-1 channel message and guarantee → D-N |
| CL-1 ⚑ | 12 | | 2 | CL-0 | the CL-0 note (pending `Desc.Claim`s in a side log, one per link; writers = claim sites, one reader = K9 `addList`; after-checks only an order counter; 45 cells per cut in the claim phase) → `Lane/Batch/Claims.lean`: `ClaimAppend` / `ClaimRead` messages, order = `L.order`; the channel the six claiming kinds pull → D-L; ⚑ its interface is reviewed before K3-8, K4-3, K5-4, K6-2, K8-7, K11-C use it. **Review done (Fable, 4dd9441): OK with changes CL-1a..e below**; claiming lanes may start on the value-level `Fact` now |
| CL-1a | 2 | | 2 | CL-1 | review (a) → `Lane/Batch/Claims.lean`: add `ClaimLog.holds_push` (named in the header, missing in the file) and a one-shot chunk-step glue lemma (`withClaimsState_rel` → `accepts_of_cells` → `append_step` → `holds_inv`) → D-L |
| CL-1b | 4 | | 2 | CL-1 | review (b), **first, before K8-7 and K9-2**: state `Inv` **per run, with a `logged` flag**, `log = encClaims (flatten logged)`. Why: upstream's `orderOf` puts `K8.equations` mid-order, so with the K8-7 bypass later runs' `base` counts K8's claims while the log omits them, and today's `Inv` is false → D-L |
| CL-1c | 3 | | 2 | CL-1 | review (c): `dec_canon` (the decoder's image is canonical) and `Fact.ofDec`, so `canonCls` is proved once, in Batch; shared `canonE` lemmas for `addE`/`mulE`/`powE`. Lanes cite these, never re-prove them → D-L |
| CL-1d | 2 | | 2 | CL-1 | review (d), **decided by fact**: under contract 16.2's schedule, is any claim produced in one chunk and consumed by K9 in another? None → claims use a cheaper in-chunk `(pos, cell)` channel and `ClaimCut` stays unused; some → keep the hash-chain log. Report which, with the reason → D-N |
| CL-1e | 2 | | 2 | CL-1 | review (e): fix the file header; generalize the encoder to `{enc, dec, canon, dec_enc}` so K13's pile (TensorRow, K13-5) reuses it → D-L |
| K9-1 | 6 | | 2 | — | `Desc/First/Batch/Kind.lean` `batch`, `Batch/Text.lean` → `Lane/Batch/K9Batch.lean`: the batching draw → D-L |
| K9-2 | 6 | | 3 | CL-1, CL-1b, K3-4b | `Batch/Kind.lean:159-180` `claimsInBy`/`addList` read through `ClaimRead` (on CL-1b's per-run `Inv`; the K3 leaves claim cites K3-4b), and `oneEquation` (roundless; `total` becomes the equation row) → `Lane/Batch/K9One.lean` → D-L |
| K9-3 | 8 | | 3 | K9-1 | `Batch/Sums.lean`, `Add.lean` → `Lane/Batch/K9Sums.lean` → D-L |
| K9-C | 4 | | C | K9-2, K9-3, G1–G3 | K9's shut/clear and its roundless steps (its θ and door go into the door chunk C, K8-C) → D-C |
| K10-1 | 14 | | 3 | CL-1 | `Desc/First/Close/Kind.lean:66`, `Close/Closing.lean:131-138 bat` (`Ground.beginRunP`, `Own.batch`), `closeFrame` (:196-219); `docs/lane-packs/mask-rows.md` + `Lane/Prep/MaskRows.lean` (`closeFrame_clears`, `batch_shape`): **K10 consumes the dense mask rows** of its link and empties the group → `Lane/Batch/K10.lean`: 2+k rounds, including the batching of the group's rows (layout from CS-0) → D-L |
| K10-2 | 3 | | 4 | K10-1 | `Lane/Prep/KindShapes.k10_rounds`/`k10_bare`, `MaskRows.written_k10_count` → K10's kind and its 25 instances by `rfl`/`decide` → D-L |
| FV-1 | 12 | | 3 | K10-1 | contract 16.3 (ii)/(iii), 16.6 item 2; upstream `Form.fixLow`, `switchLift`, `addFormTo`, `insertChoice`, `scale`, `Form.fixLow_val`, `dot_val` (`Tensor.lean:430-450`) → `Lane/Batch/FormRecipe.lean`: **`c` as a recipe**: its product tensors' pairs are public and fixed by position and code, and every scalar is a function of the challenge history (χ, ε, γ per closing, ≤ 45 core cells per link) → D-L |
| FV-2 | 10 | | 4 | FV-1 | contract 16.3 (iii) → `Lane/Batch/FormByValue.lean`: **"Form by value"**: merge same-position tensors after each `fixLow`; merging preserves `writeOut`, and every later use (`fixLow_val`, `dot_val`, `entry`) is on the value. Brings `c` from 3.8–5 % of cells to **0.4 %** (T_i ≤ 5.4k); also shrinks upstream's evaluation of `c` at the last K12 test's BASE positions tenfold. Used by K10-C and K12 → D-L |
| K10-C | 8 | | C | K10-2, FV-1, G1–G3 | **closing chunk D**: blobs in (`d[0]`, the door row), BAT, FOLD, `d[0]` blob out (24.6k cells → 3.07k compressions), shut, clear; `d[1]` by recipe from γ; `c` by FV-1/FV-2; writes its link's pile row to K13's pile log (K13-5); fused with C where the cap allows → D-C |
| K13-0 | 3 | 0.03 | 1 | — | `Desc/K13/Kind.lean:117-149`, `K13/Text.lean`, `Desc/First/Borders.lean` (`pileOne`) → per block: def, rounds, state, link to the claim ledger → D-N |
| K13-1..4 | 27 | | 3 | K13-0, CL-1 | K13-0 note; no block has claims; `batt` folds the `pile` into one row (needs `owed = none`), writes `pileOne` (`First/Borders.lean:510`); one row per block: `frontB` 4, `claimCombinationBlock` (2+kCol rounds) 10, `quietB` 4, `rowsB`/`oneRowB` 8 → `Lane/Batch/K13<Block>.lean` → D-L |
| K13-5 | 8 | | 4 | K13-1..4, CL-1e | **rescoped (8 Nov, option (a)):** the pile (one TensorRow per link closing, read once by K13 at the chain's end) gets **its own side log** on CL-1's log gadget, with CL-1e's generic encoder for TensorRow; writers = the link frames / K10-C, reader = K13 (one log per consumer, contract 14.8). First measure a row's size and price it with INVENTORY's formulas (an earlier measurement counted 24/13 pending rows); if the pile costs more than ~2 % of the run, report it before building → `Lane/Batch/K13Pile.lean` → D-L |
| K13-C | 6 | | C | K13-5, G1–G3 | K13 chunk kind (proof and key file) → D-C |

### 1.6 Proximity and link (K12, K14, K15): ≈ 197 h; lane folder `FlashVerify/Lane/Prox/`

K12: `Desc/K12/Frame.lean:140 proximityTestKind` over a stage list; parts `K12/Parts.lean:222
plainParts`, driven by `csTest` (`Desc/Test/Cs.lean`) — **superseded by K12-0:** every site runs `proximityTestKind guardedProximityTestParts` (`K12/JoinGuarded.lean:225`), parts `frontJ`, `batJ`, `foldJ`, `switchJ`, `behindJ` (`Join.lean:111-168`) and `baseJ5` (`Prox.baseDecide`), each in `ranged`; these are the specs; instances proof 4/122, key 4/112 (Gu, Gω,
own), link 1/36. K14: eight blocks (`Desc/K14/Blocks.lean:167`, `Text.lean`). K15: `Desc/K15/**`,
4 steps / 3 rounds.

| Id | h | h act. | W | Dep | Brief: inputs → goal → done |
|---|---|---|---|---|---|
| K12-0 ⚑ | 3 | 0.1 | 1 | — | the files above, census → all instances one kind with stage lists only? `roundsIn` checked per instance; is `csTest` plain enough as the spec; does `First.Base.baseE` have a circuit; which unfolding lemmas exist (`stagesFrom`, `fitsE`, `roundsIn`, `Block.andThen`) → D-N; ⚑ reviewed before K12-1..9 |
| K12-1 | 6 | 0.22 (reopened) | 2 | K12-0 | K12-0 note; `Join.lean frontJ` (with `askOwedE`, `fitsE`, guards (f), (p) `pubOk`, plan checks) → `Lane/Prox/K12Front.lean` → D-L |
| K12-2 | 9 | 0.2 (cond.) | 2 | K12-0 | `Join.lean batJ` over `batE` (1 round; guards (c) `combineAt`, (k)) → `Lane/Prox/K12Bat.lean` → D-L |
| K12-3 | 8 | 0.15 | 2 | K12-0 | one fold round (prover elements + draw), `Round/Psc.lean` → `Lane/Prox/K12FoldRound.lean` → D-L |
| K12-4 | 10 | 0.2 | 3 | K12-3 | `Join.lean foldJ` over `foldE` → `Lane/Prox/K12Fold.lean`: 1+k rounds, lemma against `foldE` → D-L |
| K12-5 | 12 | 0.25 (cond.) | 2 | K12-0 | `Join.lean behindJ` (`newGroupE`, `beginRunE` = `Ground.beginRunP`; `csTest` with a stub switch inside, `none` → one refusal name), guards (g), (u)–(z) → `Lane/Prox/K12Group.lean` → D-L |
| K12-6 | 10 | | 3 | SW-0b (pack K12.md: **CS is not LOC**: `switchE` needs `withTheta`, saves the CS draw, checks its shape and debt, passes a renamed LOC with `drawE` cleared to `switchBehind`, then batches the new rows; SW-1..5, K1-1 as hypotheses until they land) | `Join.lean switchJ` over `Parts.lean:153 switchE`, `Tw/L9/Switch.lean:239` → `Lane/Prox/K12Switch.lean`: c1–c6, `sendP` via K1-1, `SwIn`, L9's own effects (`oracles.modify`, join/addRow), CS element decode, on the shared SW gadgets; no agreement lemma with K2 → D-L |
| K12-7 | 10 | 0.5 | 2 | K12-0 | `baseJ5` / `Prox.baseDecide` (not circuited anywhere yet) → `Lane/Prox/K12Base.lean` → D-L |
| K12-8 | 10 | | 3 | K12-1..5, 7 | `stagesFrom`, `K12.Parts T12`, `FrameLaws.lean:228,266 stagesFrom_ok/_last`, `StepLaws.lean:287,323 andThen_step*` → `Lane/Prox/K12Stages.lean`: a list of part circuits ⇒ `proximityTestKind guardedProximityTestParts` returns the state, generic in the stage list; K12-6 a stub (hypothesis) until it lands → D-L |
| K12-9 | 6 | | 5 | K12-6, K12-8 | `Frame.lean:140` → `Lane/Prox/K12Kind.lean`: kind glue, `sizesOk`/`roundsIn` → D-L |
| K12-10a..c | 3×2 | | 5 | K12-9 | start from `Lane/Prep/KindShapes.k12_round_formula`, `evidence/lane-packs/K12-instances.json`; one row per instance (proof 4/122, key 4/112, link 1/36), by `rfl`/`decide` (census-style tie); stage lists `OnceDefs.lean:89-91`, `K15/TypedP.lean`; still to find: proof 1/2 (33 rounds) and key 1/5 (23, computed at run time) → D-L |
| K12-11 | 4 | | 5 | K12-6 | contract 16.2: no streaming `Own.batch` is needed; the dense `GroupRow.d` (≤ 196,608 cells) stays inside the chunk → K12 stage-boundary cuts carry the finished `SingleRows` as blobs; `c` by recipe (FV-1) → D-N + the relation component |
| K12-C | 8 | | C | K12-10, K12-11, G1–G3 | K12 stage chunks: one chunk per test at cap 16k, cut only between stages, with `SingleRows` blobs; CS openings split by position; `fixtures/k12/`, key and link instances → D-C |
| K14-0 | 2 | 0.3 | 1 | — | `Desc/K14/Blocks.lean:167,:208`, `Text.lean`, census `Key.lean`/`Proof.lean` → which blocks are kind K14 (7 vs 8), SPLIT's rounds at the stored files, per block rounds/reads/writes/claims, what K15 shares with `loc` → D-N |
| K14-1 | 8 | 0.2 | 2 | K14-0 | `Text.lean linPoint` (1 round) → `Lane/Prox/K14LinPoint.lean` → D-L |
| K14-2 | 8 | 0.25 | 2 | K14-0 | `Text.lean loc` (1 round, stored index read; shared with K15) → `Lane/Prox/K14Loc.lean` → D-L |
| K14-3 | 8 | 0.15 | 2 | K14-0 | `Text.lean linZeta` (1 round) → `Lane/Prox/K14LinZeta.lean` → D-L |
| K14-4..6 | 3×5 | 1.15 | 2 | K14-0 | K14-0 note; roundless K14 blocks, one row each: `laysRec` (rec_gamma), `joins`, and `split` (1 round at the stored files: `sharedSplitNeeded` true, 8 h) → `Lane/Prox/K14<Name>.lean` → D-L |
| K14-9 | 6 | 0.3 (cond.) | 2 | K14-0 | the 7th K14 block, "K14 second part" ⟨3,none,0⟩, 0 rounds: `Desc/Third/K14BatchLinearConstraintsSecondPart.lean:116` (`takeOver`, `linDotRow`) → `Lane/Prox/K14Second.lean` → D-L |
| K14-7 | 4 | | 3 | K1-1 | the two K1 send blocks (o_u, o_ω/o_sp) through K1-1 → `Lane/Prox/K14Sends.lean` → D-L |
| K14-8 | 8 | | 4 | K14-1..7, K14-9 | `Blocks.lean blocks` → `Lane/Prox/K14Blocks.lean`: composition over the block list → D-L |
| K14-C | 6 | | C | K14-8, G1–G3 | K14 chunk kind (proof and key) → D-C |
| K15-1..3 | 16 | | 3 | K14-2, K14-4 | `Desc/K15/**`: reuses K14's `recGamma` and `locX`; `readsAtLink` = `readsAtLoc`'s shape twice (columns 0–61, 62–123); new: `eqPhi`, `point`, `behind` → `Lane/Prox/K15*.lean` → D-L |
| K15-C | 4 | | C | K15-3, G1–G3 | K15 chunk kind (link file) → D-C |

## 2. Ownership: files, channels, Ledger entries

| Lane | Files (exclusive) | Channels it defines | Shared pieces it owns | Ledger |
|---|---|---|---|---|
| Encoding | `FlashVerify/Lane/Enc/**`, `fixtures/k1,k2/`, `slice-k1,k2/`, `tools/k1_*,k2_*` | K1 send facts; switch-row facts | **K1 send gadget** (`Lane/Enc/Send.lean`), **switch gadgets + SW-0 layout** (`Lane/Enc/Switch*.lean`) | removes K1/K2 premises |
| Lookup and range | `Lane/Lookup/**`, `fixtures/k3*,k8/`, `slice-k3*,k8/`, `tools/k3_*,k8_*` (takes over `Pilot/K3*` after G1 lands) | K8 draw-call facts | — | K3/K8 |
| Layers | `Lane/Layers/**`, `fixtures/k4,k5/`, `slice-k4,k5/` | — | — | K4/K5 |
| Head and reply | `Lane/Head/**`, `fixtures/k6,k7,k11/` (takes over `Pilot/K7*`) | — | — | K6/K7/K11 |
| Batch and close | `Lane/Batch/**`, `fixtures/k9,k10,k13/` | claim-ledger channel | **claim ledger** (`Lane/Batch/Claims*.lean`) | K9/K10/K13, claim entries |
| Proximity and link | `Lane/Prox/**`, `fixtures/k12,k14,k15/` | index-read facts (K14 `loc`, K15) | — | K12/K14/K15, mask-row flag |

Rules:
- `Contract/*`, `Compose/*`, `Log/*`, `Round/*`, `Serial/*`, `lakefile.lean`, `Axioms.lean` and
  PLAN.md are shared, not owned by one lane.
- A lane names the Ledger entries its work removes.
- A shared piece is changed only by its owner. Users of a shared piece pin a commit and report
  mismatches; they never patch the piece.
- A new channel that two lanes use is added to `Contract/Channels.lean`.

## 3. Fable's answers, and what they change

One Fable design-review run (8 Nov), given the facts above and upstream file locations it could
read.

**K8 layout.** It found (in `Fmt/Rules5.lean:172`) that the RNG round's ~8.6k draw calls per
block do not feed the chain value. Only call 0 does. So a later chunk that holds `rho` can
recompute any call j, and the record's trit matrix is a Lean function of `rho`, free in the
`StateRel`. The trits are used only through `gam[c] = Σ_u t_{c,u}·θ^u` (θ is drawn after the RNG
round), then `gam[c] ≠ 0` and linear weight vectors (`OnBytes/Model/Tail.lean:738-795`).
Carrying the trits or `gam` through the side log would cost about as much as drawing them (~170k+
compressions). So the draw hashes and their consumer sit together in the consumer's chunks.
Cost: ~120 cells per word with degree-3 constraints (~62 with a byte-lookup chip, not worth a new
table), ≈ 210M cells; the hash rows' 4.3B cells still dominate. **Why:** layout is free and
the theorem is unchanged; this removes the data problem. **Condition:** K8-0 must confirm that all
of `gam`'s uses are known at one transcript time.

**K12/K14 split.** One task per upstream part or block function, specs taken verbatim from
upstream's executables. No re-proving of upstream laws; upstream unfolding lemmas are reused where
they exist (`fitsE`, `roundsIn`, `stagesFrom` cons/nil). **Why:** most of the 92k/94k lines are
upstream's soundness and shape laws, which our theorem uses only through `executableVerifier =
leanVerifier`. The executable core is small: K12 ≈ 2.5k definition lines without theorems; K14 ≈
570 lines (`Blocks.lean` + `Text.lean`). The work is in K12's composition (`stagesFrom` over
`csTest`), not in its size.

**Switch semantics.** Each lane proves its own step against its own upstream text, with no
agreement lemma. **Why:** soundness needs only each step = its upstream `decide`. The two
upstream switch-behinds really differ (`L9/Switch.lean:249` uses `oracles.modify` where K2 uses
`closeLedgerG`), so an equality lemma would be real work for no theorem value. Shared gadgets go
at the sub-function level (`targetOk`, `rowsMade`, `locPositions`, `Positions.ofDraws`, `readOld`),
never at `switchBehind` level, because the call sites' `SwIn` fields differ. What really crosses
the lanes is state: the last K2's outputs (pin n 0, group n's carried / sample-0 / position rows)
are the last K12's inputs, fixed once by SW-0. `possAt` is a plan constant, with no data flowing
at run time.

## 4. Operational notes

(Removed for the public package: operational notes.)

## 5. Waves, risk check-ins, first wave

**Riskiest first:** K8-0, K12-0, SW-0 and CL-1 are the four ⚑ risk check-ins. Each is reviewed
before the rows that depend on it start. Their outcomes (8 Nov) are in section 5a.

**Waves (the dependency graph, each wave as wide as its dependencies allow).** A row may start as
soon as its own Dep column is done; the waves are the earliest start.

| Wave | Starts when | Rows | ≈ h |
|---|---|---|---|
| **1** | now (with groundwork G1–G3 beside it) | K8-0 ⚑, K3-1, K12-0 ⚑, K14-0, SW-0 ⚑, SW-1, K1-0, CL-0, K13-0, K5-0, K4-1, K6-0 | 51 |
| **2** | wave-1 notes | K1-1, SW-2, SW-4, SW-5, CL-1 ⚑, CL-1a..e (b first), K3-2, K3-4, K3-5, K3-7, K8-1, K8-2, K8-6, K4-2, K5-1, K5-2, K5-3, K6-1, K11-1, K9-1, K12-1, K12-2, K12-3, K12-5, K12-7, K14-1..6, K14-9 | ≈ 273 |
| **3** | K1-1, CL-1, K3-5, K8-2, K12-3, K14-2 | K1-2..4, K1-6, SW-3, K2-1, K3-3, K3-4b, K3-6, K3-7b, K3-8, K8-3, K8-4, K4-3, K5-4, K6-2, K9-2, K9-3, K10-1, K13-1..4, K12-4, K12-8 (K12-6 stubbed), K14-7, K15-1..3 | ≈ 234 |
| **4** | SW-2..5, K8-3/4, K3-2..7b, K14-1..9, K13-1..4, K10-1 | K2-2, K3-9, K8-5, K8-7, K12-6, K13-5, K10-2, K14-8 | ≈ 80 |
| **5** | K2-1/2, K12-6/8 | K2-3..5, K2-6, K12-9, K12-10a..c, K12-11 | ≈ 55 |
| **C** | G1–G3 plus that kind's lemma rows | every `-C` row, K3-10, K7-1 (G2 only) | ≈ 120 |

Wave 2 is the widest: about 30 independent rows.

**Check-ins per lane (reviewed, then the lane continues):**
- Encoding: after SW-0 ⚑ and after K1-1 (the gadgets other lanes reuse).
- Lookup: after K8-0 ⚑ and after K3-C.
- Layers: after K4-C.
- Head: after K6-C.
- Batch: after CL-1 ⚑.
- Prox: after K12-0 ⚑ and after K12-8.

Each check-in updates the size tracker and the totals here.

### 5a. Wave-1 results (8 Nov 2026)

Actual hours are in the "h act." column.

- **The research rows ran far under plan:** 0.03–0.3 h each, against 2–4 h planned. They were
  quick reads; their "guess" lines are the next rows' first check. **Calibration:** research and
  map rows are ~10× cheaper than planned; lemma rows are not measured yet.
- **K14-0:** 6 K14 blocks on chain 2 plus a 7th, "K14 second part"
  (`Third/K14BatchLinearConstraintsSecondPart.lean:116`). It was missing from the plan and is now
  K14-9. The two "behind" blocks are K1 sends. SPLIT has 1 round at the stored files. K15 reuses
  K14's `recGamma`/`locX`.
- **K1-0:** 3 variants, not 4 (K1-5 dropped). One send core, `Ground/Calls.lean:104 sendP`. K1-6
  re-scoped: K1 opens nothing, it lays slots.
- **K3-1:** one spec for both files (`messagesV`; the key file via `hearV_hearG`). `openV` is an
  open masked sumcheck, not a forest opening. Gaps added as K3-7b. Order: K3-5 before K3-3 and
  K3-6.
- **CL-0:** pending claims go in a side log, one per link. The single reader is K9's `addList`.
  0 cells per cut outside the claim phase, 45 inside it. The real cost stays in the Fork's dense
  rows.
- **K5-0:** the kind is in `First/Att/K5AttentionKind.lean`. Risk: upstream never shows that
  `hear` and `script` agree, so K5-2 proves it (+4 h).
- **K6-0, K13-0:** small changes (K6 +2 h, K13 +1 h).
- **K12-0 ⚑ (risk check-in, finding):** one kind, yes (`roundsIn` checked for 4 stage lists).
  But the spec is **not** `csTest plainParts`. The kind runs `guardedProximityTestParts`
  (`JoinGuarded.lean:225`; `plainParts` drops refusal names and has the wrong record type). The
  K12 rows are retargeted to the `…J` parts and `baseJ5`, net about +5 h. Nothing is non-computable
  and no state is function-typed. Fable's split stands; only the spec names change.
- **K8-0 ⚑ (risk check-in): Fable's layout holds.** All uses of the trits and of `gam` come
  right after θ with no draw between: K9's `batch`/`adds` (`foldSums`, `tieRight`, `readEnts`,
  `noneIsZero`, `addList` into the Fork rows `L`), then the after-run `K8.tests`
  (`tieWeightsHeld` recomputes `gam`). Nothing later reads them. So one fused pass suffices and
  the +4.3B-cell fallback is not needed. Only call 0 feeds the chain (`Rules5.lean:111,149,156`).
  Degree 3 at `log_blowup = 1` is allowed (Plonky3 `log2_ceil(deg−1) ≤ log_blowup`); lookup
  messages must stay at degree ≤ 2; harnesses use 2 today; CLean enforces no bound, so K8 gadgets
  `#guard` `degreeBound ≤ 3`. **Two layout consequences:** (a) the K8 consumer chunk runs from
  `adds` through `K8.tests` (or carries ~k values across that cut); (b) **to be
  decided:** with CL-0's ledger as is, K8's `gam`-derived claims (`Run2.w`, `Ent`s) would go
  through the claim log, ~180k–600k+ blocks. Proposed: K8's chunk does the `addList` work for
  its own claims and writes the `L` rows directly (K8-7 below).
- **K4-1 (`e206fe3`, first lemma row):** K4's rounds are a plain Psc sumcheck (`Fl.roundIn`
  → `Fl.pscRound`; no masked sum). `FlashVerify/Lane/Layers/K4Rounds.lean` has 10 theorems with
  clean axioms (`roundIn_tie`, `pscSeq_runs`, `tscLoop_runs`, `levelRounds_out`, `foldRounds_out`, …),
  checked as one module, not yet in a full build. Left for K4-2: the `levelRounds` challenge
  vector (permuted positions), `pscBegin`, `pscRow`, and the end-to-end lemma for the other two
  loops. 0.2 h against 10 h planned. **The first lemma-row calibration is far under plan too.**
- **SW-0 ⚑ / SW-1 (`21eb210`):** `Lane/Enc/SwitchState.lean`: `Frag`, abstraction `frag N n s`
  over `st.groups[N.groupAt n].rows`, the tenants' `sampled`/`sampleRows` and `a.sw.positions`;
  `cells_inj`, `frag_of_cells`, `agree_of_frag`; carried, not logged. **Open
  (check-in):** the cell count depends on the data (rows hold arrays); a fixed-width
  `ProvableType` needs the plan's row and position sizes. `Lane/Enc/Positions.lean`: the
  `ofDraws` gadget is sound and complete (`ofDraws_eq`), and G34 comes free from the range check
  (`g34`), one round per call.
- **SW-0b (`c0c80a8`, 0.8 h):**
  - `Lane/Enc/SwitchSizes.lean`: the counts are tied to the live plan by `decide +kernel`
    (`stored_numbers`, under upstream `AtWritten`/`LaidAt`; 2.4 GB peak): 25 segments, 219
    positions per switch, 1 carried row, 657 position rows, 1 moment-0 tenant.
  - `SwitchState.lean`: `FragW` is the fixed-width form, `width = 658·row + tenant + 884`, with
    `toFrag_fragW` and `frag_of_cellsW_stored`.
  - **Still a hypothesis:** the per-row and per-tenant cell widths (`Widths`, `Fits`). A row is a
    tree of arrays, so the plan fixes item counts, not cells. A per-row shape table goes to SW-5
    (or K12-6).
  - `SwitchState.lean` was checked only as a scratch copy, so its one-module check is still owed.
- **Wave 1 done (8 Nov, 15:02–15:14, in parallel):** 12 tasks, about 1.4 agent-hours against
  ~51 h planned. Three Lean modules (`K4Rounds`, `SwitchState`, `Positions`) are checked one module
  at a time, with clean axioms. They are not in the default build yet: they are added to
  `FlashVerify/Axioms/<Lane>.lean` (S6), which also brings them into `lake build`. **Calibration
  warning:** wave 1 was the easiest work (maps, and lemmas whose specs fit existing gadgets). Use
  ~0.1–0.3× for research rows. Keep the plan's hours for lemma rows until wave 2 measures them;
  the chunk rows' measured cost (≈ 1 agent-day each, pilot) stands.

## 6. Totals against the re-estimate (revised 8 Nov, after wave 1 and the Fable review)

| Lane | Bottom-up h | Days (8 h) |
|---|---|---|
| Encoding | 146 | 18 |
| Lookup and range | 152 | 19 |
| Layers | 100 | 12.5 |
| Head and reply | 47 | 6 |
| Batch and close | 114 | 14 |
| Proximity and link | 190 | 24 |
| CS-0 (done by 4.1; not lane hours) | — | — |
| FV-1, FV-2 (form `c` recipe, by value) | 22 | 3 |
| **4.6 total** | **≈ 772** | **≈ 96** |

What moved since the first draft:
- K1: 3 variants, and K1-6 is smaller;
- K3: a sharper split, plus K3-7b;
- K5-2: +4 h (it must show that `hear` and `script` agree);
- K11-0 added;
- K12: retargeted to the guarded parts, +5 h;
- K14: 6+1 blocks, with the 7th now K14-9;
- K15: −8 h by reusing K14's gadgets;
- 8 Nov decisions: K3-4b (+4 h), the CL-1 review changes CL-1a..e (+13 h), K13-5 rescoped to a pile log (hours kept);
- CS-0 done (contract 16); FV-1/FV-2 added for the form `c`; K8-C became the door chunk C; K9-C shrank; K10-C is the closing chunk D; K12-11 needs no streaming batch.

Wave 1 ran at ~0.03× its planned hours, but it was maps and easy lemmas. Lemma and chunk rows keep
their hours until wave 2 measures them.

**Agent-days:** 4.6 is **≈ 62–96** (the pilot's 0.65× at the low end), and step 4 is **≈ 76–132**.

**Calendar (adopting Fable's review):** **step 4 takes 3–4.5 months; 4.6 alone takes 7–10
weeks.** The wide parallelism is only in the lemma waves. The length is set by the serial chain:
- G1;
- the Encoding chain SW-0 → SW-1 → SW-2..5 → K2-2..6 → K2-C, which also gates K12-6/9/10/C and
  K14-7;
- the blob interface, then each chunk kind's build-and-measure loop;
- then 4.7 and 4.8, in order.

We report against 3–4.5 months.

## 7. Open questions

**Answers so far (8 Nov 2026):**
- (2) **Degree-3 constraints are allowed** if the current Plonky3 config admits them with no extra
  blowup (`log_blowup = 1` gives max degree 3). K8-0 checks this against our prover config. If more
  blowup would be needed, stop and report the cost.
- (1) **K8 fallback:** decided only if K8-0 finds two consumption times. Then both costs are
  reported; it matters if it is ~15 % of cells.
- (3) **Mask-row owner:** decided after K12-6.

The original questions:

1. **K8 fallback** if K8-0 finds two consumption times: a second draw pass (+≈ 4.3B cells, ~+15 %)
   or `gam` through the side log (similar). Fable's layout assumes neither is needed.
2. **Degree-3 constraints** in the CLean/Plonky3 configuration (else ≈ +55M cells in K8), and
   whether a byte-lookup chip is wanted (it saves ~100M K8 cells, only worth it if BLAKE2b would
   use it too).
3. **Mask-row stream owner** (K12-11 touches both switch-behinds): decided after K12-6.
