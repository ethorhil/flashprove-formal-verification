# Step 4.7: whole-run composition — design (Fable design pass, 9 Nov 2026)

This is the record of a Fable design pass. Statements are design shapes, not yet built.

## 1. The global `SeqSpec Q`
- **Positions** are the concatenation of the lanes' local sequences. Each lane kind is a segment of
  its own `Q_loc`, lifted through a lens on the arm state (`lift_segment`, about 40 generic lines).
- **The position type:** `Pos = front | T ch blk sub | tl | L blk sub | lb | B ch blk sub | c12 | c23 | fin`.
- **The state:** `RunSt := FrontRec × (ArmT ⊕ ArmL ⊕ ArmB)` in ride order.
  - `ArmB` holds a phase, `e₁ : Option First.S`, `e₂ : Option K14.St`, the current chain (S₁ ⊕ K14.St ⊕ S₃) and the carry.
- **Two corrections to `RunState.lean`:**
  - `σB` holds all three chains plus `e₁` and `e₂`.
  - `FrontRec` carries the leaf pair `(e.cm, e.rcd)` beside the key's pair.
- **Boundary positions are refusing steps:**
  - `tl` checks the key's `ArmEnds`;
  - `lb` checks `okStart`/`reqOk` and lays the B start (`start_exact_req`);
  - `c12` keeps `e₁`;
  - `c23` runs `start₃ e₁ e₂`;
  - `fin` checks `fin x e₁ e₂ e₃`.
- **The model/request boundary** is the `lb` cut.
- **`ArmLemmaR` plan:**
  1. `Runs` → `runFrom_add` at the boundaries;
  2. each lane's whole-step lemma → `steps_of_runs`/`run_of_steps` → `F.run`;
  3. `pseat_name` + `liveStored` → `runP`;
  4. a new `armB_of_run` (via `armB_chain`/`armB_draws`), with `armT`/`armL` likewise;
  5. `yes_of_sides` → `accept_of_steps_stored'`, with `B := encode d`.

## 2. `Cuts` and `ens`
- `chunks cap : List ChunkDesc` applies contract 16.2's A/B/C/D layout with fusions, K3 splits, K2
  positions, K12 stage cuts, contract 17's settle chunks and six boundary chunks.
- `theChunks cap` is built from it, `CapOk cap` (decidable) checks each chunk against the cap, and
  `mainB cap (h : CapOk cap)` is the final theorem.
- Descriptors are symbolic: never `decide` big plans.

## 3. Relations: per-cut, not one `R`
- Lane cut cells differ in type, so Compose generalizes to `CutRels` / `ChunkSpecRI` /
  `mainB_of_chunksRI` (indices only, ~120 lines).
- Each cut's `R` is `RunParts.rel`: `FirstChainRelV` for chain 1 (`SEquivC`), and `allInLog`-style
  for the other chains, key and K15. `E := RunE …`.
- **Chain-wide facts are `Inv` conjuncts of `FirstChainRelV`:** `StoreOrderAll ∧ ReqFit T V ∧
  WrittenGroups ∧ failed = none`.
- **Position-dependent facts are conjuncts of that cut's `R`,** proved by the producer at exit:
  seat `.lay a`, `Room`, `Gate K`, K10's view.
- This replaces every "4.7 chain induction".

## 4. Ledger
- **Closed:** L0, L1, A, `WrittenGroupsStart`, `Encoder`, `start_exact` (wip), `frS_v`,
  `buildOk_stored`, `idOk_stored`.
- **Open, with owners:**
  - `WitnessWellFormed`, C (`ArmBFold`, `arm_of_runs`, `ModelFromArms`, `RequestFromArm`,
    `ArmLFold`), D (`WholeReplay`, `StartSpells`, …): 4.7;
  - E `ForestMatch`: Head RC-2 + 4.7;
  - F `TailS.FromPieces`: Lookup;
  - I schedule bridges: 4.7;
  - G `EnsembleCompletenessOpen`: 4.8.
- **No owner yet:**
  - `laidT/L/B` (needs `LaidOfWF`);
  - `seed0/seedJ` (a small chunk);
  - `encOk` shape;
  - `tokensFit`'s `T` location;
  - the `fin` chunk;
  - `FormOK` ×35.

## 5. Premise-flow mismatches (the join table)
| Consumer's premise | Producer | Gap |
|---|---|---|
| K4's FromK3Look/Merged | Lookup K3-C | K3-C's exit must expose `here = .lay a`, `a.fo`, `lookB/mergedB` |
| `Room` and seat (K4, Head RecOpen6) | none yet | make them K3-C/lay exit conjuncts |
| `tokensFit` | 4.4 | only if `ReqFit` is an `Inv` conjunct and `lb` checks `reqOk` |
| Batch D's `Gate K`/`KOk` | Lookup K8-C `entry_of_rowsV` (uncommitted) | nobody computes `K` for chain 1 |
| `EntryD`/`WrittenGroups` | the start only | make it an `Inv` conjunct |
| CL-1e items 2–3, K4-front `SkelLaw` | Batch/Layers | not built |
| Enc-SW `AtR` | Prox K12-REL | still says `shape = shapeRecipe`; must be `ShapeOk` |
| K13 `PadRep` | Batch | not a circuit, and its view isn't the `SEquiv` view |
| `LeafG`, `VertexCollision→Blake2b` | lanes | not on main |
| `start₃`/`fin` read `s₁` whole | — | must be decidable from `firstCoreV` + rest; Prox checks `B.start` |

## 6. Order of work
1. Build `wip/front`; Compose's `segment_of_chunksR`, `CutRels`, `ChunkSpecRI`, `mainB_of_chunksRI`
   (1 d).
2. `RunState` v2 and `lift_segment` (1–2 d).
3. `sched`/`Q`/`cuts`/`chunks`/`CapOk`/`theChunks` (1 d + 1–2 d).
4. The boundary chunks and the seed chunk (2 d).
5. A dry-run of `mainB` that lists the premises (1 d).
6. The join table goes to the lanes; they prove their exit conjuncts (3–5 d).
7. The arm ties: `armB_of_run` (reader-free `whole_line`, `WholeReplay`), `ForestMatch`, `armT`,
   `armL` (10–20 d, the **critical path**, start now).
8. Ledger cleanup and the final `mainB cap` (1 d).

## 7. Risks
1. **The chain-replay/forest tie** (`armB_of_run`): nothing of the reader-free route is built yet.
2. **Cut relations that don't meet:** the join table is the single interface, and the composition
   checks that each kind's exit `R` is the next kind's entry `R`.
3. **Arm B beyond chain 1:** `e₁` passed through, `start₃`/`fin` reads, and the kernel cost of a
   70–400-chunk schedule.
