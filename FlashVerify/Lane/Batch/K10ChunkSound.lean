import FlashVerify.Lane.Batch.K10OutCut

/-!
# K10-C: chunk D's step duties, chunk kind and ensemble soundness (enlarged cut)

Chunk D's kind on the cut relation `K10OutCut.relO CC VC absCore rv (m + 1) Q ft K`: at entry
`K10RowVals.relRV … K` over the core `CC × VC`, i.e. K10CoreView's `relD` (the original first-block
core, the carried shape view of `m + 1` members, the 20-cell rest handle, the phase cell) with the
**8-cell run-row handle** in the core (`K10RowCut.RowHandle`), read at phase 0 as
`K10RowVals.rowHandleV K s` (skeleton plus values: the hash of `1 :: pair bits` when the state's
run-row skeleton is the plan constant `K`). At phase 0 the view cells read the state's shape view
(`K10CoreView.shape_tie`), so the shape tie of the old `K10Chunk.StepDuty.shape` is **discharged**
here; the handle cells read `rowHandleV K s` (`K10RowVals.handle_tieV`). **At phase 1** the
cut is the closing's delta (`K10OutCut.Exit`): the entry core and rest copied, the step's round
views carried in the `VC` cells (read by `rv`), read as the state the closing returns from the
entry state at those views. (Statement change, 9 Nov: the exit no longer reads `firstCore s'` by
`absCore`; see K10OutCut for why no gadget of this lane can write an abstract core.)

**Statement change (9 Nov, run-row read):** `K : K10RowVals.RowK` (the plan's run-row skeleton and
fold operands) is a parameter of `relE`, `StepDuty`, `kindD` and `soundnessD`, and `hK : KOk K`
(the skeleton's dense variables distinct; decided on the constant) a hypothesis of `stepS`,
`kindD`, `soundnessD`. Until then the entry cut was `K10RowCut.relR` (full-stream handle,
`K10RowRead`, ~6.5-8k compressions per side per link), now superseded.

What chunk D's step now checks (each from a laid circuit's `Spec`, `StepDuty`):

* `closeShapeB P (recOf s)`: `K10ShapeRow.shapeC` on the view cells (`K10Chunk.shape_of_row`).
* `groupOkB`: `K10RowIn.groupC` on the view cells (used for BX-1's `Fits`).
* `rowInB` on every run row and `closeOrdB s`: the item circuits (`placeC`, `place0C`, `tenC0`,
  `tenCD`, `runC`) on the step's item cells (`K10Wire.ItemSpec`), through `K10RowCheck.rows_sound`
  (`K10Wire.ord_of_items`, `K10Wire.inB_of_items`), given the run-row read `RunRowsRead`.
* `closeValsB (recOf s) rs`: the fold-row check `K10Vals.FoldRow` on the fold cells, plus the
  batching returning a row (proved: `K10Wire.batch_some`, BX-1 `Fits` via `K10Seq.begin_of_inB`
  from the shape check, the group row and `rowInB`), given the fold-row read `FoldReadAt`.
* The round views' shape (`StepDuty.rounds`), the phase cell and the copied rest handle.

`stepS` gives `StepOK` from these; **`kindD`** is the `ChunkVm.Kind` (`ChunkVm.Std.kind`, BLAKE2b
cut digest, `K10CoreView.stateBytes`); **`soundnessD`** gives `ChunkSpecR` for chunk D on any VM
ensemble whose verifier is the kind's.

## Remaining named hypotheses of `soundnessD`, with owners

**Discharged** (this file, from `StepDuty.read` and `hK`, up to `HashCollision`, which is
`StepOK`'s own disjunct): `RunRowsRead` (`runRowsRead`: every item of every run row is read by an
item cell) and `FoldReadAt` (`foldReadAt`: the fold cells read the batched row's operands), by
`K10RowVals.read_at_cut`. **Chunk D's run-row read costs 0 compressions**: the step compares the 8
handle cells with the constant digest `rowConst K` (no hash gadget); the item and fold cells hold
the plan's constants. The producer writes the handle (`K10RowVals.entry_of_rowsV`, owner **Lookup
K8-C**, with `entry_of_view`): the hash of `nb K + 1` cells, or the constant where it knows the run
rows are in order; it needs the plan law `Gate K s` at entry (completeness only; open, see
docs/lane-notes/K10-rowvals.md section 6). `K10RowRead.WF`/`FoldFree` are no longer needed.

1. (removed) 2. (removed)
3. (removed) `OutTransport` is proved (`outTransport`, from `StepDuty.out`: core and view cells
   copied, `K10OutCut.exit_of_step`). The BAT/FOLD/`d[0]` arithmetic and the new statement move to
   **the consumer of the exit cut** (the first chain's next block, K9 `shut`, or a fused D+shut
   row): `K10OutCut.exit_close` hands it K10's `Guards` and `s = putRec s0 ⟨none, closeOut …⟩`, the
   premises of `K10.k10_sound`, `k10_mask`, `K10Step.batch_of_sparse`; it must represent `s` in
   its own cut (owner: K9-C / the chain composition 4.7, with the fixed `CC`).
4. `hD : StepDuty` (the step row lays the named circuits: phase cells, `shapeC`, `groupC`, the item
   circuits, `FoldRow`, the rounds' shape, the copied rest handle, the run-row handle compared with
   the constant `rowConst K` (`read`), the exit copies `out`) and `stepA` (the step's
   assumptions, e.g. `2 (m+1) < 2^32`, `k+1 < 32`), and `hK : KOk K` (decidable on the plan
   constant `K`; computing `K` for chain 1 is open). Owner: **K10-C** (building the concrete step
   row; each field is one circuit's `Spec`, proved sound in its file).
5. Kind plumbing: `NeZero`, `h2`, `hL`, `name`, `hG`, `stepN`, hints and pads. Owner: whoever
   instantiates the kind with the concrete step (K10-C; decidable side conditions).
6. Ensemble: `hv` (the ensemble's verifier is the kind's) and `hA` (components' assumptions).
   Owner: the chunk composition (lead / 4.x).

At the entry, **not** a premise of `soundnessD` but the producer's side of `ChunkSpecR`'s entry
relation: `K10CoreView.entry_of_view` (the previous chunk writes the view cells; owner **Lookup
K8-C**) and `EntryD` (no mark, `WrittenGroups`; owner 4.4 / 4.7). Outside this block-state kind:
the round views' binding to the transcript (RC-1, Head) and the chain carry (4.7).
`K10Vals`' operand 32-bit bounds are a completeness-only premise (`LeRow`), not soundness.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10ChunkSound

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Kind KX StepIn EnIn ExIn Msg StepOK)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Lane.Batch.K10Cells (ShapeCells absShape shapeV)
open FlashVerify.Lane.Batch.K10CoreView (viewCells)
open FlashVerify.Lane.Batch.K10Wire (ItemCell ItemSpec ItemReads Covers)
open ProofFile.Honest.K10.YesFree (closeShapeB closeValsB closeOrdB ShapedAll batDraw baseData
  BaseData)

variable (Q : Par) (ft : ℕ) (CC : TypeMap) [ProvableType CC] (VC : TypeMap) [ProvableType VC]
  (absCore : CC (F P) → Serial.FirstCore)
  (rv : VC (F P) → List Fmt.RoundView × List OpenedColumn) (m : ℕ) (K : K10RowVals.RowK)

/-- The core cells with the exit view cells (`K10OutCut.CO`). -/
abbrev CO : TypeMap := K10OutCut.CO CC VC
/-- Their reading at entry (the view cells ignored). -/
abbrev aO : CO CC VC (F P) → Serial.FirstCore := K10OutCut.absCoreO CC VC absCore
/-- The core cells with the exit view cells and the run-row handle, and their reading. -/
abbrev CH : TypeMap := K10RowCut.CoreH (CO CC VC)
/-- The core reading (the handle ignored; `K10RowVals.relRV` reads it at phase 0). -/
abbrev aH : CH CC VC (F P) → Serial.FirstCore := K10RowCut.absCoreH (CO CC VC) (aO CC VC absCore)

/-- Chunk D's cut relation: K10CoreView's enlarged relation (the view of `m + 1` members) with the
run-row handle (`K10RowVals.relRV … K`, skeleton plus values) at entry, and the closing's exit (`K10OutCut.Exit`: entry core
and rest copied, round views carried) at phase 1. -/
abbrev relE : StateRelR (K10Chunk.seqD Q ft).σ := K10OutCut.relO CC VC absCore rv (m + 1) Q ft K

/-- **Where the step row's hint cells hold what it checks** (readings of the hint cells `a.h`):
the item cells, the fold-row operand cells, and the round views and columns. -/
structure Layout (HS : TypeMap) (e l n : ℕ) where
  items : HS (F P) → List ItemCell
  fold : HS (F P) → K10Vals.FoldCells e l n (F P)
  views : HS (F P) → List Fmt.RoundView × List OpenedColumn

variable {HS : TypeMap} [ProvableType HS] {e l n : ℕ}

/-- **The step row's duties**: each field is one laid circuit's `Spec` (or a cell copy). -/
structure StepDuty (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells) : Prop where
  /-- The row reads phase 0 and writes phase 1. -/
  phase : ∀ a o d, step.Spec a o d → a.x.2 = 0 ∧ o.2 = 1
  /-- `K10ShapeRow.shapeC` and `K10RowIn.groupC` on the carried view cells. -/
  shape : ∀ a o d, step.Spec a o d →
    (K10ShapeRow.shapeC Q m).Spec (viewCells (CH CC VC) (m + 1) a.x) () d ∧
      (K10RowIn.groupC m).Spec (viewCells (CH CC VC) (m + 1) a.x) () d
  /-- The item circuits on every item cell (beside the view cells' member ids and tables). -/
  items : ∀ a o d, step.Spec a o d → ∀ c ∈ L.items a.h, ItemSpec m (viewCells (CH CC VC) (m + 1) a.x) d c
  /-- `K10Vals.FoldRow` on the fold cells. -/
  fold : ∀ a o d, step.Spec a o d → (K10Vals.FoldRow e l n).Spec (L.fold a.h) () d
  /-- The round views' shape: 2 + k rounds, "BAT", "FOLD epsilon", "FOLD round"s (fixed-size
  round cells read by `L.views`). -/
  rounds : ∀ a o d, step.Spec a o d →
    (L.views a.h).1.length = 2 + Q.k ∧ ShapedAll (L.views a.h).1
  /-- The rest handle passes through unopened. -/
  copy : ∀ a o d, step.Spec a o d → o.1.2 = a.x.1.2
  /-- **The run-row read** (skeleton plus values, `K10RowVals`): no hash gadget. The 8 handle cells
  of the entry cut equal the constant digest `rowConst K` (a comparison with circuit constants:
  **0 compressions**), the item cells cover the plan skeleton with every pair bit 1 (`CoversK`; the
  item circuits force each pair-bit cell to 1), and the fold cells read the plan's fold operands
  `K.fold`. -/
  read : ∀ a o d, step.Spec a o d →
    K10RowCut.absHandle (K10RowCut.handleCells (CO CC VC) (m + 1) a.x) = K10RowVals.rowConst K ∧
      K10RowVals.CoversK K (L.items a.h) ∧ K10Vals.readTests (L.fold a.h) = K.fold
  /-- **The exit cells** (`K10OutCut`): the output's original core cells are the input's (a copy),
  and its round-view cells read as the step's round views and columns (a copy of the hint cells
  `L.views` reads). No new cells: wiring only. -/
  out : ∀ a o d, step.Spec a o d →
    K10OutCut.coreOf CC VC (m + 1) o = K10OutCut.coreOf CC VC (m + 1) a.x ∧
      rv (K10OutCut.viewOf CC VC (m + 1) o) = L.views a.h

/-- **Named hypothesis 1: the run-row read** (owner K10-C, next piece). For the state `s` the
input cells represent, at the frame's group `G` (where it exists), every item of every run row,
`it ∈ itemsOf (rowV row)` for `row ∈ Slice.runRows s.st G` (placements, tensor shapes with the
per-dense-variable pair bits `pairs[d]? == some (1, 1)`, runs), is read by some item cell:
`∃ c ∈ L.items a.h, ItemReads c it` (`K10Wire.Covers`). -/
def RunRowsRead (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells) : Prop :=
  ∀ a o d, step.Spec a o d → ∀ s : S, (relE Q ft CC VC absCore rv m K).Rel a.x s → Covers s (L.items a.h)

/-- **Named hypothesis 2: the fold-row read** (owner K10-C). For the represented state `s` (record
`r = recOf s`), its base data `D`, the BAT draw `t` of the round views and every row the batching
returns there, the fold cells read that row's operand stream (`K10Vals.FoldRead`). -/
def FoldReadAt (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells) : Prop :=
  ∀ a o d, step.Spec a o d → ∀ s : S, (relE Q ft CC VC absCore rv m K).Rel a.x s →
    ∀ (D : BaseData) (t : Fmt.Ext) (row : GroupRow), baseData (K9.recOf s) = some D →
      batDraw ((L.views a.h).1.map noDigest) = [t] →
      Own.batch (D.S1 (K9.recOf s)) (K9.recOf s).frame.group (K10Vals.inputOf (K9.recOf s) D)
        (E.ofTriple t) = some row →
      K10Vals.FoldRead (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) row (L.fold a.h)

/-- **The output transport** (formerly named hypothesis 3, now proved: `outTransport`). For the
represented entry state `s` meeting chunk D's checks, where the step returns `s'` on the round views,
the output cells represent `s'` in chunk D's cut relation (at phase 1, `K10OutCut.Exit`). -/
def OutTransport (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells) : Prop :=
  ∀ a o d, step.Spec a o d → ∀ s : S, (relE Q ft CC VC absCore rv m K).Rel a.x s →
    K10Chunk.BeforeD Q s → K10Chunk.ValsAt Q s (L.views a.h).1 →
    ∀ s', K10Chunk.stepD Q ft s (L.views a.h) = some s' → K10Chunk.AfterD s' →
      (relE Q ft CC VC absCore rv m K).Rel o s'

/-- **`OutTransport`, discharged** from the step's phase, rest copy and exit cells
(`K10OutCut.exit_of_step`). -/
theorem outTransport (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) :
    OutTransport Q ft CC VC absCore rv m K L step := by
  intro a o d hs s hr hB hv s' hst hA
  obtain ⟨h0, h1⟩ := hD.phase a o d hs
  obtain ⟨hc, hw⟩ := hD.out a o d hs
  rw [← hw] at hv hst
  exact K10OutCut.exit_of_step CC VC absCore rv (m + 1) Q ft K hr h0 h1 hc (hD.copy a o d hs) hB hv
    hst hA

/-- **`RunRowsRead`, discharged** (no collision): the handle cells equal the reader's constant,
so the state's skeleton is `K` and every pair bit is 1 (`StepDuty.read`,
`K10RowVals.read_at_cut`), given the plan-decidable `KOk K`. -/
theorem runRowsRead (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : K10RowVals.KOk K)
    (hc : ¬ HashCollision) :
    RunRowsRead Q ft CC VC absCore rv m K L step := by
  intro a o d hs s hr
  obtain ⟨hh, hcov, hx⟩ := hD.read a o d hs
  have h0 := (hD.phase a o d hs).1
  exact ((K10RowVals.read_at_cut (CO CC VC) (aO CC VC absCore) (m + 1) Q ft K
    (K10OutCut.toIn CC VC absCore rv (m + 1) Q ft K hr h0) h0 hK hcov hx hh).resolve_right hc).1

/-- **`FoldReadAt`, discharged** (no collision), from the same read. -/
theorem foldReadAt (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : K10RowVals.KOk K)
    (hc : ¬ HashCollision) :
    FoldReadAt Q ft CC VC absCore rv m K L step := by
  intro a o d hs s hr D t row hDs _ hb
  obtain ⟨hh, hcov, hx⟩ := hD.read a o d hs
  have h0 := (hD.phase a o d hs).1
  exact ((K10RowVals.read_at_cut (CO CC VC) (aO CC VC absCore) (m + 1) Q ft K
    (K10OutCut.toIn CC VC absCore rv (m + 1) Q ft K hr h0) h0 hK hcov hx hh).resolve_right hc).2
    D (E.ofTriple t) row hDs hb

/-- **`StepOK` from the duties** and `KOk K` (a collision is `StepOK`'s own disjunct; otherwise the
run-row read gives `RunRowsRead` and `FoldReadAt`, and the exit cells give the output transport). -/
theorem stepS (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (hD : StepDuty Q ft CC VC absCore rv m K L step) (hK : K10RowVals.KOk K) :
    ∀ a o d, step.Spec a o d →
      StepOK (K10Chunk.cutsD Q ft) (1 : Fin 2) (relE Q ft CC VC absCore rv m K).Rel 1 1 a.k.val a.x o := by
  intro a o d hs
  by_cases hc : HashCollision
  · intro _ _ _ _
    exact Or.inr hc
  have hR := runRowsRead Q ft CC VC absCore rv m K L step hD hK hc
  have hF := foldReadAt Q ft CC VC absCore rv m K L step hD hK hc
  have hO := outTransport Q ft CC VC absCore rv m K L step hD
  obtain ⟨h0, -⟩ := hD.phase a o d hs
  obtain ⟨hsc, hgc⟩ := hD.shape a o d hs
  have hin : ∀ s, (relE Q ft CC VC absCore rv m K).Rel a.x s →
      (K10OutCut.relIn CC VC absCore (m + 1) Q ft K).Rel a.x s :=
    fun s hr => K10OutCut.toIn CC VC absCore rv (m + 1) Q ft K hr h0
  have ht : ∀ s, (relE Q ft CC VC absCore rv m K).Rel a.x s →
      absShape (viewCells (CH CC VC) (m + 1) a.x) = shapeV (K9.recOf s) :=
    fun s hr => K10CoreView.shape_tie (CH CC VC) (aH CC VC absCore) (m + 1) Q ft (hin s hr).1 h0
  have hshape : ∀ s, (relE Q ft CC VC absCore rv m K).Rel a.x s → closeShapeB Q (K9.recOf s) = true :=
    fun s hr => K10Chunk.shape_of_row Q m hsc (ht s hr)
  have hB : ∀ s, (relE Q ft CC VC absCore rv m K).Rel a.x s → K10Chunk.BeforeD Q s := by
    intro s hr
    obtain ⟨hu, hw⟩ := (hin s hr).1.2.1 h0
    exact ⟨hshape s hr,
      K10Wire.ord_of_items (ht s hr) (hD.items a o d hs) (hR a o d hs s hr), hu, hw⟩
  refine K10Chunk.stepOK_D (K10Chunk.cutsD Q ft) (1 : Fin 2) rfl
    (relE Q ft CC VC absCore rv m K).Rel a.x o hB ?_ a.k.val
  intro s hr
  obtain ⟨hl, hsa⟩ := hD.rounds a o d hs
  have hgr : K10RowIn.GroupRowOk (shapeV (K9.recOf s)) := by
    have h : K10RowIn.GroupRowOk (absShape (viewCells (CH CC VC) (m + 1) a.x)) := hgc
    rwa [ht s hr] at h
  have hv : closeValsB (K9.recOf s) ((L.views a.h).1.map noDigest) = true :=
    K10Wire.vals_of_checks (hshape s hr) hgr
      (fun G hG => K10Wire.inB_of_items (ht s hr) (hD.items a o d hs) (hR a o d hs s hr) hG)
      hsa (hD.fold a o d hs) (hF a o d hs s hr)
  refine ⟨(L.views a.h).1, (L.views a.h).2, ⟨hl, hsa, hv⟩, fun s' hst hA => ?_⟩
  rw [Prod.mk.eta] at hst
  exact hO a o d hs s hr (hB s hr) ⟨hl, hsa, hv⟩ s' hst hA

/-- **Chunk D's kind** on the enlarged cut. -/
def kindD (nP nO : ℕ) [NeZero (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)]
    (h2 : 2 ≤ ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)
    (hL : 8 * (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells + 2) < 2 ^ 64) (name : String)
    (hG : ∀ ch ∈ (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithGuarantees ++
      (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithRequirements,
      ch.name ≠ name)
    (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (stepA : ∀ a d, step.Assumptions a d) (hD : StepDuty Q ft CC VC absCore rv m K L step)
    (hK : K10RowVals.KOk K)
    (stepN : ∀ ch ∈ step.channelsWithGuarantees ++ step.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) → HS (Cell (F P)))
    (entryHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) →
      (relE Q ft CC VC absCore rv m K).Cells (Cell (F P)))
    (stepPad : StepIn (relE Q ft CC VC absCore rv m K).Cells HS (F P))
    (entryPad : EnIn (relE Q ft CC VC absCore rv m K).Cells (F P))
    (exitPad : ExIn (relE Q ft CC VC absCore rv m K).Cells unit (F P)) :
    Kind nP nO (relE Q ft CC VC absCore rv m K) (K10Chunk.cutsD Q ft)
      (K10CoreView.stateBytes (CH CC VC) (aH CC VC absCore) (m + 1) Q ft) (fun _ _ => True) (fun _ _ => True)
      (1 : Fin 2) (relE Q ft CC VC absCore rv m K).Cells (relE Q ft CC VC absCore rv m K).Rel 1 1 name :=
  ChunkVm.Std.kind (R := relE Q ft CC VC absCore rv m K)
    (G := CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL) (cuts := K10Chunk.cutsD Q ft)
    (sb := K10CoreView.stateBytes (CH CC VC) (aH CC VC absCore) (m + 1) Q ft) (Start := fun _ _ => True)
    (Finish := fun _ _ => True) (i := (1 : Fin 2))
    (K10CoreView.stateBytes_canon (CH CC VC) (aH CC VC absCore) (m + 1) Q ft) rfl (fun h => absurd h (by decide))
    (fun _ _ _ => trivial) 1 1 name K10Chunk.p3 rfl step stepA
    (stepS Q ft CC VC absCore rv m K L step hD hK) stepN hG stepHint entryHint stepPad entryPad
    exitPad

/-- **Chunk D's ensemble soundness** on the enlarged cut: on any VM ensemble whose verifier is
chunk D's kind's (with its components' assumptions), every balance check gives `ChunkSpecR` for
chunk D. Remaining hypotheses and owners: see the file header. -/
theorem soundnessD (nP nO : ℕ) [NeZero (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)]
    (h2 : 2 ≤ ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)
    (hL : 8 * (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells + 2) < 2 ^ 64) (name : String)
    (hG : ∀ ch ∈ (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithGuarantees ++
      (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithRequirements,
      ch.name ≠ name)
    (L : Layout HS e l n)
    (step : GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells HS)
      (relE Q ft CC VC absCore rv m K).Cells)
    (stepA : ∀ a d, step.Assumptions a d) (hD : StepDuty Q ft CC VC absCore rv m K L step)
    (hK : K10RowVals.KOk K)
    (stepN : ∀ ch ∈ step.channelsWithGuarantees ++ step.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) → HS (Cell (F P)))
    (entryHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) →
      (relE Q ft CC VC absCore rv m K).Cells (Cell (F P)))
    (stepPad : StepIn (relE Q ft CC VC absCore rv m K).Cells HS (F P))
    (entryPad : EnIn (relE Q ft CC VC absCore rv m K).Cells (F P))
    (exitPad : ExIn (relE Q ft CC VC absCore rv m K).Cells unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindD Q ft CC VC absCore rv m K nP nO h2 hL name hG L step stepA hD hK
      stepN stepHint entryHint stepPad entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relE Q ft CC VC absCore rv m K) (K10Chunk.cutsD Q ft)
        (K10CoreView.stateBytes (CH CC VC) (aH CC VC absCore) (m + 1) Q ft) (fun _ _ => True) (fun _ _ => True)
        (1 : Fin 2)) :=
  (kindD Q ft CC VC absCore rv m K nP nO h2 hL name hG L step stepA hD hK stepN stepHint entryHint
    stepPad entryPad exitPad).soundness ens hv hA

end FlashVerify.Lane.Batch.K10ChunkSound
