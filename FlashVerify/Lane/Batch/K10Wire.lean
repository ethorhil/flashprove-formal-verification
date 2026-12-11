import FlashVerify.Lane.Batch.K10RowCheck
import FlashVerify.Lane.Batch.K10Vals

/-!
# K10-C: wiring the run-row items and the fold-row check into chunk D's checks

Value-level glue between the item circuits (K10RowItems / K10RowCheck), the fold-row check
(K10Vals) and the Bool tests chunk D's step must pass (`closeOrdB`, `rowInB`, `closeValsB`).
No chunk-kind types here (that is `K10ChunkSound`), so this file is cheap to check.

* `ItemCell`: one item's cells (values), beside the shape cells: a summand (`placeC`), a summand at
  index 0 (`place0C`), a tensor test without / with dense variables (`tenC0` / `tenCD`), a run
  (`runC`).
* `ItemSpec m y d c`: the item circuit's own `Spec` on those cells (literally the circuit's `Spec`).
* `ItemReads c it`: the cells read as the item `it` (K10RowCheck's `ItemV`), including, for a
  tensor with dense variables, the per-dense-variable pair bits.
* **`item_ok`**: spec + reading + the shape-view tie give `ItemOk` on the state's shape view.
* **`ord_of_items`**: if every item of every run row (at the frame's group) is read by some
  checked item cell, then every run row is in (`rowInB`) and `closeOrdB` says yes.
* **`vals_of_checks`**: `closeValsB` from the shape check, the group row, `rowInB` on all run
  rows, the round views' shape, the fold-row check's spec and the fold-row read `FoldRead` (for
  every row the batching returns). `Own.batch` returning a row is *proved* here (BX-1 `Fits` via
  `K10Seq.begin_of_inB`), not assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Wire

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Draw (P P_eq)
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Lane.Batch.K10RowCheck (ItemV ItemOk itemsOf rowV placeOf runOf)
open FlashVerify.Lane.Batch.K10RowItems
open FlashVerify.Lane.Batch.K10RowIn (PlaceSpec GroupRowOk)
open ProofFile.Honest.K10.YesFree (closeShapeB closeValsB closeOrdB ShapedAll batDraw baseData
  BaseData shapeAtB)

/-! ## 1. Item cells, their specs and their reading -/

/-- **One item's cells** (values in the field), laid beside the shape cells (whose member ids and
tables `placeOf`/`runOf` add). -/
inductive ItemCell
  /-- a summand: oracle, part, variables (checked when `cv`), index (`placeC`) -/
  | place (cv : Bool) (o p vars index : F P)
  /-- a summand at index 0 (`place0C`) -/
  | place0 (cv : Bool) (o p vars : F P)
  /-- a tensor without dense variables (`tenC0`) -/
  | ten0 (x : Ten0In (F P))
  /-- a tensor with `k + 1` dense variables and their pair bits (`tenCD k`) -/
  | tenD (k : ℕ) (x : TenIn (k + 1) (F P))
  /-- a run: oracle, part, first, step, size (`runC`) -/
  | run (o p first step size : F P)

/-- **The item circuit's `Spec`** on the cells (each literally the circuit's own `Spec`). -/
def ItemSpec (m : ℕ) (y : ShapeCells (m + 1) (F P)) (d : ProverData (F P)) : ItemCell → Prop
  | .place cv o p vars index => (placeC m cv).Spec (placeOf y o p vars index) () d
  | .place0 cv o p vars => (place0C m cv).Spec (placeOf y o p vars 0) () d
  | .ten0 x => tenC0.Spec x () d
  | .tenD k x => (tenCD k).Spec x () d
  | .run o p first step size => (runC m).Spec (runOf y o p first step size) () d

/-- **The cells read as the item `it`** (for a tensor: its variables, slice start, vector size,
dense variables and the pair bits `pairs[d]? == some (1, 1)`). -/
def ItemReads : ItemCell → ItemV → Prop
  | .place cv o p vars index, it =>
    it = .place o.val p.val (if cv then some vars.val else none) index.val
  | .place0 cv o p vars, it => it = .place o.val p.val (if cv then some vars.val else none) 0
  | .ten0 x, it => ∃ t, it = .ten t ∧ t.vars = x.vars.val ∧ t.dense = [] ∧ t.pairOk = []
  | .tenD k x, it => ∃ t, it = .ten t ∧ t.vars = x.vars.val ∧ t.first = x.first.val ∧
      t.vsize = x.vsize.val ∧ t.dense = (List.finRange (k + 1)).map (fun i => x.dense[i].val) ∧
      t.pairOk = (List.finRange (k + 1)).map fun i => decide (x.pairOk[i] = 1)
  | .run o p first step size, it => it = .run ⟨o.val, p.val, first.val, step.val, size.val⟩

/-- **A checked item cell that reads an item gives the item's test on the view** (the view of a
record, read off the shape cells by the tie). -/
theorem item_ok {m : ℕ} {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} {r : Rec}
    (hv : absShape y = shapeV r) {c : ItemCell} {it : ItemV} (hs : ItemSpec m y d c)
    (hr : ItemReads c it) : ItemOk (shapeV r) it := by
  cases c with
  | place cv o p vars index =>
    rw [show it = _ from hr]
    exact K10RowCheck.place_item hv hs
  | place0 cv o p vars =>
    rw [show it = _ from hr]
    exact K10RowCheck.place0_item hv hs
  | ten0 x =>
    obtain ⟨t, rfl, h1, h2, h3⟩ := hr
    exact K10RowCheck.ten0_item hs h1 h2 h3
  | tenD k x =>
    obtain ⟨t, rfl, h1, h2, h3, h4, h5⟩ := hr
    exact K10RowCheck.tenD_item hs h1 h2 h3 h4 h5
  | run o p first step size =>
    rw [show it = _ from hr]
    exact K10RowCheck.run_item hv hs

/-! ## 2. `rowInB` and `closeOrdB` from the checked item cells -/

/-- Every item of every run row (at the frame's group, where it exists) is read by some cell of
`cs`. This is the shape of the run-row read (K10ChunkSound's `RunRowsRead`). -/
def Covers (s : First.S) (cs : List ItemCell) : Prop :=
  ∀ G, s.st.groups[(K9.recOf s).frame.group]? = some G →
    ∀ row ∈ (Slice.runRows s.st G).toList, ∀ it ∈ itemsOf (rowV row), ∃ c ∈ cs, ItemReads c it

/-- **Run rows in, from the item cells**: at the frame's group, every run row passes `rowInB`. -/
theorem inB_of_items {m : ℕ} {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} {s : First.S}
    (hv : absShape y = shapeV (K9.recOf s)) {cs : List ItemCell}
    (hs : ∀ c ∈ cs, ItemSpec m y d c) (hc : Covers s cs) {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G) :
    (Slice.runRows s.st G).toList.all (Means.rowInB s.st G) = true := by
  refine (K10RowCheck.rows_sound hG fun row hrow it hit => ?_).1
  obtain ⟨c, hcs, hrd⟩ := hc G hG row hrow it hit
  exact item_ok hv (hs c hcs) hrd

/-- **`closeOrdB` from the item cells** (where the group is missing, `closeOrdB` says yes anyway). -/
theorem ord_of_items {m : ℕ} {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} {s : First.S}
    (hv : absShape y = shapeV (K9.recOf s)) {cs : List ItemCell}
    (hs : ∀ c ∈ cs, ItemSpec m y d c) (hc : Covers s cs) : closeOrdB s = true := by
  cases hG : s.st.groups[(K9.recOf s).frame.group]? with
  | none =>
    unfold closeOrdB
    rw [hG]
  | some G =>
    refine (K10RowCheck.rows_sound hG fun row hrow it hit => ?_).2
    obtain ⟨c, hcs, hrd⟩ := hc G hG row hrow it hit
    exact item_ok hv (hs c hcs) hrd

/-! ## 3. `closeValsB` from the checks and the fold-row read -/

/-- The first round's one draw, from the rounds' shape. -/
theorem batDraw_of_shaped {rs : List Fmt.RoundView} (hs : ShapedAll rs) :
    ∃ t, batDraw (rs.map noDigest) = [t] := by
  match rs, hs with
  | rB :: _ :: _, ⟨⟨_, ⟨t, ht⟩, _, _⟩, _, _⟩ => exact ⟨t, ht⟩

/-- **The batching returns a row at every draw** at chunk D's entry: from the shape check, the
group row and `rowInB` on every run row (BX-1's `Fits` through `K10Seq.begin_of_inB`). -/
theorem batch_some {Q : Par} {r : Rec} (hsh : closeShapeB Q r = true)
    (hgr : GroupRowOk (shapeV r)) {D : BaseData} (hD : baseData r = some D)
    (hin : (Slice.runRows r.st D.G).toList.all (Means.rowInB r.st D.G) = true) (y : E) :
    ∃ row, Own.batch (D.S1 r) r.frame.group (K10Vals.inputOf r D) y = some row := by
  have hGD := (ProofFile.Honest.K10.YesFree.baseData_some hD).2.2.2
  have hok : Means.groupOkB r.st D.G = true :=
    Means.groupOkB_iff.2 (K10RowIn.groupOk_of_view hGD ((K10Checks.closeShape_iff Q r).1 hsh) hgr)
  obtain ⟨input, d, hbr, hF, -⟩ := K10Seq.begin_of_inB hsh hD hok hin
  have hsh' : shapeAtB Q r D = true := by
    unfold closeShapeB at hsh
    rw [hD] at hsh
    exact hsh
  have hb : Ground.ok (Ground.beginRunL r.st r.frame.group) = true := by
    unfold shapeAtB at hsh'
    simp only [Bool.and_eq_true] at hsh'
    exact hsh'.1.1.1.1.1.1.1.2
  rw [ProofFile.Honest.K10.YesFree.begin_at hb hGD] at hbr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
  exact hF y

/-- **`closeValsB` from the step's checks**: the shape check and group row (on the view), `rowInB`
on every run row, the rounds' shape, the fold-row check's spec `FoldSpec x`, and the fold-row read
(the cells `x` read every row the batching returns at the draw). -/
theorem vals_of_checks {Q : Par} {r : Rec} {rs : List Fmt.RoundView}
    (hsh : closeShapeB Q r = true) (hgr : GroupRowOk (shapeV r))
    (hin : ∀ G, r.st.groups[r.frame.group]? = some G →
      (Slice.runRows r.st G).toList.all (Means.rowInB r.st G) = true)
    (hs : ShapedAll rs) {e l n : ℕ} {x : K10Vals.FoldCells e l n (F P)} (hx : K10Vals.FoldSpec x)
    (hread : ∀ (D : BaseData) (t : Fmt.Ext) (row : GroupRow), baseData r = some D →
      batDraw (rs.map noDigest) = [t] →
      Own.batch (D.S1 r) r.frame.group (K10Vals.inputOf r D) (E.ofTriple t) = some row →
      K10Vals.FoldRead (spent (D.S1 r) D.m) (D.F r) row x) :
    closeValsB r (rs.map noDigest) = true := by
  cases hD : baseData r with
  | none =>
    unfold closeShapeB at hsh
    rw [hD] at hsh
    cases hsh
  | some D =>
    obtain ⟨t, ht⟩ := batDraw_of_shaped hs
    have hGD := (ProofFile.Honest.K10.YesFree.baseData_some hD).2.2.2
    obtain ⟨row, hb⟩ := batch_some hsh hgr hD (hin D.G hGD) (E.ofTriple t)
    exact K10Vals.vals_sound hD ht ⟨row, hb, hread D t row hD ht hb⟩ hx

end FlashVerify.Lane.Batch.K10Wire
