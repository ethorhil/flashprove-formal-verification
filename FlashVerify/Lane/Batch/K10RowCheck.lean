import FlashVerify.Lane.Batch.K10RowItems
import Johnson.Desc.K10.Honest.AtPair
import Johnson.Desc.Means.TestsBack
import OnBytes.Iop.FixLaws

/-!
# K10-C: `rowInB` and `closeOrdB` per run row (chunk D)

Upstream's `rowInB S G row` (every summand of the row on a member's table, within it) and
`rowOrderB row` (every tensor among its terms and forms passes `Tensor.ok`; `closeOrdB` asks it of
every run row) read, of a row, only a few numbers per summand. This file:

* **The row's items** (values): `rowV` reads a row as `RowV` (per term: oracle, part, tensor shape
  `TenV`; per single entry: oracle, part, index; per run: oracle, part, first, step, size; per
  form: oracle, its tensors' shapes, its entries' indices). `itemsOf` lists the row's **items**,
  each one fixed-size test: a placement (`PlaceT`: a member is the oracle and has the table, the
  variables are the table's when given, the index is inside), a tensor test (`TenOk`) or a run
  test. **`row_iff`**: `rowInB && rowOrderB` says yes just where every item holds on the shape view
  (both ways, at the frame's group).
* **`rows_sound`** / **`rows_complete`**: over all run rows, the items give
  `∀ r, rowInB … r = true` (the premise of `K10Seq.begin_of_inB`) and `closeOrdB s = true` (the
  `ord` field of K10Chunk's `StepDuty`), and back.
* **The item circuits** (K10RowItems.lean): `placeC m cv` (the wrapper of `K10RowIn.placeMain`),
  `place0C m cv` (index 0, no index test), `tenC0` / `tenCD m`
  (`Tensor.ok` without / with `m + 1` dense variables), `runC m` (a run's three tests and its last
  index). Each is a `GeneralFormalCircuit`, sound for any cells and complete under named bounds,
  and its spec gives the item's value test where the cells read as the shape view (section 5:
  `place_item`, `place0_item`, `ten0_item`, `tenD_item`, `run_item`).

The tensor test reads, per dense variable, the Bool `pairs[d]? == some (1, 1)` (`TenV.pairOk`) from
the item's cells: the pairs are elements of E, not cells; the bit is part of the row's reading
(`tenV`), so the cells that carry it are bound by whatever binds the items to the state (the
run-row blob read, not done here).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowCheck

open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.Ground.Sh
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Lane.Batch.K10RowIn

section Val
open OnBytes

/-! ## 1. Placement with the variables optional -/

/-- A summand on table `t`: part `p` (`0` main, `1` mask) which it has; the variables, when given,
are the table's bits; the index is inside. -/
def PlaceAtT (t : TabV) (p : ℕ) (vars : Option ℕ) (index : ℕ) : Prop :=
  (p = 0 ∧ t.hasMain = 1 ∧ (∀ x ∈ vars, x = t.tbMain) ∧ index < t.pwMain) ∨
    (p = 1 ∧ t.hasMask = 1 ∧ (∀ x ∈ vars, x = t.tbMask) ∧ index < t.pwMask)

/-- **A placement on the view**: some member is the oracle and its table fits. -/
def PlaceT (v : ShapeV) (o p : ℕ) (vars : Option ℕ) (index : ℕ) : Prop :=
  ∃ (i : ℕ) (w : MemV) (t : TabV), v.mems[i]? = some w ∧ v.tabs[i]? = some t ∧ w.id = o ∧
    PlaceAtT t p vars index

theorem placeT_some {v : ShapeV} {o p x index : ℕ} :
    PlaceT v o p (some x) index ↔ PlaceV v o p x index := by
  simp only [PlaceT, PlaceV, PlaceAtT, PlaceAt, Option.mem_def, Option.some.injEq, forall_eq']

/-- The view's member `i` and its tables are the layout's member `i`. -/
theorem get_view {r : Rec} {i : ℕ} {w : MemV} {t : TabV} (hw : (shapeV r).mems[i]? = some w)
    (ht : (shapeV r).tabs[i]? = some t) :
    t = tabV r.st (foldOf r).layout i ∧ w.id = (foldOf r).layout.members.getD i noId := by
  rw [mems_eq, List.getElem?_map] at hw
  rw [tabs_eq, List.getElem?_map] at ht
  have hi : i < (grpOf r).members.toArray.size := by
    by_contra c
    have e0 : (List.range (grpOf r).members.toArray.size)[i]? = none :=
      List.getElem?_eq_none (by simp only [List.length_range]; omega)
    rw [e0] at hw
    cases hw
  rw [List.getElem?_range hi] at hw ht
  simp only [Option.map_some, Option.some.injEq] at hw ht
  subst hw ht
  exact ⟨rfl, rfl⟩

theorem placeOk_some {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G)
    (o : ℕ) (part : Part) (vars index : ℕ) :
    Blk.placeOk r.st G o part vars index = true ↔
      PlaceT (shapeV r) o (partN part) (some vars) index :=
  (placeOk_iff hG o part vars index).trans placeT_some.symm

/-- Any member with the oracle's id has the oracle's table bits. -/
theorem placeT_none_some {r : Rec} {o : ℕ} {part : Part} {index : ℕ} :
    PlaceT (shapeV r) o (partN part) none index ↔
      PlaceT (shapeV r) o (partN part) (some (r.st.tableBits o part)) index := by
  constructor
  · rintro ⟨i, w, t, hw, ht, hid, hp⟩
    obtain ⟨et, ew⟩ := get_view hw ht
    refine ⟨i, w, t, hw, ht, hid, ?_⟩
    subst et
    rw [hid] at ew
    cases part <;> simp only [PlaceAtT, partN, tabV] at hp ⊢ <;> rw [← ew] <;> simp_all
  · rintro ⟨i, w, t, hw, ht, hid, hp⟩
    refine ⟨i, w, t, hw, ht, hid, ?_⟩
    rcases hp with ⟨a, b, -, d⟩ | ⟨a, b, -, d⟩
    · exact Or.inl ⟨a, b, by simp, d⟩
    · exact Or.inr ⟨a, b, by simp, d⟩

theorem placeOk_tb {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G)
    (o : ℕ) (part : Part) (index : ℕ) :
    Blk.placeOk r.st G o part (r.st.tableBits o part) index = true ↔
      PlaceT (shapeV r) o (partN part) none index :=
  (placeOk_some hG o part _ index).trans placeT_none_some.symm

/-! ## 2. A tensor's shape -/

/-- **What `Tensor.ok` reads of a tensor**: its number of variables, the slice's start and the
vector's size, the dense variables, and per dense variable whether its pair is `(1, 1)`. -/
structure TenV where
  vars : ℕ
  first : ℕ
  vsize : ℕ
  dense : List ℕ
  pairOk : List Bool
deriving DecidableEq, Repr

def tenV (v : Tensor) : TenV :=
  ⟨v.vars, v.first, v.values.size, v.denseVars,
    v.denseVars.map fun d => v.pairs[d]? == some (oneE, oneE)⟩

/-- `Tensor.ok` on the shape. -/
def TenOk (t : TenV) : Prop :=
  t.vars ≤ 63 ∧ (t.dense = [] ∨ t.first + 2 ^ t.dense.length ≤ t.vsize) ∧
    (∀ b ∈ t.pairOk, b = true) ∧ t.dense.Nodup

theorem distinct_iff (l : List ℕ) : distinctNats l = true ↔ l.Nodup :=
  ⟨nodup_of_distinctNats l, Means.distinct_of_nodup l⟩

/-- **`Tensor.ok` says yes just where its shape passes.** -/
theorem ok_iff (v : Tensor) : v.ok = true ↔ TenOk (tenV v) := by
  unfold Tensor.ok TenOk tenV
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.isEmpty_iff,
    List.all_eq_true, distinct_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-! ## 3. A row's items -/

structure TermV where
  o : ℕ
  p : ℕ
  t : TenV

structure RunV where
  o : ℕ
  p : ℕ
  first : ℕ
  step : ℕ
  size : ℕ

structure FormV where
  o : ℕ
  tens : List TenV
  ents : List ℕ

/-- **What `rowInB` and `rowOrderB` read of a row.** -/
structure RowV where
  terms : List TermV
  units : List (ℕ × ℕ × ℕ)
  runs : List RunV
  forms : List FormV

def rowV (r : Row) : RowV :=
  ⟨r.terms.toList.map fun t => ⟨t.oracle, partN t.part, tenV t.v⟩,
    r.units.toList.map fun u => (u.oracle, partN u.part, u.index),
    r.runs.toList.map fun w => ⟨w.oracle, partN w.part, w.first, w.step, w.coeffs.size⟩,
    r.forms.toList.map fun f => ⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩⟩

/-- One fixed-size test. -/
inductive ItemV
  | place (o p : ℕ) (vars : Option ℕ) (index : ℕ)
  | ten (t : TenV)
  | run (w : RunV)

/-- **The item's test** on the view. -/
def ItemOk (v : ShapeV) : ItemV → Prop
  | .place o p vars index => PlaceT v o p vars index
  | .ten t => TenOk t
  | .run w => 0 < w.size ∧ 1 ≤ w.step ∧ PlaceT v w.o w.p none (w.first + w.step * (w.size - 1))

/-- A form's items: its placement at index 0; per tensor, its variables against the table and its
test; per entry, its index inside the table. -/
def formItems (f : FormV) : List ItemV :=
  ItemV.place f.o 0 none 0 ::
    ((f.tens.flatMap fun t => [ItemV.place f.o 0 (some t.vars) 0, ItemV.ten t]) ++
      f.ents.map fun e => ItemV.place f.o 0 none e)

/-- **A row's items.** -/
def itemsOf (x : RowV) : List ItemV :=
  (x.terms.flatMap fun t => [ItemV.place t.o t.p (some t.t.vars) 0, ItemV.ten t.t]) ++
    x.units.map (fun u => ItemV.place u.1 u.2.1 none u.2.2) ++ x.runs.map ItemV.run ++
      x.forms.flatMap formItems

theorem placeOk_vars (S : Statement) (G : Group) (o : ℕ) (part : Part) (vars index : ℕ) :
    Blk.placeOk S G o part vars index = true ↔
      Blk.placeOk S G o part (S.tableBits o part) index = true ∧ vars = S.tableBits o part := by
  unfold Blk.placeOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨⟨⟨⟨a, b⟩, trivial⟩, d⟩, c⟩
  · rintro ⟨⟨⟨⟨a, b⟩, -⟩, d⟩, c⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩

theorem placeOk_index (S : Statement) (G : Group) (o : ℕ) (part : Part) (index : ℕ) :
    Blk.placeOk S G o part (S.tableBits o part) index = true ↔
      Blk.placeOk S G o part (S.tableBits o part) 0 = true ∧ index < 2 ^ S.tableBits o part := by
  unfold Blk.placeOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, Nat.two_pow_pos _⟩, d⟩
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, -⟩, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-- A form's two tests (`rowInB`'s and `rowOrderB`'s) at the Bool level. -/
theorem form_bool (S : Statement) (G : Group) (f : MainForm) :
    ((Blk.placeOk S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
        f.c.fits (S.tableBits f.oracle .main)) = true ∧ f.c.tensors.all (·.ok) = true) ↔
      (Blk.placeOk S G f.oracle .main (S.tableBits f.oracle .main) 0 = true ∧
        (∀ v ∈ f.c.tensors, Blk.placeOk S G f.oracle .main v.vars 0 = true ∧ v.ok = true) ∧
        ∀ e ∈ f.c.entries, Blk.placeOk S G f.oracle .main (S.tableBits f.oracle .main) e.1 = true) := by
  unfold Form.fits
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0, h4, h5⟩, h6⟩
    exact ⟨h0, fun v hv => ⟨(placeOk_vars _ _ _ _ _ _).2 ⟨h0, (h4 v hv).1⟩, h6 v hv⟩,
      fun e he => (placeOk_index _ _ _ _ _).2 ⟨h0, h5 e he⟩⟩
  · rintro ⟨h0, h4, h5⟩
    exact ⟨⟨h0, fun v hv => ⟨((placeOk_vars _ _ _ _ _ _).1 (h4 v hv).1).2, (h4 v hv).2⟩,
      fun e he => ((placeOk_index _ _ _ _ _).1 (h5 e he)).2⟩, fun v hv => (h4 v hv).2⟩

/-- **The row's two Bools say yes just where every item holds** (at the frame's group). -/
theorem row_iff {r : Rec} {G : Group} (hG : r.st.groups[r.frame.group]? = some G) (row : Row) :
    (Means.rowInB r.st G row && ProofFile.Honest.K10.YesFree.rowOrderB row) = true ↔
      ∀ it ∈ itemsOf (rowV row), ItemOk (shapeV r) it := by
  unfold Means.rowInB ProofFile.Honest.K10.YesFree.rowOrderB
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, itemsOf, rowV,
    List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_cons,
    ItemOk, List.not_mem_nil, false_implies, implies_true, and_true]
  have hf : ∀ f ∈ row.forms.toList,
      ((Blk.placeOk r.st G f.oracle .main (r.st.tableBits f.oracle .main) 0 &&
        f.c.fits (r.st.tableBits f.oracle .main)) = true ∧ f.c.tensors.all (·.ok) = true) ↔
      ∀ it ∈ formItems ⟨f.oracle, f.c.tensors.map tenV, f.c.entries.map (·.1)⟩,
        ItemOk (shapeV r) it := by
    intro f _
    rw [form_bool]
    simp only [formItems, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap,
      List.forall_mem_map, ItemOk, List.not_mem_nil, false_implies, implies_true, and_true]
    simp only [placeOk_tb hG]
    simp only [placeOk_some hG, ok_iff, partN]
    exact Iff.rfl
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩
    refine ⟨⟨⟨fun t ht => ⟨(placeOk_some hG _ _ _ _).1 (h1 t ht), (ok_iff _).1 (h5 t ht)⟩,
      fun u hu => (placeOk_tb hG _ _ _).1 (h2 u hu)⟩, fun w hw => ?_⟩, fun f hf' => ?_⟩
    · obtain ⟨⟨a, b⟩, c⟩ := h3 w hw
      exact ⟨a, b, (placeOk_tb hG _ _ _).1 c⟩
    · exact (hf f hf').1 ⟨by rw [Bool.and_eq_true]; exact h4 f hf', List.all_eq_true.2 (h6 f hf')⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hf2 := fun f hf' => (hf f hf').2 (h4 f hf')
    refine ⟨⟨⟨⟨fun t ht => (placeOk_some hG _ _ _ _).2 (h1 t ht).1,
      fun u hu => (placeOk_tb hG _ _ _).2 (h2 u hu)⟩, fun w hw => ?_⟩, fun f hf' => by have := (hf2 f hf').1; rwa [Bool.and_eq_true] at this⟩,
      fun t ht => (ok_iff _).2 (h1 t ht).2, fun f hf' => List.all_eq_true.1 (hf2 f hf').2⟩
    obtain ⟨a, b, c⟩ := h3 w hw
    exact ⟨⟨a, b⟩, (placeOk_tb hG _ _ _).2 c⟩

/-! ## 4. Over all run rows: `rowInB` and `closeOrdB` at chunk D's state -/

/-- **Soundness over the run rows**: where every item of every run row holds on the shape view,
every run row is in (`rowInB`, the premise of `K10Seq.begin_of_inB`) and `closeOrdB` says yes. -/
theorem rows_sound {s : First.S} {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G)
    (h : ∀ row ∈ (Slice.runRows s.st G).toList, ∀ it ∈ itemsOf (rowV row),
      ItemOk (shapeV (K9.recOf s)) it) :
    (Slice.runRows s.st G).toList.all (Means.rowInB s.st G) = true ∧
      ProofFile.Honest.K10.YesFree.closeOrdB s = true := by
  have hb := fun row hr => (row_iff (r := K9.recOf s) hG row).2 (h row hr)
  simp only [Bool.and_eq_true] at hb
  refine ⟨List.all_eq_true.2 fun row hr => (hb row hr).1, ?_⟩
  unfold ProofFile.Honest.K10.YesFree.closeOrdB
  rw [hG]
  exact List.all_eq_true.2 fun row hr => (hb row hr).2

/-- **Completeness over the run rows**: where every run row is in and `closeOrdB` says yes, every
item holds. -/
theorem rows_complete {s : First.S} {G : Group}
    (hG : s.st.groups[(K9.recOf s).frame.group]? = some G)
    (hin : (Slice.runRows s.st G).toList.all (Means.rowInB s.st G) = true)
    (hord : ProofFile.Honest.K10.YesFree.closeOrdB s = true) :
    ∀ row ∈ (Slice.runRows s.st G).toList, ∀ it ∈ itemsOf (rowV row),
      ItemOk (shapeV (K9.recOf s)) it := by
  intro row hr
  unfold ProofFile.Honest.K10.YesFree.closeOrdB at hord
  rw [hG] at hord
  refine (row_iff (r := K9.recOf s) hG row).1 ?_
  rw [Bool.and_eq_true]
  exact ⟨List.all_eq_true.1 hin row hr, List.all_eq_true.1 hord row hr⟩

end Val

/-! ## 5. From the item circuits' specs (K10RowItems.lean) to the items on the shape view -/

section Items
open FlashVerify.Draw (P P_eq)
open FlashVerify.Lane.Batch.K10ShapeRow
open FlashVerify.Lane.Batch.K10RowItems
open FlashVerify.Lane.Enc.Rows (LtIn LtSpec)

/-- A summand's cells beside the shape cells' member ids and tables. -/
def placeOf {n : ℕ} (y : ShapeCells n (F P)) (o p vars index : F P) : PlaceIn n (F P) :=
  ⟨o, p, vars, index, y.mems.id, y.tb.hasMain, y.tb.hasMask, y.tb.tbMain, y.tb.tbMask, y.tb.pwMain,
    y.tb.pwMask⟩

/-- A run's cells beside the shape cells' member ids and tables. -/
def runOf {n : ℕ} (y : ShapeCells n (F P)) (o p first step size : F P) : RunIn n (F P) :=
  ⟨o, p, first, step, size, y.mems.id, y.tb.hasMain, y.tb.hasMask, y.tb.tbMain, y.tb.tbMask,
    y.tb.pwMain, y.tb.pwMask⟩

theorem tab_tie {n : ℕ} {x : ShapeCells n (F P)} {v : ShapeV} (h : absShape x = v) (i : Fin n) :
    v.tabs[i.val]? = some (absTab x.tb i) := by
  rw [← h]
  simp [absShape]

/-- **The summand row's spec gives the placement on the view.** -/
theorem place_item {n : ℕ} {y : ShapeCells n (F P)} {v : ShapeV} (hv : absShape y = v) {cv : Bool}
    {o p vars index : F P} (h : PlaceSpec cv (placeOf y o p vars index)) :
    PlaceT v o.val p.val (if cv then some vars.val else none) index.val := by
  obtain ⟨j, hj, hc⟩ := h
  dsimp only [placeOf] at hj hc
  simp only [Fin.getElem_fin] at hj hc
  refine ⟨j.val, absMem y.mems j, absTab y.tb j, mem_tie hv j, tab_tie hv j, ?_, ?_⟩
  · show (y.mems.id[j.val]).val = o.val
    exact congrArg ZMod.val hj
  · rcases hc with ⟨hp, hh, hvr, hl⟩ | ⟨hp, hh, hvr, hl⟩
    · refine Or.inl ⟨by simp [hp], by simp [absTab, hh, val_one'], ?_, hl.2⟩
      cases cv
      · simp
      · simp only [if_true, Option.mem_def, Option.some.injEq, forall_eq']
        exact congrArg ZMod.val (hvr rfl)
    · refine Or.inr ⟨by simp [hp, val_one'], by simp [absTab, hh, val_one'], ?_, hl.2⟩
      cases cv
      · simp
      · simp only [if_true, Option.mem_def, Option.some.injEq, forall_eq']
        exact congrArg ZMod.val (hvr rfl)

/-- The view's tables have at least one row. -/
theorem tabs_pos (r : First.Close.Rec) {i : ℕ} {t : TabV} (ht : (shapeV r).tabs[i]? = some t) :
    0 < t.pwMain ∧ 0 < t.pwMask := by
  rw [tabs_eq, List.getElem?_map] at ht
  cases h : (List.range (grpOf r).members.toArray.size)[i]? with
  | none => rw [h] at ht; cases ht
  | some k =>
    rw [h] at ht
    simp only [Option.map_some, Option.some.injEq] at ht
    subst ht
    exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩

/-- **The summand row at index 0 gives the placement at index 0** (the view of a record). -/
theorem place0_item {n : ℕ} {y : ShapeCells n (F P)} {r : First.Close.Rec}
    (hv : absShape y = shapeV r) {cv : Bool} {o p vars index : F P}
    (h : Place0Spec cv (placeOf y o p vars index)) :
    PlaceT (shapeV r) o.val p.val (if cv then some vars.val else none) 0 := by
  obtain ⟨j, hj, hc⟩ := h
  dsimp only [placeOf] at hj hc
  simp only [Fin.getElem_fin] at hj hc
  have hpos := tabs_pos r (tab_tie hv j)
  refine ⟨j.val, absMem y.mems j, absTab y.tb j, mem_tie hv j, tab_tie hv j, ?_, ?_⟩
  · show (y.mems.id[j.val]).val = o.val
    exact congrArg ZMod.val hj
  · rcases hc with ⟨hp, hh, hvr⟩ | ⟨hp, hh, hvr⟩
    · refine Or.inl ⟨by simp [hp], by simp [absTab, hh, val_one'], ?_, hpos.1⟩
      cases cv
      · simp
      · simp only [if_true, Option.mem_def, Option.some.injEq, forall_eq']
        exact congrArg ZMod.val (hvr rfl)
    · refine Or.inr ⟨by simp [hp, val_one'], by simp [absTab, hh, val_one'], ?_, hpos.2⟩
      cases cv
      · simp
      · simp only [if_true, Option.mem_def, Option.some.injEq, forall_eq']
        exact congrArg ZMod.val (hvr rfl)

/-- **A tensor without dense variables**: `tenC0`'s spec gives `TenOk`. -/
theorem ten0_item {x : Ten0In (F P)} (h : x.vars.val < 2 ^ 6) {t : TenV} (hv : t.vars = x.vars.val)
    (hd : t.dense = []) (hp : t.pairOk = []) : TenOk t := by
  refine ⟨by omega, Or.inl hd, by simp [hp], by simp [hd]⟩

/-- **A tensor with `n` dense variables**: `tenCD`'s spec gives `TenOk`. -/
theorem tenD_item {n : ℕ} {x : TenIn n (F P)} (h : TenDSpec x) {t : TenV}
    (hv : t.vars = x.vars.val) (hf : t.first = x.first.val) (hs : t.vsize = x.vsize.val)
    (hd : t.dense = (List.finRange n).map fun i => x.dense[i].val)
    (hp : t.pairOk = (List.finRange n).map fun i => decide (x.pairOk[i] = 1)) : TenOk t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by omega, Or.inr ?_, ?_, by rw [hd]; exact h5⟩
  · rw [hf, hs, hd, List.length_map, List.length_finRange]; exact h3
  · intro b hb
    rw [hp, List.mem_map] at hb
    obtain ⟨i, -, rfl⟩ := hb
    simp [h4 i]

/-- **A run**: `runC`'s spec gives the run item on the view. -/
theorem run_item {n : ℕ} {y : ShapeCells n (F P)} {v : ShapeV} (hv : absShape y = v)
    {o p first step size : F P} (h : RunSpec (runOf y o p first step size)) :
    ItemOk v (.run ⟨o.val, p.val, first.val, step.val, size.val⟩) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only [runOf] at h1 h2 h3 h4 h5
  have hpl := place_item hv (cv := false) (o := o) (p := p) (vars := 0)
    (index := first + step * (size - 1)) h6
  rw [run_val h1 h2 h3 h4] at hpl
  refine ⟨Nat.pos_of_ne_zero fun e => h4 ((ZMod.val_eq_zero size).1 e),
    Nat.one_le_iff_ne_zero.2 fun e => h5 ((ZMod.val_eq_zero step).1 e), ?_⟩
  simpa using hpl

end Items

end FlashVerify.Lane.Batch.K10RowCheck
