import FlashVerify.Lane.Batch.K10RowVals
import Johnson.Desc.K10.Honest.AtPair

/-!
# K10-C: the plan law for chunk D's run-row skeleton (`Gate K s` with `K` a plan constant)

`K10RowVals` lays the run rows' item skeleton and the fold operands as constants `K : RowK` and
needs `Gate K s` (the state's skeleton is `K`) at chunk D's entry. Here `K` is computed from
public shape data only, and the gate is proved from it.

**The plan view** (`KView`): the makes of the statement's rows (upstream `FormsSh`, `formsOf`),
the statement's shape (`StSh`, `stSh`), the frame's group number, the frame's code and mask code,
and the link group's `k`, `h`. No field element, by type. `kViewF` reads it off upstream's pair
`ChainF = ChainSh × FormsSh` (`chainF`, Johnson/Desc/First/Shape/ChainF.lean), the pair on which
upstream states the closing's own step (`closeGF`, Johnson/Desc/K10/Honest/AtPair.lean).

* **`planKV v : RowK`**: items `itemsSk (runRowsS fm g members)`, fold `foldTestsA` (the fold
  tests on shapes) of upstream's `batchedS` (the batched row's make off the makes and the shape).
* **`gate_plan`**: `baseData (recOf s) = some D → Gate (planKV (kView s D)) s`. Its only premise
  is the record naming its four (link shape, link group, mask, statement group), a public record
  fact implied by `closeShapeB` (`gate_of_shape`), which chunk D's shape row proves
  (`K10ShapeRow.shape_row_sound`).
* **`gate_of_view`**, **`gate_at_entry`**: the same for a stored constant `v`, from
  `kViewF (chainF s) = some v` (**`PlanAt`**: the plan's pair at chunk D's entry in link i).
* **`KOk`**: `kOkB` (a Bool on the constant) with `kOk_iff`, so `KOk (planKV v)` is `decide` on a
  concrete `v`; `kOk_planKV` (structural: every dense-variable list of the run-row makes is
  `Nodup`); `kOk_of_order` (at an honest stand whose run rows are in order the constant passes).
* **Chunk D's entry premise** (Lookup K8-C's exit conjunct): `EntryGate K s := Gate K s ∧ KOk K`,
  `EntryD … x s := relRV.Rel x s ∧ EntryGate K s`; discharged by `entryGate_plan`,
  `entryGate_at_entry`, `entryD_of_rowsV`.
* **Cost**: `nb_planKV`: `nb (planKV v)` = Σ over the run-row makes of their dense variables
  (`denseMk`), split as plain open rows + members' sample rows + generator rows (`nb_split`).

Upstream lemmas used (namespace `ProofFile.Honest.K10.YesFree`, all premises public record/shape
facts or none): `baseData_some` (premise `baseData = some D`), `batched_eq` (same), `mainBitsS_eq`,
`mainBits_behind`, `live_frame` (none); and `First.Shape.batch_mk`, `runRows_mk` (via
`K10RowVals.skel_of_forms`), `First.Close.behind_codes`, `Ground.Sh.layoutS_eq`, `grp_get`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowPlan

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open FlashVerify.Contract
open VerifiableInference.Desc.First.Shape (FormsSh formsOf runRowsS RowMk GroupMk ChainF chainF)
open VerifiableInference.Desc.Ground.Sh (StSh GrpSh stSh grpSh grp_get layoutS layoutS_eq)
open ProofFile.Honest.K10.YesFree (baseData BaseData baseData_some batchedS batched_eq mainBitsS
  mainBitsS_eq mainBits_behind live_frame closeShapeB)
open FlashVerify.Lane.Batch.K10RowCheck (ItemV TenV itemsOf rowV tenV formItems)
open FlashVerify.Lane.Batch.K10Vals (Tests join eqT collect)
open FlashVerify.Lane.Batch.K10RowRead (itemsS)
open FlashVerify.Lane.Batch.K10RowVals

/-! ## 1. The fold tests on shapes -/

/-- `keptTestsS` with the main table bits given as a function. -/
def keptTestsA (tb : ℕ → ℕ) (F : FoldShape) (k : ℕ × First.Shape.FormSh) : Tests :=
  join (eqT (if (match F.layout.members.idxOf? k.1 with
    | some i => F.layout.kept.getD i false
    | none => false) then 1 else 0) 1) (formTestsS k.2 (tb k.1))

/-- **`foldTestsS` on shapes**: the codes and the main table bits given. -/
def foldTestsA (codes : Codes) (tb : ℕ → ℕ) (F : FoldShape) (M : GroupMk) : Tests :=
  join (formTestsS M.c (F.layout.k + ceilLog2 (codes.base.getD F.code default).ell))
    (join (eqT M.d ((codes.mask.getD F.maskCode default).ell * 2 ^ F.layout.h))
      (collect M.kept (keptTestsA tb F)))

theorem foldTestsS_eq (St : Statement) (F : FoldShape) (M : GroupMk) :
    foldTestsS St F M = foldTestsA St.codes (fun o => St.tableBits o .main) F M := rfl

/-! ## 2. The plan view and the plan's constant -/

/-- **The public view the constant is computed from**: the rows' makes, the statement's shape,
the frame's group, code and mask code, and the link group's `k` and `h`. -/
structure KView where
  fm : FormsSh
  st : StSh
  g : ℕ
  code : ℕ
  maskCode : ℕ
  k : ℕ
  h : ℕ

/-- The fold's shape off the view and the group's shape (`BaseData.F` on shapes). -/
def foldShapeV (v : KView) (G : GrpSh) : FoldShape :=
  ioppFoldShape { code := v.code, maskCode := v.maskCode, k := v.k, h := v.h } (layoutS v.st G)

/-- **The plan's run-row constant**: the items' skeleton of the run rows' makes, and the fold
tests of the batched row's make. -/
def planKV (v : KView) : RowK :=
  match v.st.groups[v.g]? with
  | some G => ⟨itemsSk (runRowsS v.fm v.g G.members),
      ((batchedS v.fm v.st v.g G).map
        (foldTestsA v.st.codes (mainBitsS v.st) (foldShapeV v G))).getD {}⟩
  | none => ⟨[], {}⟩

theorem planKV_of {v : KView} {G : GrpSh} (h : v.st.groups[v.g]? = some G) :
    planKV v = ⟨itemsSk (runRowsS v.fm v.g G.members),
      ((batchedS v.fm v.st v.g G).map
        (foldTestsA v.st.codes (mainBitsS v.st) (foldShapeV v G))).getD {}⟩ := by
  unfold planKV
  rw [h]

/-- The view at a state whose record names its four. -/
def kView (s : First.S) (D : BaseData) : KView :=
  ⟨formsOf s.st, stSh s.st, (K9.recOf s).frame.group, (K9.recOf s).frame.shape.code,
    (K9.recOf s).frame.shape.maskCode, D.Gq.k, D.Gq.h⟩

/-- **The view off upstream's pair** (`ChainF`: the chain's shape and the rows' makes). -/
def kViewF (x : ChainF) : Option KView :=
  (x.1.live.frame.groups[x.1.live.frame.link]?).map fun Gq =>
    ⟨x.2, x.1.core.st, x.1.live.frame.group, x.1.live.frame.shape.code,
      x.1.live.frame.shape.maskCode, Gq.k, Gq.h⟩

theorem kViewF_chainF {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D) :
    kViewF (chainF s) = some (kView s D) := by
  obtain ⟨_, h2, _, _⟩ := baseData_some hD
  unfold kViewF chainF
  simp only [live_frame]
  have e2 : (First.Shape.frameSh (K9.recOf s).frame).groups[
      (First.Shape.frameSh (K9.recOf s).frame).link]? = some D.Gq := h2
  rw [e2]
  rfl

/-! ## 3. The plan law -/

theorem foldK_of {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D) :
    foldK s =
      ((First.Shape.batchS (D.S1 (K9.recOf s)).rowBits (K9.recOf s).frame.group
          (K10Vals.inputOf (K9.recOf s) D).layout
          ((K10Vals.inputOf (K9.recOf s) D).rows.toList.map First.Shape.rowMk)).map
        (foldTestsS (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)))).getD {} := by
  unfold foldK
  rw [hD]

/-- **The plan law**: where the record names its four, the state's run-row skeleton and fold
operands are the constant of its public view. -/
theorem gate_plan {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D) :
    Gate (planKV (kView s D)) s := by
  have hG : s.st.groups[(K9.recOf s).frame.group]? = some D.G := group_of_base hD
  have e : (kView s D).st.groups[(kView s D).g]? = some (grpSh D.G) := by
    show (stSh s.st).groups[(K9.recOf s).frame.group]? = _
    rw [grp_get, hG]
    rfl
  rw [planKV_of e]
  refine ⟨?_, ?_⟩
  · rw [skel_of_forms s hG]
    rfl
  · have hb : First.Shape.batchS (D.S1 (K9.recOf s)).rowBits (K9.recOf s).frame.group
          (K10Vals.inputOf (K9.recOf s) D).layout
          ((K10Vals.inputOf (K9.recOf s) D).rows.toList.map First.Shape.rowMk) =
        batchedS (formsOf s.st) (stSh s.st) (K9.recOf s).frame.group (grpSh D.G) :=
      (First.Shape.batch_mk _ _ _ zeroE).symm.trans (batched_eq hD zeroE)
    have hc : (spent (D.S1 (K9.recOf s)) D.m).codes = (stSh s.st).codes :=
      behind_codes _ _ _ _
    have htb : (fun o => (spent (D.S1 (K9.recOf s)) D.m).tableBits o .main) =
        mainBitsS (stSh s.st) := by
      funext o
      rw [mainBitsS_eq]
      exact mainBits_behind _ _ _ _ _
    have hL : D.F (K9.recOf s) = foldShapeV (kView s D) (grpSh D.G) := by
      unfold BaseData.F foldShapeV
      exact congrArg (ioppFoldShape _) (layoutS_eq s.st D.G).symm
    have hF : foldTestsS (spent (D.S1 (K9.recOf s)) D.m) (D.F (K9.recOf s)) =
        foldTestsA (stSh s.st).codes (mainBitsS (stSh s.st)) (foldShapeV (kView s D) (grpSh D.G)) := by
      funext M
      rw [foldTestsS_eq, hc, htb, hL]
    rw [foldK_of hD, hb, hF]
    rfl

/-- `closeShapeB` (chunk D's shape row, `K10ShapeRow.shape_row_sound`) names the four. -/
theorem base_of_shape {P : Par} {r : Rec} (h : closeShapeB P r = true) :
    ∃ D, baseData r = some D := by
  unfold closeShapeB at h
  cases hb : baseData r with
  | none => rw [hb] at h; cases h
  | some D => exact ⟨D, rfl⟩

/-- **The plan law at a stand that passes the shape guards.** -/
theorem gate_of_shape {P : Par} {s : First.S} (h : closeShapeB P (K9.recOf s) = true) :
    ∃ D, baseData (K9.recOf s) = some D ∧ Gate (planKV (kView s D)) s := by
  obtain ⟨D, hD⟩ := base_of_shape h
  exact ⟨D, hD, gate_plan hD⟩

/-- **The plan law at a stored view**: the pair's view is `v`, the record names its four. -/
theorem gate_of_view {s : First.S} {v : KView} (hv : kViewF (chainF s) = some v)
    {D : BaseData} (hD : baseData (K9.recOf s) = some D) : Gate (planKV v) s := by
  rw [kViewF_chainF hD] at hv
  rw [← Option.some.inj hv]
  exact gate_plan hD

/-- **The named premise at chunk D's entry** (CL-1e item 2's kind): in link `i` the public pair's
view is the plan's stored view `planV i`. Belongs to Batch (K9 shape), with the lanes whose blocks
turn the statement's rows (Enc K1/K2, Lookup K3, Layers K4/K5) for their parts of `ChainF`. -/
def PlanAt (planV : ℕ → KView) (i : ℕ) (s : First.S) : Prop := kViewF (chainF s) = some (planV i)

/-- **The gate at chunk D's entry in link i**, for the stored constant `planKV (planV i)`. -/
theorem gate_at_entry {planV : ℕ → KView} {i : ℕ} {P : Par} {s : First.S}
    (hP : PlanAt planV i s) (hS : closeShapeB P (K9.recOf s) = true) :
    Gate (planKV (planV i)) s := by
  obtain ⟨D, hD⟩ := base_of_shape hS
  exact gate_of_view hP hD

/-! ## 4. `KOk` on the constant -/

/-- `KOk` as a Bool on the constant (for `decide` on a concrete plan). -/
def kOkB (K : RowK) : Bool :=
  K.items.all fun it => match it with
    | .ten t => decide t.dense.Nodup
    | _ => true

theorem kOk_iff (K : RowK) : KOk K ↔ kOkB K = true := by
  unfold KOk kOkB
  rw [List.all_eq_true]
  constructor
  · intro h it hit
    cases it with
    | ten t => exact decide_eq_true (h t hit)
    | place => rfl
    | run => rfl
  · intro h t ht
    exact of_decide_eq_true (h _ ht)

/-- Every dense-variable list of a row make is duplicate-free. -/
def MkNodup (r : RowMk) : Prop :=
  (∀ t ∈ r.terms, t.v.denseVars.Nodup) ∧ ∀ f ∈ r.forms, ∀ w ∈ f.c.tensors, w.denseVars.Nodup

theorem kOk_itemsSk {rs : List RowMk} (h : ∀ r ∈ rs, MkNodup r) (T : Tests) :
    KOk ⟨itemsSk rs, T⟩ := by
  intro t ht
  obtain ⟨r, hr, hit⟩ := List.mem_flatMap.1 ht
  obtain ⟨h1, h2⟩ := h r hr
  unfold itemsOf rowSk at hit
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hit
  rcases hit with ((⟨x, ⟨u, hu, rfl⟩, hx⟩ | ⟨_, _, hx⟩) | ⟨_, _, hx⟩) | ⟨x, ⟨f, hf, rfl⟩, hx⟩
  · rcases hx with hx | hx
    · cases hx
    · cases hx
      exact h1 u hu
  · cases hx
  · cases hx
  · unfold formItems at hx
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | (⟨y, ⟨w, hw, rfl⟩, hy⟩ | ⟨_, _, hy⟩)
    · cases hx
    · rcases hy with hy | hy
      · cases hy
      · cases hy
        exact h2 f hf w hw
    · cases hy

/-- **`KOk` of the plan's constant, structurally**: every dense-variable list of the run-row
makes is duplicate-free. -/
theorem kOk_planKV {v : KView} (h : ∀ G, v.st.groups[v.g]? = some G →
    ∀ r ∈ runRowsS v.fm v.g G.members, MkNodup r) : KOk (planKV v) := by
  cases hG : v.st.groups[v.g]? with
  | none =>
    unfold planKV
    rw [hG]
    intro t ht
    cases ht
  | some G =>
    rw [planKV_of hG]
    exact kOk_itemsSk (h G hG) _

/-- **At an honest stand whose run rows are in order** (upstream `OrderRow`), the plan's
constant passes `KOk`: the check on the constant does not refuse an honest plan. -/
theorem kOk_of_order {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D)
    (hO : ∀ row ∈ (Slice.runRows s.st D.G).toList, Slice.ProxRun.OrderRow row) :
    KOk (planKV (kView s D)) := by
  have hG : s.st.groups[(K9.recOf s).frame.group]? = some D.G := group_of_base hD
  intro t ht
  rw [← (gate_plan hD).1] at ht
  obtain ⟨it, hit, hs⟩ := List.mem_map.1 ht
  unfold itemsS at hit
  rw [hG] at hit
  obtain ⟨row, hrow, hi⟩ := List.mem_flatMap.1 hit
  obtain ⟨h1, h2⟩ := hO row hrow
  have key : ∀ x : Tensor, ItemV.ten (tenV x) = it → x.InOrder → t.dense.Nodup := by
    intro x hx hxo
    subst hx
    simp only [skelI, ItemV.ten.injEq] at hs
    rw [← hs]
    exact hxo.1
  unfold itemsOf rowV at hi
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with ((⟨x, ⟨u, hu, rfl⟩, hx⟩ | ⟨_, _, hx⟩) | ⟨_, _, hx⟩) | ⟨x, ⟨f, hf, rfl⟩, hx⟩
  · rcases hx with hx | hx
    · subst hx
      cases hs
    · exact key u.v hx.symm (h1 u hu)
  · subst hx
    cases hs
  · subst hx
    cases hs
  · unfold formItems at hx
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hx
    rcases hx with hx | (⟨y, ⟨w, hw, rfl⟩, hy⟩ | ⟨_, _, hy⟩)
    · subst hx
      cases hs
    · rcases hy with hy | hy
      · subst hy
        cases hs
      · exact key w hy.symm (h2 f hf w hw)
    · subst hy
      cases hs

/-! ## 5. The dense-variable count `nb` -/

/-- The dense variables of one row make: over its terms' tensors and its forms' tensors. -/
def denseMk (r : RowMk) : ℕ :=
  (r.terms.map fun t => t.v.denseVars.length).sum +
    (r.forms.map fun f => (f.c.tensors.map fun w => w.denseVars.length).sum).sum

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

theorem nBits_row (r : RowMk) : ((itemsOf (rowSk r)).map nBits).sum = denseMk r := by
  unfold itemsOf rowSk denseMk
  simp only [List.map_append, List.sum_append, sum_map_flatMap, formItems, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil, nBits, tenSk, List.length_map, List.map_map,
    Function.comp_def]
  simp

/-- **`nb` of a skeleton from row makes**: their dense variables. -/
theorem nb_itemsSk (rs : List RowMk) (T : Tests) :
    nb ⟨itemsSk rs, T⟩ = (rs.map denseMk).sum := by
  unfold nb itemsSk
  dsimp only
  rw [sum_map_flatMap]
  simp only [nBits_row]

/-- **`nb` of the plan's constant.** -/
theorem nb_planKV {v : KView} {G : GrpSh} (h : v.st.groups[v.g]? = some G) :
    nb (planKV v) = ((runRowsS v.fm v.g G.members).map denseMk).sum := by
  rw [planKV_of h, nb_itemsSk]

/-- **`nb` split by source**: the group's plain open rows, the members' sample rows (in the
members' order), the group's generator rows. -/
theorem nb_split {v : KView} {G : GrpSh} (h : v.st.groups[v.g]? = some G) :
    nb (planKV v) =
      ((((v.fm.groups[v.g]?).getD []).filter (·.kind == .plain)).map denseMk).sum +
      (G.members.map fun o => (((v.fm.oracles[o]?).getD []).map denseMk).sum).sum +
      ((((v.fm.groups[v.g]?).getD []).filter (·.kind == .generator)).map denseMk).sum := by
  rw [nb_planKV h]
  unfold runRowsS
  simp only [List.map_append, List.sum_append, sum_map_flatMap]

/-- **The producer's price** at the plan's constant: `nb + 1` cells, `8 (nb + 1)` bytes, at a
stand where the gate holds (`rowBytesV_size`). -/
theorem rowBytes_plan {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D) :
    (rowBytesV (planKV (kView s D)) s).size = 8 * (nb (planKV (kView s D)) + 1) :=
  rowBytesV_size (gate_plan hD)

/-! ## 6. Chunk D's entry premise (Lookup K8-C's exit conjunct) -/

/-- **What chunk D assumes of its entry state about the run-row constant** (and what Lookup's
K8-C exit, `entry_of_rowsV`, produces): the state's run-row skeleton and fold operands are `K`
(`Gate K s`), and `K` passes the constant check (`KOk K`). -/
def EntryGate (K : RowK) (s : First.S) : Prop := Gate K s ∧ KOk K

/-- **Discharge by the plan law** at a stand whose record names its four, with the constant's
check (`kOkB`, `decide` on a concrete view). -/
theorem entryGate_plan {s : First.S} {D : BaseData} (hD : baseData (K9.recOf s) = some D)
    (hK : kOkB (planKV (kView s D)) = true) : EntryGate (planKV (kView s D)) s :=
  ⟨gate_plan hD, (kOk_iff _).2 hK⟩

/-- **Discharge at chunk D's entry in link i** for the stored constant `planKV (planV i)`: the
pair's view is the plan's (`PlanAt`), the shape guards pass (`closeShapeB`), and the constant's
check says yes. -/
theorem entryGate_at_entry {planV : ℕ → KView} {i : ℕ} {P : Par} {s : First.S}
    (hP : PlanAt planV i s) (hS : closeShapeB P (K9.recOf s) = true)
    (hK : kOkB (planKV (planV i)) = true) : EntryGate (planKV (planV i)) s :=
  ⟨gate_at_entry hP hS, (kOk_iff _).2 hK⟩

section Cut
open FlashVerify.Pilot
open Air.Flat

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)
  (Q : First.Close.Par) (ft : ℕ) (K : RowK)

/-- **Chunk D's entry, as one Prop over the cut cells and the state**: the cells represent the
state in `relRV` (view + handle `rowHandleV K s` at phase 0) and `EntryGate K s`. -/
def EntryD (x : (relRV CC absCore n Q ft K).Cells (F P)) (s : First.S) : Prop :=
  (relRV CC absCore n Q ft K).Rel x s ∧ EntryGate K s

/-- **Lookup's producer duty in one step**: the view, the handle, and the entry gate. -/
theorem entryD_of_rowsV {x : (relRV CC absCore n Q ft K).Cells (F P)} {s : First.S}
    (h : (K10RowCut.relV CC absCore n Q ft).Rel x s)
    (hh : K10RowCut.absHandle (K10RowCut.handleCells CC n x) = rowHandleV K s)
    (hg : EntryGate K s) : EntryD CC absCore n Q ft K x s :=
  ⟨entry_of_rowsV CC absCore n Q ft K h hh, hg⟩

end Cut

end FlashVerify.Lane.Batch.K10RowPlan
