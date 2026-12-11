import FlashVerify.Lane.Prox.K12Shape
import Johnson.Desc.First.Shape.TestForms
import Johnson.Desc.First.Batch.Shape.DoorMkRow
import Johnson.Desc.Own.ShapesMean

/-! Shape-only closing inputs, resolved in the actual beginRun order.  No exact-row
replay, LinkProducers, or cancelled seating file is imported here. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape
open VerifiableInference.Desc.Ground.Sh (StSh stSh grpSh layoutS)

/-- Resolve the public row skeletons before beginRun consumes the open rows. -/
def storeClosing (a : StSh) (f : FormsSh) (g count : Nat) : Option ClosingPlan :=
  (a.groups[g]?).map fun G =>
    ⟨rowBitsS a, g, layoutS a G, runRowsS f g G.members, count⟩

/-- The stored shape invariant determines every ordered batch input at once. -/
theorem storeClosing_beginRun {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g : Nat) (input : RunInput) (a : StSh) (fs : FormsSh)
    (ha : stSh d.st = a) (hf : formsOf d.st = fs) (gamma : List E)
    (hr : Ground.beginRunP d g = some (input, d')) :
    ∃ p, storeClosing a fs g gamma.length = some p ∧
      InputsMatch p d.st g input gamma := by
  obtain ⟨G, hg, hl, hrows, _⟩ := beginRun_forms hr
  have hG : a.groups[g]? = some (grpSh G) := by
    rw [← ha]
    show (d.st.groups.toList.map grpSh)[g]? = _
    rw [List.getElem?_map, Array.getElem?_toList, hg]
    rfl
  refine ⟨⟨rowBitsS a, g, layoutS a (grpSh G),
    runRowsS fs g G.members.toList, gamma.length⟩, ?_, ?_⟩
  · unfold storeClosing
    rw [hG]
    rfl
  · refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · funext o part
      rw [← ha]
      exact rowBits_sh d.st o part
    · rw [hl, ← ha, VerifiableInference.Desc.Ground.Sh.layoutS_eq]
    · rw [hrows, hf]

/-- Full batch shape, including kept forms and mask width, from resolved stores. -/
theorem storeClosing_batch {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g : Nat) (input : RunInput) (a : StSh) (fs : FormsSh)
    (ha : stSh d.st = a) (hf : formsOf d.st = fs) (gamma : List E)
    (hr : Ground.beginRunP d g = some (input, d'))
    (chi : E) (row : GroupRow) (hb : Own.batch d.st g input chi = some row) :
    ∃ p, storeClosing a fs g gamma.length = some p ∧
      p.batch = some (groupMk row) ∧ p.closed = some (shape (row.c.fixLow gamma)) := by
  obtain ⟨p, hp, hm⟩ := storeClosing_beginRun d d' g input a fs ha hf gamma hr
  have h := shape_batch d.st g input chi
  rw [hb, Option.map_some, hm.bits, hm.group, hm.layout, hm.rows] at h
  exact ⟨p, hp, h.symm, closing_shape hm hb oneE⟩

/-- All three numerical checks associated with a closing; none holds a field value. -/
def ClosingPlan.checks (p : ClosingPlan) (F : FoldShape) (ell ellZk : Nat)
    (tableBits : Nat → Nat) (switchVars baseVars : Nat) : Option (Bool × Bool × Bool) :=
  p.batch.map fun row =>
    (foldRowFitsS ell ellZk tableBits F row,
      formFitsS (row.c.fixLow p.gammaCount) switchVars,
      formFitsS ((row.c.fixLow p.gammaCount).fixLow 1) baseVars)

/-- Attach fold, G28 and BASE identities together; the order premise is on input
producers, not on the output form or the outcome of any of these three checks. -/
theorem closing_checks {p : ClosingPlan} {S : Statement} {g : Nat} {input : RunInput}
    {gamma : List E} (hm : InputsMatch p S g input gamma) {chi : E} {row : GroupRow}
    (hb : Own.batch S g input chi = some row)
    (ho : ∀ r ∈ input.rows.toList, OrderRow r) (F : FoldShape)
    (eps : E) (switchVars baseVars : Nat) :
    p.checks F (S.codes.base.getD F.code default).ell
        (S.codes.mask.getD F.maskCode default).ell (fun o => S.tableBits o .main)
        switchVars baseVars =
      some (Own.foldRowFits S F row, Own.formFits (row.c.fixLow gamma eps) switchVars,
        Own.formFits ((row.c.fixLow gamma eps).fixLow [zeroE]) baseVars) := by
  have h := shape_batch S g input chi
  rw [hb, Option.map_some, hm.bits, hm.group, hm.layout, hm.rows] at h
  have hord := closing_order ho hb gamma eps
  unfold ClosingPlan.checks ClosingPlan.batch
  rw [← h, Option.map_some, batch_foldRowFits_eq ho hb,
    formFits_eq hord, base_formFits_eq hord, shape_fixLow, hm.count]
  rfl

/-- Input orders can be attached to a statement independently of its shape. -/
def StoreOrder (S : Statement) : Prop :=
  (∀ G ∈ S.groups.toList, ∀ r ∈ G.rows.toList, OrderRow r) ∧
    ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, OrderRow r

theorem storeOrder_runRows {S : Statement} (h : StoreOrder S) (g : Nat) (G : Group)
    (hg : S.groups[g]? = some G) : ∀ r ∈ (OnBytes.Slice.runRows S G).toList, OrderRow r := by
  have hG := h.1 G (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
  have hm : ∀ (members : List Nat) (a : Array Row),
      (∀ r ∈ a.toList, OrderRow r) →
      ∀ r ∈ (members.foldl
        (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) a).toList,
        OrderRow r := by
    intro members
    induction members with
    | nil => intro a ha; exact ha
    | cons o members ih =>
      intro a ha
      apply ih
      intro r hr
      rw [Array.toList_append] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ha r hr
      · cases ho : S.oracles[o]? with
        | none => rw [ho] at hr; cases hr
        | some x =>
          rw [ho] at hr
          exact h.2 x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? ho)) r hr
  intro r hr
  unfold OnBytes.Slice.runRows at hr
  rw [Array.toList_append] at hr
  rcases List.mem_append.mp hr with hr | hr
  · rw [Array.toList_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hG r (Array.mem_toList_iff.mpr
        (Array.mem_of_mem_filter (Array.mem_toList_iff.mp hr)))
    · apply hm G.members.toList #[] (fun _ h => (nomatch h)) r
      simpa only [Array.foldl_toList] using hr
  · exact hG r (Array.mem_toList_iff.mpr
      (Array.mem_of_mem_filter (Array.mem_toList_iff.mp hr)))

/-- A successful beginRun discharges the per-input order premise globally. -/
theorem storeOrder_beginRun {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g : Nat) (input : RunInput) (h : StoreOrder d.st)
    (hr : Ground.beginRunP d g = some (input, d')) :
    ∀ r ∈ input.rows.toList, OrderRow r := by
  unfold Ground.beginRunP at hr
  split at hr
  · obtain ⟨G, hg, he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    exact storeOrder_runRows h g G hg
  · cases hr

/-- beginRun consumes rows and closes ledgers, but changes no table dimensions. -/
theorem beginRun_rowBits {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g : Nat) (input : RunInput) (hr : Ground.beginRunP d g = some (input, d')) :
    d'.st.rowBits = d.st.rowBits := by
  unfold Ground.beginRunP at hr
  split at hr
  · obtain ⟨G, _, he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    funext o part
    exact OnBytes.Slice.begun_rowBits d.st g G o part
  · cases hr

/-- The real batch runs AFTER beginRun.  The plan is resolved BEFORE it consumes
the open rows; this theorem transports the row-bit function across that boundary. -/
theorem storeClosing_beginRun_after {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g : Nat) (input : RunInput) (a : StSh) (fs : FormsSh)
    (ha : stSh d.st = a) (hf : formsOf d.st = fs) (gamma : List E)
    (hr : Ground.beginRunP d g = some (input, d')) :
    ∃ p, storeClosing a fs g gamma.length = some p ∧
      InputsMatch p d'.st g input gamma := by
  obtain ⟨p, hp, hm⟩ := storeClosing_beginRun d d' g input a fs ha hf gamma hr
  refine ⟨p, hp, ⟨?_, hm.group, hm.layout, hm.rows, hm.count⟩⟩
  rw [beginRun_rowBits d d' g input hr]
  exact hm.bits

/-- The whole local closing interface: only the incoming shape and producer-order
invariant are supplied. No row-by-row shape or order premises, ExactRows, or
successful shape checks are assumed.  The coordinate count is public plan data. -/
theorem storeClosing_checks {L : Type} (d d' : _root_.Desc.Plain.DState L)
    (g count : Nat) (input : RunInput) (a : StSh) (fs : FormsSh)
    (ha : stSh d.st = a) (hf : formsOf d.st = fs) (ho : StoreOrder d.st)
    (gamma : List E) (hlen : gamma.length = count)
    (hr : Ground.beginRunP d g = some (input, d')) (chi : E) (row : GroupRow)
    (hb : Own.batch d'.st g input chi = some row) (F : FoldShape)
    (eps : E) (switchVars baseVars : Nat) :
    (storeClosing a fs g count).bind (fun p =>
      p.checks F (d'.st.codes.base.getD F.code default).ell
        (d'.st.codes.mask.getD F.maskCode default).ell
        (fun o => d'.st.tableBits o .main) switchVars baseVars) =
      some (Own.foldRowFits d'.st F row, Own.formFits (row.c.fixLow gamma eps) switchVars,
        Own.formFits ((row.c.fixLow gamma eps).fixLow [zeroE]) baseVars) := by
  obtain ⟨p, hp, hm⟩ := storeClosing_beginRun_after d d' g input a fs ha hf gamma hr
  rw [hlen] at hp
  rw [hp]
  exact closing_checks hm hb (storeOrder_beginRun d d' g input ho hr) F eps switchVars baseVars

end FlashVerify.Lane.Prox.K12Shape
