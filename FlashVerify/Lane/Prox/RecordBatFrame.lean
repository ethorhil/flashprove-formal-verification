import FlashVerify.Lane.Prox.RecordBatRows
import Johnson.Desc.Own.LayoutAgree

/-! BAT's combineFrameAt metadata at a checked fixed layout. The row context
contains no coefficients. Code indices and the kept length are additional
data cells; they were framed by the front-only representation. -/
namespace FlashVerify.Lane.Prox.RecordBatFrame
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure GroupData (F : Type) where
  code : F
  maskCode : F
  kept : F
deriving ProvableStruct

abbrev Inputs (w : RowContextSize) := ProvablePair (RowContextCells w) GroupData

def group {w : RowContextSize} (i : Inputs w (F P)) (G : OnBytes.Group) : OnBytes.Group :=
  { G with
    code := i.2.code.val
    maskCode := i.2.maskCode.val
    kept := Array.replicate i.2.kept.val false }

def check {w : RowContextSize} (i : Inputs w (F P)) : Bool :=
  ((rowStatementAbs i.1).groups[i.1.group.val]?).any fun G =>
    OnBytes.Means.groupOkB (rowStatementAbs i.1) (group i G)

def circuit {w : RowContextSize} (expected : Inputs w (F P)) :
    GeneralFormalCircuit (F P) (Inputs w) unit :=
  projectedLock id id (fun _ _ => rfl) expected (check expected)

structure Reading {w : RowContextSize} (i : Inputs w (F P)) (t : K12.T12)
    (G : OnBytes.Group) : Prop where
  state : rowStatementAbs i.1 = rowStatementView t.st
  index : i.1.group.val = t.g
  code : i.2.code.val = G.code
  maskCode : i.2.maskCode.val = G.maskCode
  kept : i.2.kept.val = G.kept.size

theorem groupOk_view (S : OnBytes.Statement) (G : OnBytes.Group) :
    OnBytes.Means.groupOkB (rowStatementView S) G = OnBytes.Means.groupOkB S G := by
  unfold OnBytes.Means.groupOkB
  simp only [rowStatementView, Array.size_map]
  apply congrArg (Bool.and _)
  apply congrArg (List.all _)
  funext o
  simp only [Array.getElem?_map]
  cases S.oracles[o]? <;> rfl

theorem groupOk_fields (S : OnBytes.Statement) (G H : OnBytes.Group)
    (hcode : G.code = H.code) (hmask : G.maskCode = H.maskCode)
    (hmem : G.members = H.members) (hkept : G.kept.size = H.kept.size) :
    OnBytes.Means.groupOkB S G = OnBytes.Means.groupOkB S H := by
  simp only [OnBytes.Means.groupOkB, hcode, hmask, hmem, hkept]

theorem groupOk_of_spec {w : RowContextSize} (expected i : Inputs w (F P))
    (t : K12.T12) (G : OnBytes.Group) (hg : t.st.groups[t.g]? = some G)
    (rd : Reading i t G) (d : ProverData (F P))
    (h : (circuit expected).Spec i () d) : OnBytes.Means.groupOkB t.st G = true := by
  obtain ⟨heq, hcheck⟩ := h
  change i = expected at heq
  change check expected = true at hcheck
  rw [← heq] at hcheck
  unfold check at hcheck
  rw [rd.state, rd.index] at hcheck
  simp only [rowStatementView, Array.getElem?_map, hg, Option.map_some, Option.any_some] at hcheck
  have hfields : OnBytes.Means.groupOkB (rowStatementView t.st) (group i (rowGroupView G)) =
      OnBytes.Means.groupOkB (rowStatementView t.st) G := by
    apply groupOk_fields
    · exact rd.code
    · exact rd.maskCode
    · rfl
    · simpa only [group, Array.size_replicate] using rd.kept
  change OnBytes.Means.groupOkB (rowStatementView t.st) (group i (rowGroupView G)) = true at hcheck
  rw [hfields, groupOk_view] at hcheck
  exact hcheck

theorem layout_begun (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group) :
    Own.layoutOf (OnBytes.Slice.begun S g G) { G with inRun := true, rows := #[] } =
      Own.layoutOf S G := by
  have hc : (OnBytes.Slice.begun S g G).codes = S.codes :=
    RecordBatRows.closed_codes G.members.toList S
  have hshape : ∀ o : Nat, ((OnBytes.Slice.begun S g G).oracles[o]?).map (·.shape) =
      (S.oracles[o]?).map (·.shape) := RecordBatRows.closed_shapes G.members.toList S
  have hr : ∀ o p, (OnBytes.Slice.begun S g G).rowBits o p = S.rowBits o p :=
    RecordBatRows.shape_rowBits _ _ hshape
  have ht : ∀ o p, Own.tableThere (OnBytes.Slice.begun S g G) o p = Own.tableThere S o p := by
    intro o p
    apply RecordBatRows.shape_there
    intro o
    exact RecordBatRows.closed_shapes G.members.toList S o
  simp only [Own.layoutOf, Own.blockBits, ht, hr, hc]

theorem groupOk_begun (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group) :
    OnBytes.Means.groupOkB (OnBytes.Slice.begun S g G) { G with inRun := true, rows := #[] } =
      OnBytes.Means.groupOkB S G := by
  have hsize : (OnBytes.Slice.begun S g G).oracles.size = S.oracles.size := by
    change (OnBytes.Slice.closeLedgers S G.members.toList).oracles.size = _
    generalize G.members.toList = os
    induction os generalizing S with
    | nil => rfl
    | cons o os ih =>
      simpa only [OnBytes.Slice.closeLedgers, List.foldl_cons, Array.size_modify] using
        (ih { S with oracles := S.oracles.modify o fun x =>
          { x with ledger := x.ledger.map fun l => { l with closed := true } } })
  unfold OnBytes.Means.groupOkB
  rw [hsize]
  apply congrArg (Bool.and _)
  apply congrArg (List.all _)
  funext o
  have hs := RecordBatRows.closed_shapes G.members.toList S o
  change ((OnBytes.Slice.begun S g G).oracles[o]?).map (·.shape) = _ at hs
  cases hx : (OnBytes.Slice.begun S g G).oracles[o]? <;>
    cases hy : S.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at hs ⊢
  · cases hs
  · cases hs
  · rw [hs]

theorem frame_of_groupOk (t : K12.T12) (G : OnBytes.Group)
    (hg : t.st.groups[t.g]? = some G) (hok : OnBytes.Means.groupOkB t.st G = true) :
    OnBytes.Means.combineFrameAt (OnBytes.Slice.begun t.st t.g G) t.g
      (K12Bat.inputFor t G) = true := by
  have hG := RecordBatRows.begun_group t.st t.g G hg
  have hL := Own.layout_of_group hG
  rw [layout_begun] at hL
  simp only [OnBytes.Means.combineFrameAt, hG, hL, K12Bat.inputFor,
    groupOk_begun, hok, Bool.true_and]
  simp [OnBytes.Means.layoutEqB]

theorem frame_of_spec {w : RowContextSize} (expected i : Inputs w (F P))
    (t : K12.T12) (G : OnBytes.Group) (hg : t.st.groups[t.g]? = some G)
    (rd : Reading i t G) (d : ProverData (F P)) (h : (circuit expected).Spec i () d) :
    OnBytes.Means.combineFrameAt (OnBytes.Slice.begun t.st t.g G) t.g
      (K12Bat.inputFor t G) = true :=
  frame_of_groupOk t G hg (groupOk_of_spec expected i t G hg rd d h)

end FlashVerify.Lane.Prox.RecordBatFrame
