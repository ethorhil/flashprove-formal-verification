import FlashVerify.Lane.Prox.K12ViewRows
import FlashVerify.Lane.Prox.K12ViewShapeObstruction

/-! The public width premise is separate from source-row validity.
Every source row here passes the literal Ground.rowL guard, not only RowIn.
The example concerns the standalone behind part on arbitrary states; it
does not satisfy or refute the public full-kind plan/reachability hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction
open OnBytes VerifiableInference.Desc ShapeObstruction

def wideTensor : Tensor := { pairs := List.replicate 63 (oneE, oneE) }
def wideRow : Row := { terms := #[{ oracle := 0, part := .main, v := wideTensor }] }

def wideInput : K12.T12 :=
  { unitInput with st := {
      codes := { base := #[⟨64, 2 ^ 63, 0⟩], mask := #[⟨2, 1, 0⟩] }
      oracles := #[{ shape := { code := 0, mainRows := 1 } }]
      groups := #[{ code := 0, members := #[0], kept := #[false], rows := #[wideRow] }] } }

def wideResult : Except String K12.T12 :=
  (K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).decide wideInput [] []

def wideOutput : K12.T12 := wideResult.toOption.getD wideInput

theorem wide_rowL : Ground.ok (Ground.rowL wideInput.st 0 wideRow) = true := by
  decide +kernel

theorem wide_group_ok :
    Means.groupOkB wideInput.st (wideInput.st.groups.getD 0 default) = true := by
  decide +kernel

theorem wide_rows : StateRows wideInput := by
  have hg : ∀ (g : Nat) (G : Group), wideInput.st.groups[g]? = some G →
      G = wideInput.st.groups.getD 0 default := by
    intro g G hG
    have hm := Array.mem_of_getElem? hG
    simpa [wideInput] using hm
  have hin : Means.rowInB wideInput.st (wideInput.st.groups.getD 0 default) wideRow = true := by
    decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · intro g G hG
    rw [hg g G hG]
    exact Means.groupOk_of wide_group_ok
  · intro g G hG r hr
    rw [hg g G hG] at hr ⊢
    have he : r = wideRow := by simpa [wideInput] using hr
    rw [he]
    exact Means.rowIn_of hin
  · intro o x hx r hr
    have hm := Array.mem_of_getElem? hx
    have he : x = ({ shape := { code := 0, mainRows := 1 } } : OnBytes.Oracle) := by
      simpa [wideInput] using hm
    subst x
    cases hr

theorem wide_shape : StateShape wideInput := by
  simp [StateShape, RowShape, wideInput, wideRow, unitInput]

theorem wide_order : StateOrder wideInput := by
  simp [StateOrder, wideInput, wideRow, unitInput, OnBytes.Slice.ProxRun.OrderRow,
    wideTensor, Tensor.InOrder]

theorem wide_input_rel (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E) :
    RowsRel E wideInput wideInput := rowsRel_refl E hrefl wide_shape wide_order wide_rows

theorem wide_succeeds : wideResult.isOk = true := by decide +kernel

theorem wide_returns : wideResult = .ok wideOutput := by
  have h := wide_succeeds
  unfold wideOutput
  cases hr : wideResult with
  | error e => simp [hr, Except.isOk, Except.toBool] at h
  | ok t => rfl

/-- One group bit is inserted; there is no rowIn or tensorOk refusal here. -/
theorem wide_output_dimensions :
    (match wideOutput.pass with
      | .claim r L => (L.k + L.logEll, r.c.tensors.map Tensor.vars)
      | _ => (0, [])) = (64, [64]) := by decide +kernel

theorem wide_output_bad_fit : pendingFits wideOutput = false := by decide +kernel

theorem wide_not_shape : ¬ StateShape wideOutput := by
  intro h
  have hf := stateShape_pendingFits h
  rw [wide_output_bad_fit] at hf
  cases hf

open FlashVerify.Contract FlashVerify.Compose K12Stages

/-- Source RowIn, even strengthened to the literal rowL guard, does not
remove the independent public combined-width premise from batch safety.
This theorem is independent of which form equivalence replaces SEquiv. -/
theorem behind_not_rows_partTransport (ft : Nat)
    (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E) :
    ¬ Composition.PartTransport ft (RowsRel E)
      ((K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).at
        "behind" default [] : Block K12.T12 Unit) := by
  intro transport
  let b : Block K12.T12 Unit :=
    (K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).at
      "behind" default []
  have hs : blockStep ft b wideInput ([], []) = some wideOutput :=
    blockStep_of_decide b ([], []) _ _ rfl rfl wide_returns
  obtain ⟨out', hout', hrel⟩ := transport ([], []) _ _ _ (wide_input_rel E hrefl) hs
  rw [hs] at hout'
  cases hout'
  exact wide_not_shape hrel.1.2.1.1

end FlashVerify.Lane.Prox.K12CoeffIndep.RowsObstruction
