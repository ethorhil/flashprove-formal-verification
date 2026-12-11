import FlashVerify.Lane.Prox.K12ShapeLinkPrefix
import FlashVerify.Lane.Prox.K12ShapeRunEntry

/-! Stored link source certificates attached to the complete K12 trace. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc _root_.Desc.K15

theorem sourceReady_iff (S : Statement) :
    SourceReady S ↔ SourceValid S ∧ S.codes.lengthsOk = true := Iff.rfl

theorem stored_zeroCellAt (i : StoredInstance) (t : K12.T12)
    (hs : SourceReady t.st) : ZeroCellAt (storedParams i) t :=
  zeroCellAt_of_sources (storedParams i) (storedParams_controls i).1
    (storedParams_controls i).2 i (storedParams_stages i) t hs.1 hs.2

/-- The seventh actual stored link block's K12 entry, with no incoming
row/order/source premise and no internal check premise. -/
theorem stored_link_zeroCellAt (key : TableKey × TableKey)
    (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks 0 ((linkProtocolChain frP).blocksInOrder.take 6)
      (first frP.codes key) rs cols = .ok out)
    (t : K12.T12) (he : enter out.1 = .ok t) : ZeroCellAt (storedParams .link) t := by
  apply stored_zeroCellAt .link t
  have ht : t.st = out.1.st := by cases he; rfl
  rw [ht]
  exact stored_link_entry_sources key rs cols out hf

end FlashVerify.Lane.Prox.K12Shape
