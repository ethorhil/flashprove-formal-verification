import FlashVerify.Lane.Prox.K12ShapeStages
import FlashVerify.Lane.Prox.K12Instances

/-! The order/check traversal at the nine stored stage lists. These certificates
still require store order at ENTRY; they do not assert that the first-chain
shape interpreter or its 25-link attachment has been completed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12 H2K.JointK

/-- The complete trace includes every fold, switch boundary, next theta batch
and the terminal BASE input. The incoming order premise is made only once. -/
def TraversalChecks (stages : List Fmt.M1.Stage) : Prop :=
  ∀ (p : P12), p.nums.stages = stages → p.early = true → p.answers = 1 →
    ∀ (t t' : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))),
      StoreOrder t.st →
      (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t' →
      ∃ first rest t1, stages = first :: rest ∧
        TestOrder t1 ∧ StageOrderTrace p rest 0 first t1 t'

theorem traversal_checks (stages : List Fmt.M1.Stage) : TraversalChecks stages := by
  intro p hp he ha t t' rs gs ho h
  obtain ⟨first, rest, t1, hs, ho1, htrace⟩ := guarded_order_trace p he ha t t' rs gs ho h
  exact ⟨first, rest, t1, hp.symm.trans hs, ho1, htrace⟩

theorem proof_1_2_traversal : TraversalChecks K12Instances.proof_1_2 :=
  traversal_checks _
theorem proof_2_9_traversal : TraversalChecks K12Instances.proof_2_9 :=
  traversal_checks _
theorem proof_2_10_traversal : TraversalChecks K12Instances.proof_2_10 :=
  traversal_checks _
theorem proof_3_2_traversal : TraversalChecks K12Instances.proof_3_2 :=
  traversal_checks _
theorem key_1_5_traversal : TraversalChecks K12Instances.key_1_5 :=
  traversal_checks _
theorem key_2_9_traversal : TraversalChecks K12Instances.key_2_9 :=
  traversal_checks _
theorem key_2_10_traversal : TraversalChecks K12Instances.key_2_10 :=
  traversal_checks _
theorem key_3_2_traversal : TraversalChecks K12Instances.key_3_2 :=
  traversal_checks _
theorem link_7_traversal : TraversalChecks K12Instances.link_7 :=
  traversal_checks _

end FlashVerify.Lane.Prox.K12Shape
