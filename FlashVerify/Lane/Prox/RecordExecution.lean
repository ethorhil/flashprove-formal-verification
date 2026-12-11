import FlashVerify.Lane.Prox.RecordFrontCompose

/-! A bundle of actual evaluated circuit constraints, used to keep part
adapter arguments readable. It carries no semantic record-validity premise. -/
namespace FlashVerify.Lane.Prox.RecordExecution
open FlashVerify.E3 RecordFront

set_option autoImplicit false
set_option relaxedAutoImplicit false

structure Run {I : TypeMap} [ProvableType I] (c : Checked I) (i : I (F P)) where
  offset : Nat
  env : Environment (F P)
  vars : Var I (F P)
  input : eval env vars = i
  holds : ConstraintsHold.Soundness env ((c.circuit.main vars).operations offset)

theorem spec {I : TypeMap} [ProvableType I] {c : Checked I} {i : I (F P)} (run : Run c i) :
    c.circuit.Spec i () run.env.data := by
  have h := (c.circuit.soundness run.offset run.env run.vars i run.input
    (c.assumptions i run.env.data) run.holds).1
  exact h

end FlashVerify.Lane.Prox.RecordExecution
