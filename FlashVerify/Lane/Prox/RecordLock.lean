import FlashVerify.Field.E3

/-! Equality with fixed metadata is checked on every carried cell in the
metadata view. The equality is a conclusion of constraints. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {I : TypeMap} [ProvableType I]

def lockMain (expected : I (F P)) (i : Var I (F P)) : Circuit (F P) Unit :=
  Circuit.forEach ((toElements (M := I) i).zip (toElements (M := I) expected)) fun x =>
    x.1 === Expression.const x.2

instance lockElaborated (expected : I (F P)) :
    ElaboratedCircuit (F P) I unit (lockMain expected) := by
  elaborate_circuit

theorem lock_soundness (expected : I (F P)) :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P)
      (lockMain expected) (fun _ _ => True) (fun i _ _ => i = expected) := by
  circuit_proof_start [lockMain]
  have hc : toElements input = toElements expected := by
    apply Vector.ext
    intro k hk
    have h := h_holds ⟨k, hk⟩
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm,
      ProvableType.getElem_eval_toElements, h_input] at h
    exact h
  simpa only [ProvableType.fromElements_toElements] using
    congrArg (fun xs => (fromElements xs : I (F P))) hc

theorem lock_completeness (expected : I (F P)) :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P)
      (lockMain expected) (fun i _ _ => i = expected) (fun _ _ _ => True) := by
  circuit_proof_start [lockMain]
  intro k
  simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm,
    ProvableType.getElem_eval_toElements, h_input, h_assumptions]

def lock (expected : I (F P)) : GeneralFormalCircuit (F P) I unit where
  main := lockMain expected
  Spec i _ _ := i = expected
  ProverAssumptions i _ _ := i = expected
  soundness := lock_soundness expected
  completeness := lock_completeness expected

end

theorem struct_pair_eval {A B : TypeMap} [ProvableStruct A] [ProvableStruct B]
    (env : Environment (F P)) (a : A (Expression (F P))) (b : B (Expression (F P))) :
    eval env ((a, b) : ProvablePair A B (Expression (F P))) =
      (ProvableStruct.eval env a, ProvableStruct.eval env b) := by
  exact (eval_pair (α := A) (β := B) env a b).trans
    (Prod.ext (ProvableStruct.eval_eq_eval (α := A) env a)
      (ProvableStruct.eval_eq_eval (α := B) env b))

theorem struct_vector_get_eval {I : TypeMap} [ProvableStruct I] {n : Nat}
    (env : Environment (F P)) (vars : Vector (I (Expression (F P))) n)
    (values : Vector (I (F P)) n) (h : eval env vars = values) (k : Fin n) :
    ProvableStruct.eval env vars[k.val] = values[k.val] := by
  have hv := (getElem_eval_vector env vars k.val k.isLt).trans
    (congrArg (fun xs : Vector (I (F P)) n => xs[k.val]) h)
  exact (ProvableStruct.eval_eq_eval (α := I) env vars[k.val]).symm.trans hv

section Projected
variable {I J : TypeMap} [ProvableType I] [ProvableType J]
variable (viewVars : Var I (F P) → Var J (F P))
variable (viewValues : I (F P) → J (F P))
variable (view_eval : ∀ (env : Environment (F P)) (i : Var I (F P)),
  eval env (viewVars i) = viewValues (eval env i))

def projectedLockMain (expected : J (F P)) (good : Bool) (i : Var I (F P)) : Circuit (F P) Unit := do
  lock expected (viewVars i)
  Expression.const (if good then (1 : F P) else 0) === 1

instance projectedLockElaborated (expected : J (F P)) (good : Bool) :
    ElaboratedCircuit (F P) I unit (projectedLockMain viewVars expected good) := by
  elaborate_circuit

include view_eval in
theorem projectedLock_soundness (expected : J (F P)) (good : Bool) :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P)
      (projectedLockMain viewVars expected good) (fun _ _ => True)
      (fun i _ _ => viewValues i = expected ∧ good = true) := by
  circuit_proof_start [projectedLockMain, lock]
  obtain ⟨hv, hg⟩ := h_holds
  rw [view_eval, h_input] at hv
  refine ⟨hv, ?_⟩
  cases good
  · exact False.elim (zero_ne_one hg)
  · rfl

include view_eval in
theorem projectedLock_completeness (expected : J (F P)) (good : Bool) :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P)
      (projectedLockMain viewVars expected good)
      (fun i _ _ => viewValues i = expected ∧ good = true) (fun _ _ _ => True) := by
  circuit_proof_start [projectedLockMain, lock]
  rw [view_eval, h_input]
  exact ⟨h_assumptions.1, by simp [h_assumptions.2]⟩

def projectedLock (expected : J (F P)) (good : Bool) : GeneralFormalCircuit (F P) I unit where
  main := projectedLockMain viewVars expected good
  Spec i _ _ := viewValues i = expected ∧ good = true
  ProverAssumptions i _ _ := viewValues i = expected ∧ good = true
  soundness := projectedLock_soundness viewVars viewValues view_eval expected good
  completeness := projectedLock_completeness viewVars viewValues view_eval expected good

end Projected
end FlashVerify.Lane.Prox.Record
