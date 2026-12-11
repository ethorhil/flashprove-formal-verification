import FlashVerify.Lane.Prox.RecordLock

/-! Small composition rules keep the full front proof independent of its
large carried-state encoding. Every composed soundness assumption is True. -/
namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Checked (I : TypeMap) [ProvableType I] where
  circuit : GeneralFormalCircuit (F P) I unit
  assumptions : ∀ i d, circuit.Assumptions i d

section
variable {I J : TypeMap} [ProvableType I] [ProvableType J]

def emptyMain (_ : Var I (F P)) : Circuit (F P) Unit := pure ()

instance emptyElaborated : ElaboratedCircuit (F P) I unit emptyMain := by
  elaborate_circuit

theorem empty_soundness : GeneralFormalCircuit.Soundness (Input := I) (Output := unit)
    (F P) emptyMain (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [emptyMain]

theorem empty_completeness : GeneralFormalCircuit.Completeness (Input := I) (Output := unit)
    (F P) emptyMain (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [emptyMain]

def empty : Checked I := ⟨{
  main := emptyMain
  Spec := fun _ _ _ => True
  soundness := empty_soundness
  completeness := empty_completeness }, fun _ _ => trivial⟩

def bothMain (a b : Checked I) (i : Var I (F P)) : Circuit (F P) Unit := do
  a.circuit i
  b.circuit i

instance bothElaborated (a b : Checked I) :
    ElaboratedCircuit (F P) I unit (bothMain a b) := by
  elaborate_circuit

theorem both_soundness (a b : Checked I) :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P) (bothMain a b)
      (fun _ _ => True) (fun i _ d => a.circuit.Spec i () d ∧ b.circuit.Spec i () d) := by
  circuit_proof_start [bothMain, a.assumptions, b.assumptions]
  exact h_holds

theorem both_completeness (a b : Checked I) :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P) (bothMain a b)
      (fun i d hint => a.circuit.ProverAssumptions i d hint ∧
        b.circuit.ProverAssumptions i d hint) (fun _ _ _ => True) := by
  circuit_proof_start [bothMain, a.assumptions, b.assumptions]
  exact h_assumptions

def both (a b : Checked I) : Checked I := ⟨{
  main := bothMain a b
  channelsWithRequirements := a.circuit.channelsWithRequirements ++ b.circuit.channelsWithRequirements
  Spec := fun i _ d => a.circuit.Spec i () d ∧ b.circuit.Spec i () d
  ProverAssumptions := fun i d hint => a.circuit.ProverAssumptions i d hint ∧
    b.circuit.ProverAssumptions i d hint
  soundness := both_soundness a b
  completeness := both_completeness a b }, fun _ _ => trivial⟩

def sequence : List (Checked I) → Checked I
  | [] => empty
  | a :: rest => both a (sequence rest)

theorem sequence_spec (checks : List (Checked I)) (i : I (F P)) (d : ProverData (F P)) :
    (sequence checks).circuit.Spec i () d ↔ ∀ a ∈ checks, a.circuit.Spec i () d := by
  induction checks with
  | nil => simp [sequence, empty]
  | cons a rest ih => simp [sequence, both, ih]

def projectMain (a : Checked J) (pack : Var I (F P) → Var J (F P))
    (i : Var I (F P)) : Circuit (F P) Unit := a.circuit (pack i)

instance projectElaborated (a : Checked J) (pack : Var I (F P) → Var J (F P)) :
    ElaboratedCircuit (F P) I unit (projectMain a pack) := by
  elaborate_circuit

variable (packVars : Var I (F P) → Var J (F P)) (packValues : I (F P) → J (F P))
variable (pack_eval : ∀ (env : Environment (F P)) i,
  eval env (packVars i) = packValues (eval env i))

include pack_eval in
theorem project_soundness (a : Checked J) :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P) (projectMain a packVars)
      (fun _ _ => True) (fun i _ d => a.circuit.Spec (packValues i) () d) := by
  circuit_proof_start [projectMain, a.assumptions]
  simpa only [pack_eval, h_input] using h_holds

include pack_eval in
theorem project_completeness (a : Checked J) :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P) (projectMain a packVars)
      (fun i d hint => a.circuit.ProverAssumptions (packValues i) d hint)
      (fun _ _ _ => True) := by
  circuit_proof_start [projectMain, a.assumptions]
  simpa only [pack_eval, h_input] using h_assumptions

def project (a : Checked J) : Checked I := ⟨{
  main := projectMain a packVars
  channelsWithRequirements := a.circuit.channelsWithRequirements
  Spec := fun i _ d => a.circuit.Spec (packValues i) () d
  ProverAssumptions := fun i d hint => a.circuit.ProverAssumptions (packValues i) d hint
  soundness := project_soundness packVars packValues pack_eval a
  completeness := project_completeness packVars packValues pack_eval a }, fun _ _ => trivial⟩

end

section Projections
variable {I J : TypeMap} [ProvableType I] [ProvableType J]

theorem left_eval (env : Environment (F P)) (x : Var (ProvablePair I J) (F P)) :
    eval env x.1 = (eval env x).1 := by
  rw [CircuitType.eval_var_provablePair (M := I) (N := J) env x]

theorem right_eval (env : Environment (F P)) (x : Var (ProvablePair I J) (F P)) :
    eval env x.2 = (eval env x).2 := by
  rw [CircuitType.eval_var_provablePair (M := I) (N := J) env x]

def left (a : Checked I) : Checked (ProvablePair I J) :=
  project Prod.fst Prod.fst left_eval a

def right (a : Checked J) : Checked (ProvablePair I J) :=
  project Prod.snd Prod.snd right_eval a

def indexAt {n : Nat} (k : Fin n) (a : Checked I) : Checked (ProvableVector I n) :=
  project (fun xs => xs[k.val]) (fun xs => xs[k.val])
    (fun env xs => getElem_eval_vector env xs k.val k.isLt) a

end Projections
end FlashVerify.Lane.Prox.RecordFront
