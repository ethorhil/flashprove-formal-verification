import FlashVerify.Lane.Prox.RecordLock

/-! Small composition boundaries for record-shape checks. Proofs are checked
before concrete context/row structures are substituted. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section Project
variable {I J O : TypeMap} [ProvableType I] [ProvableType J] [ProvableType O]
variable (C : GeneralFormalCircuit (F P) J O)
variable (pv : Var I (F P) → Var J (F P)) (pa : I (F P) → J (F P))
variable (pe : ∀ (env : Environment (F P)) i,
  eval env (pv i) = pa (eval env i))
variable (ha : ∀ i d, C.Assumptions i d)

def projectMain (i : Var I (F P)) : Circuit (F P) (Var O (F P)) := C (pv i)

instance projectElaborated : ElaboratedCircuit (F P) I O (projectMain C pv) := by
  elaborate_circuit

include pe ha in
theorem project_soundness :
    GeneralFormalCircuit.Soundness (Input := I) (Output := O) (F P) (projectMain C pv)
      (fun _ _ => True) (fun i o d => C.Spec (pa i) o d) := by
  circuit_proof_start [projectMain, pe, ha]
  simpa only [h_input] using h_holds

include pe ha in
theorem project_completeness :
    GeneralFormalCircuit.Completeness (Input := I) (Output := O) (F P) (projectMain C pv)
      (fun i d hint => C.ProverAssumptions (pa i) d hint) (fun _ _ _ => True) := by
  circuit_proof_start [projectMain, pe, ha]
  simpa only [h_input] using h_assumptions

def project : GeneralFormalCircuit (F P) I O where
  main := projectMain C pv
  channelsWithRequirements := C.channelsWithRequirements
  Spec i o d := C.Spec (pa i) o d
  ProverAssumptions i d hint := C.ProverAssumptions (pa i) d hint
  soundness := project_soundness C pv pa pe ha
  completeness := project_completeness C pv pa pe ha
end Project

section Discard
variable {I O : TypeMap} [ProvableType I] [ProvableType O]
variable (C : GeneralFormalCircuit (F P) I O) (ha : ∀ i d, C.Assumptions i d)

def discardMain (i : Var I (F P)) : Circuit (F P) Unit := do
  let _ ← C i
  return ()

instance discardElaborated : ElaboratedCircuit (F P) I unit (discardMain C) := by
  elaborate_circuit

include ha in
theorem discard_soundness :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P) (discardMain C)
      (fun _ _ => True) (fun i _ d => ∃ o, C.Spec i o d) := by
  circuit_proof_start [discardMain, ha]
  exact ⟨_, h_holds⟩

include ha in
theorem discard_completeness :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P) (discardMain C)
      C.ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start [discardMain, ha]
  simpa only [h_input] using h_assumptions

def discard : GeneralFormalCircuit (F P) I unit where
  main := discardMain C
  channelsWithRequirements := C.channelsWithRequirements
  Spec i _ d := ∃ o, C.Spec i o d
  ProverAssumptions := C.ProverAssumptions
  soundness := discard_soundness C ha
  completeness := discard_completeness C ha
end Discard

section Both
variable {I : TypeMap} [ProvableType I]
variable (A B : GeneralFormalCircuit (F P) I unit)
variable (ha : ∀ i d, A.Assumptions i d) (hb : ∀ i d, B.Assumptions i d)

def bothMain (i : Var I (F P)) : Circuit (F P) Unit := do
  A i
  B i

instance bothElaborated : ElaboratedCircuit (F P) I unit (bothMain A B) := by
  elaborate_circuit

include ha hb in
theorem both_soundness :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P) (bothMain A B)
      (fun _ _ => True) (fun i _ d => A.Spec i () d ∧ B.Spec i () d) := by
  circuit_proof_start [bothMain, ha, hb]
  simpa only [h_input] using h_holds

include ha hb in
theorem both_completeness :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P) (bothMain A B)
      (fun i d hint => A.ProverAssumptions i d hint ∧ B.ProverAssumptions i d hint)
      (fun _ _ _ => True) := by
  circuit_proof_start [bothMain, ha, hb]
  simpa only [h_input] using h_assumptions

def both : GeneralFormalCircuit (F P) I unit where
  main := bothMain A B
  channelsWithRequirements := A.channelsWithRequirements ++ B.channelsWithRequirements
  Spec i _ d := A.Spec i () d ∧ B.Spec i () d
  ProverAssumptions i d hint := A.ProverAssumptions i d hint ∧ B.ProverAssumptions i d hint
  soundness := both_soundness A B ha hb
  completeness := both_completeness A B ha hb
end Both

section Dependent
variable {I O : TypeMap} [ProvableType I] [ProvableType O]
variable (A : GeneralFormalCircuit (F P) I O)
variable (B : GeneralFormalCircuit (F P) (ProvablePair I O) unit)
variable (ha : ∀ i d, A.Assumptions i d) (hb : ∀ i d, B.Assumptions i d)
variable [bc : Circuit.ConstantLength (fun i : Var (ProvablePair I O) (F P) => B i)]

def withResultMain (i : Var I (F P)) : Circuit (F P) Unit := do
  let o ← A i
  Circuit.forEach (Vector.replicate 1 (i, o)) (fun x => B x) bc

instance withResultElaborated : ElaboratedCircuit (F P) I unit (withResultMain A B) := by
  elaborate_circuit

def withResultSpec (i : I (F P)) (d : ProverData (F P)) : Prop :=
  ∃ o, A.Spec i o d ∧ B.Spec (i, o) () d

def withResultHonest (i : I (F P)) (d : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  A.ProverAssumptions i d hint ∧ (∀ o, A.Spec i o d → B.ProverAssumptions (i, o) d hint)

include ha hb in
theorem withResult_soundness :
    GeneralFormalCircuit.Soundness (Input := I) (Output := unit) (F P) (withResultMain A B)
      (fun _ _ => True) (fun i _ d => withResultSpec A B i d) := by
  circuit_proof_start [withResultMain, ha, hb, Vector.getElem_replicate, eval_pair]
  try simp only [h_input] at h_holds
  exact ⟨_, h_holds.1, h_holds.2⟩

include ha hb in
theorem withResult_completeness :
    GeneralFormalCircuit.Completeness (Input := I) (Output := unit) (F P) (withResultMain A B)
      (withResultHonest A B) (fun _ _ _ => True) := by
  circuit_proof_start [withResultMain, ha, hb, Vector.getElem_replicate, eval_pair]
  try simp only [h_input] at h_env ⊢
  exact ⟨h_assumptions.1, h_assumptions.2 _ (h_env.1 h_assumptions.1).1⟩

def withResult : GeneralFormalCircuit (F P) I unit where
  main := withResultMain A B
  channelsWithRequirements := A.channelsWithRequirements ++ B.channelsWithRequirements
  requirementsChannelsLawful := by
    intro i offset
    simp only [withResultMain, circuit_norm]
    simp
  Spec i _ d := withResultSpec A B i d
  ProverAssumptions := withResultHonest A B
  soundness := withResult_soundness A B ha hb
  completeness := withResult_completeness A B ha hb
end Dependent

end FlashVerify.Lane.Prox.Record
