import FlashVerify.Lane.Prox.RecordLock

/-! The final four-step composition is proved before the concrete carried
state is substituted. No coefficient circuit or state representation is
unfolded in the composition proof. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

section
variable {C R G M : TypeMap}
variable [ProvableStruct C] [ProvableStruct R] [ProvableStruct G] [ProvableStruct M]
variable (S : GeneralFormalCircuit (F P) (ProvablePair C R) unit)
variable (T : GeneralFormalCircuit (F P) R unit)
variable (U : GeneralFormalCircuit (F P) C G)
variable (V : GeneralFormalCircuit (F P) M unit)
variable (packVars : Var C (F P) → Var G (F P) → Var R (F P) → Var M (F P))
variable (packValues : C (F P) → G (F P) → R (F P) → M (F P))
variable (pack_eval : ∀ (env : Environment (F P)) c g r,
  ProvableStruct.eval env (packVars c g r) =
    packValues (ProvableStruct.eval env c) (ProvableStruct.eval env g) (ProvableStruct.eval env r))
variable (hS : ∀ i d, S.Assumptions i d) (hT : ∀ i d, T.Assumptions i d)
variable (hU : ∀ i d, U.Assumptions i d) (hV : ∀ i d, V.Assumptions i d)
variable [vConst : Circuit.ConstantLength (fun x : Var M (F P) => V x)]

def assemblyMain (i : Var (ProvablePair C R) (F P)) : Circuit (F P) Unit := do
  S i
  T i.2
  let group ← U i.1
  Circuit.forEach (Vector.replicate 1 (packVars i.1 group i.2)) (fun x => V x) vConst

instance assemblyElaborated : ElaboratedCircuit (F P) (ProvablePair C R) unit
    (assemblyMain S T U V packVars) := by
  elaborate_circuit

def assemblySpec (i : ProvablePair C R (F P)) (d : ProverData (F P)) : Prop :=
  ∃ group, S.Spec i () d ∧ T.Spec i.2 () d ∧ U.Spec i.1 group d ∧
    V.Spec (packValues i.1 group i.2) () d

include pack_eval hS hT hU hV in
theorem assembly_soundness :
    GeneralFormalCircuit.Soundness (Input := ProvablePair C R) (Output := unit) (F P)
      (assemblyMain S T U V packVars) (fun _ _ => True)
      (fun i _ d => assemblySpec S T U V packValues i d) := by
  circuit_proof_start [assemblyMain, hS, hT, hU, hV, pack_eval, Vector.getElem_replicate]
  have hc := congrArg Prod.fst h_input
  have hr := congrArg Prod.snd h_input
  dsimp only at hc hr
  simp only [hc, hr] at h_holds ⊢
  obtain ⟨hs, ht, hu, hv⟩ := h_holds
  exact ⟨_, hs, ht, hu, hv⟩

def assemblyHonest (i : ProvablePair C R (F P)) (d : ProverData (F P))
    (hint : ProverHint (F P)) : Prop :=
  S.ProverAssumptions i d hint ∧ T.ProverAssumptions i.2 d hint ∧
  U.ProverAssumptions i.1 d hint ∧
  (∀ group, U.Spec i.1 group d → V.ProverAssumptions (packValues i.1 group i.2) d hint)

include pack_eval hS hT hU hV in
theorem assembly_completeness :
    GeneralFormalCircuit.Completeness (Input := ProvablePair C R) (Output := unit) (F P)
      (assemblyMain S T U V packVars)
      (assemblyHonest S T U V packValues) (fun _ _ _ => True) := by
  circuit_proof_start [assemblyMain, hS, hT, hU, hV, pack_eval, Vector.getElem_replicate]
  have hc := congrArg Prod.fst h_input
  have hr := congrArg Prod.snd h_input
  dsimp only at hc hr
  simp only [hc, hr] at h_env ⊢
  obtain ⟨hs, ht, hu, hv⟩ := h_assumptions
  obtain ⟨_, _, hgroup, _⟩ := h_env
  exact ⟨hs, ht, hu, hv _ (hgroup hu).1⟩

end
end FlashVerify.Lane.Prox.Record
