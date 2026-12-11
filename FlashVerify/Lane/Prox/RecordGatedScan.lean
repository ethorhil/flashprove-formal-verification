import FlashVerify.Lane.Prox.RecordCompose
import FlashVerify.Lane.Prox.RecordSelect

namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure GatedScanInput (n : Nat) (S E : TypeMap) (F : Type) where
  count : F
  state : S F
  entries : Vector (E F) n
deriving ProvableStruct

theorem gatedScanInput_eval {n : Nat} {S E : TypeMap} [ProvableType S] [ProvableType E]
    (env : Environment (F P)) (count : Expression (F P)) (state : Var S (F P))
    (entries : Vector (Var E (F P)) n) :
    ProvableStruct.eval env (⟨count, state, entries⟩ : GatedScanInput n S E (Expression (F P))) =
      (⟨env count, eval env state, eval env entries⟩ : GatedScanInput n S E (F P)) := by
  simp only [circuit_norm]

section
variable {S E I : TypeMap} [ProvableType S] [ProvableType E] [ProvableType I]
variable (C : GeneralFormalCircuit (F P) I unit)
variable (packVars : Expression (F P) → Var S (F P) → Var E (F P) → Var I (F P))
variable (packValues : F P → S (F P) → E (F P) → I (F P))
variable (pack_eval : ∀ (env : Environment (F P)) en state entry,
  eval env (packVars en state entry) =
    packValues (env en) (eval env state) (eval env entry))
variable (ha : ∀ i d, C.Assumptions i d)
variable [cc : Circuit.ConstantLength (fun i : Var I (F P) => C i)]

@[implicit_reducible] def gatedScanBodyConstant (state : Var S (F P)) :
    Circuit.ConstantLength (fun x : Var (ProvablePair E field) (F P) => C (packVars x.2 state x.1)) :=
  ⟨cc.localLength, fun x k => cc.localLength_eq _ k⟩

def gatedScanMain (n : Nat) (hn : n ≤ P) (i : Var (GatedScanInput n S E) (F P)) : Circuit (F P) Unit := do
  let mask ← prefixCircuit n hn i.count
  Circuit.forEach (i.entries.zip mask) (fun x => C (packVars x.2 i.state x.1))
    (gatedScanBodyConstant C packVars i.state)

instance gatedScanElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (GatedScanInput n S E) unit (gatedScanMain C packVars n hn) := by
  elaborate_circuit

def gatedScanSpec {n : Nat} (i : GatedScanInput n S E (F P)) (d : ProverData (F P)) : Prop :=
  ∀ k : Fin n, k.val < i.count.val → C.Spec (packValues 1 i.state i.entries[k]) () d

def gatedScanHonest {n : Nat} (i : GatedScanInput n S E (F P)) (d : ProverData (F P))
    (hint : ProverHint (F P)) : Prop :=
  ∀ k : Fin n, C.ProverAssumptions
    (packValues (if k.val < i.count.val then 1 else 0) i.state i.entries[k]) d hint

include pack_eval ha in
theorem gatedScan_soundness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (Input := GatedScanInput n S E) (Output := unit) (F P)
      (gatedScanMain C packVars n hn) (fun _ _ => True)
      (fun i _ d => gatedScanSpec C packValues i d) := by
  circuit_proof_start [gatedScanMain, prefixCircuit, ha]
  obtain ⟨hc, hs, he⟩ := h_input
  obtain ⟨hm, hall⟩ := h_holds
  intro k hk
  have hmask := hm k
  have hentry := hall k
  have hread := (getElem_eval_vector env input_var_entries k.val k.isLt).trans
    (congrArg (fun xs => xs[k.val]) he)
  rw [pack_eval] at hentry
  simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hs] at hmask hentry
  rw [hmask, if_pos hk, hread] at hentry
  exact hentry

include pack_eval ha in
theorem gatedScan_completeness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (Input := GatedScanInput n S E) (Output := unit) (F P)
      (gatedScanMain C packVars n hn) (gatedScanHonest C packValues) (fun _ _ _ => True) := by
  circuit_proof_start [gatedScanMain, prefixCircuit, ha]
  obtain ⟨hc, hs, he⟩ := h_input
  intro k
  have hmask := h_env.1 k
  have hread := (getElem_eval_vector env.toEnvironment input_var_entries k.val k.isLt).trans
    (congrArg (fun xs => xs[k.val]) he)
  rw [pack_eval]
  simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hs] at hmask ⊢
  rw [hmask, hread]
  exact h_assumptions k

def gatedScan (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (GatedScanInput n S E) unit where
  main := gatedScanMain C packVars n hn
  channelsWithRequirements := (prefixCircuit n hn).channelsWithRequirements ++
    (List.replicate n C.channelsWithRequirements).flatten
  requirementsChannelsLawful := by
    intro i offset
    simp only [gatedScanMain, circuit_norm]
    simp
  Spec i _ d := gatedScanSpec C packValues i d
  ProverAssumptions := gatedScanHonest C packValues
  soundness := gatedScan_soundness C packVars packValues pack_eval ha n hn
  completeness := gatedScan_completeness C packVars packValues pack_eval ha n hn

end
end FlashVerify.Lane.Prox.Record
