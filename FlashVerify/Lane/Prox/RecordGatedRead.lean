import FlashVerify.Lane.Prox.RecordRead

/-! Presence-checked record reads for active summands. Missing inactive
records are read as zero; an active read must establish its own presence. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev GatedReadInput (n : Nat) (I : TypeMap) := ProvablePair field (RecordReadInput n I)

section
variable {I : TypeMap} [ProvableType I]

def gatedRecordMain (n : Nat) (hn : n ≤ P)
    (i : Var (GatedReadInput n I) (F P)) : Circuit (F P) (Var I (F P)) := do
  let present ← scalarRead n hn ⟨i.2.1, i.2.2.1, Vector.replicate n 1⟩
  i.1 * (present - 1) === 0
  recordRead n hn i.2

instance gatedRecordElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (GatedReadInput n I) I (gatedRecordMain n hn) := by
  elaborate_circuit

def gatedRecordSpec {n : Nat} (i : GatedReadInput n I (F P)) (o : I (F P)) : Prop :=
  recordReadSpec i.2 o ∧ (i.1 = 1 → recordAtSpec i.2 o)

theorem gatedRecord_soundness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (Input := GatedReadInput n I) (Output := I)
      (F P) (gatedRecordMain n hn) (fun _ _ => True) (fun i o _ => gatedRecordSpec i o) := by
  circuit_proof_start [gatedRecordMain, scalarRead, recordRead]
  have he := congrArg Prod.fst h_input
  have hc := congrArg (fun i => i.2.1) h_input
  have hi := congrArg (fun i => i.2.2.1) h_input
  have hd := congrArg (fun i => i.2.2.2) h_input
  dsimp only at he hc hi hd
  simp only [Vector.map_replicate, circuit_norm, he, hc, hi, hd] at h_holds
  obtain ⟨hread, hgate, hr⟩ := h_holds
  refine ⟨hr, ?_⟩
  intro hen
  rw [hen, one_mul, sub_eq_zero] at hgate
  have hb := prefix_ones_present input.2.1 input.2.2.1 (hread.symm.trans hgate)
  exact ⟨hb.2, hb.1, recordReadSpec_get input.2 _ hr hb.1 hb.2⟩

theorem gatedRecord_completeness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (Input := GatedReadInput n I) (Output := I)
      (F P) (gatedRecordMain n hn)
      (fun i _ _ => IsBool i.1 ∧
        (i.1 = 1 → i.2.2.1.val < i.2.1.val ∧ i.2.2.1.val < n)) (fun _ _ _ => True) := by
  circuit_proof_start [gatedRecordMain, scalarRead, recordRead]
  have he := congrArg Prod.fst h_input
  have hc := congrArg (fun i => i.2.1) h_input
  have hi := congrArg (fun i => i.2.2.1) h_input
  dsimp only at he hc hi
  simp only [Vector.map_replicate, circuit_norm, he, hc, hi] at h_env
  rw [h_env.1]
  simp only [he]
  rcases h_assumptions.1 with hz | hone
  · simp [hz]
  · obtain ⟨hc, hn⟩ := h_assumptions.2 hone
    simp [hone, Vector.toList_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_take, hc, hn]

def gatedRecord (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (GatedReadInput n I) I where
  main := gatedRecordMain n hn
  Spec i o _ := gatedRecordSpec i o
  ProverAssumptions i _ _ := IsBool i.1 ∧
    (i.1 = 1 → i.2.2.1.val < i.2.1.val ∧ i.2.2.1.val < n)
  soundness := gatedRecord_soundness n hn
  completeness := gatedRecord_completeness n hn

end
end FlashVerify.Lane.Prox.Record
