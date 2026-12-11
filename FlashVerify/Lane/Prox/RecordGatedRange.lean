import FlashVerify.Lane.Prox.RecordShapeNat

/-! An index bound asserted only for an active row summand.  Bit
decomposition is checked even when the summand is inactive. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure GatedRangeInput (F : Type) where
  enabled : F
  index : F
  bits : F
deriving ProvableStruct

def gatedRangeMain (i : Var GatedRangeInput (F P)) : Circuit (F P) Unit := do
  let bits ← Gadgets.toBits 32 (record_pow_lt 32 (by omega)) i.index
  let mask ← prefixCircuit 32 (by norm_num [P, Code.pGold_eq]) i.bits
  Circuit.forEach (bits.zip mask) fun v => i.enabled * (v.1 * (1 - v.2)) === 0

instance gatedRangeElaborated : ElaboratedCircuit (F P) GatedRangeInput unit gatedRangeMain := by
  elaborate_circuit

theorem gatedRange_soundness :
    GeneralFormalCircuit.Soundness (Input := GatedRangeInput) (Output := unit)
      (F P) gatedRangeMain (fun _ _ => True)
      (fun i _ _ => i.index.val < 2 ^ 32 ∧ (i.enabled = 1 → i.index.val < 2 ^ i.bits.val)) := by
  circuit_proof_start [gatedRangeMain, Gadgets.toBits, prefixCircuit]
  obtain ⟨he, ha, hb⟩ := h_input
  obtain ⟨hbits, hm, hz⟩ := h_holds
  refine ⟨hbits.1, ?_⟩
  intro hen
  apply variableRange_value input_index input_bits hbits.1
  intro k hk
  have h := hz k
  have hmask := hm k
  simp only [Fin.getElem_fin, Vector.getElem_zip, eval_vector, Vector.getElem_map,
    Vector.getElem_mapRange, Vector.getElem_mapIdx, circuit_norm, hen, one_mul] at h hmask
  rw [hmask, if_neg (by omega), sub_zero, mul_one] at h
  have hbit := congrArg (fun v : Vector (F P) 32 => v[k]) hbits.2
  simpa only [Vector.getElem_map, Vector.getElem_mapRange, Fin.getElem_fin,
    circuit_norm, h] using hbit.symm

theorem gatedRange_completeness :
    GeneralFormalCircuit.Completeness (Input := GatedRangeInput) (Output := unit)
      (F P) gatedRangeMain
      (fun i _ _ => i.index.val < 2 ^ 32 ∧ IsBool i.enabled ∧
        (i.enabled = 1 → i.index.val < 2 ^ i.bits.val)) (fun _ _ _ => True) := by
  circuit_proof_start [gatedRangeMain, Gadgets.toBits, prefixCircuit]
  obtain ⟨he, ha, hb⟩ := h_input
  obtain ⟨hbound, hen, hrange⟩ := h_assumptions
  obtain ⟨hbits, hm⟩ := h_env
  refine ⟨hbound, ?_⟩
  intro k
  have hbit := congrArg (fun v : Vector (F P) 32 => v[k]) (hbits hbound).2
  have hmask := hm k
  simp only [Fin.getElem_fin, Vector.getElem_zip, Vector.getElem_map, Vector.getElem_mapRange,
    Vector.getElem_mapIdx, circuit_norm] at hbit hmask ⊢
  rw [hbit, hmask]
  rcases hen with hen | hen
  · simp [hen]
  · by_cases hk : k.val < input_bits.val
    · simp [hk]
    · have hlt : input_index.val < 2 ^ k.val :=
        lt_of_lt_of_le (hrange hen) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hk, Utils.Bits.getElem_fieldToBits, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt hlt]

def gatedRange : GeneralFormalCircuit (F P) GatedRangeInput unit where
  main := gatedRangeMain
  Spec i _ _ := i.index.val < 2 ^ 32 ∧ (i.enabled = 1 → i.index.val < 2 ^ i.bits.val)
  ProverAssumptions i _ _ := i.index.val < 2 ^ 32 ∧ IsBool i.enabled ∧
    (i.enabled = 1 → i.index.val < 2 ^ i.bits.val)
  soundness := gatedRange_soundness
  completeness := gatedRange_completeness
end FlashVerify.Lane.Prox.Record
