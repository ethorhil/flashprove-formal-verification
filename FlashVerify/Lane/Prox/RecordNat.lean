import FlashVerify.Field.E3
import Clean.Gadgets.Bits

/-! # Bounded natural metadata comparisons for PX-R

Both operand bounds are checked by the circuit. The stronger bound in the
prover assumptions is for completeness only; soundness assumes nothing.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

instance recordPrimeGT2 : Fact (P > 2) := ⟨by norm_num [P, Code.pGold_eq]⟩

theorem record_pow_lt (n : Nat) (hn : n ≤ 63) : 2 ^ n < P := by
  have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hn
  have hp : 2 ^ 63 < P := by norm_num [P, Code.pGold_eq]
  omega

structure NatCompare (F : Type) where
  a : F
  b : F
deriving ProvableStruct

def natLTMain (i : Var NatCompare (F P)) : Circuit (F P) (Expression (F P)) := do
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.a
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.b
  let bits ← Gadgets.ToBits.toBits 33 (record_pow_lt 33 (by omega))
    (i.a + Expression.const ((2 ^ 32 : Nat) : F P) - i.b)
  return (1 : Expression (F P)) - bits[32]

instance natLTElaborated : ElaboratedCircuit (F P) NatCompare field natLTMain := by
  elaborate_circuit

def natSmall (i : NatCompare (F P)) : Prop := i.a.val < 2 ^ 32 ∧ i.b.val < 2 ^ 32

def natLTSpec (i : NatCompare (F P)) (o : F P) : Prop :=
  natSmall i ∧ o = if i.a.val < i.b.val then 1 else 0

theorem compare_difference (a b : F P) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (a + ((2 ^ 32 : Nat) : F P) - b).val = a.val + 2 ^ 32 - b.val := by
  have hba : b.val ≤ a.val + 2 ^ 32 := by omega
  have hP := record_pow_lt 33 (by omega)
  have hn : a.val + 2 ^ 32 - b.val < P := by omega
  have he : a + ((2 ^ 32 : Nat) : F P) - b = ((a.val + 2 ^ 32 - b.val : Nat) : F P) := by
    rw [Nat.cast_sub hba, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast_of_lt hn]

theorem compare_top_bit (a b : F P) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    1 - (Utils.Bits.fieldToBits 33 (a + ((2 ^ 32 : Nat) : F P) - b))[32] =
      if a.val < b.val then 1 else 0 := by
  rw [Utils.Bits.getElem_fieldToBits]
  simp only [Nat.shiftRight_eq_div_pow, compare_difference a b ha hb]
  by_cases hab : a.val < b.val
  · have hd : (a.val + 2 ^ 32 - b.val) / 2 ^ 32 = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hd]
    simp [hab]
  · have hd : (a.val + 2 ^ 32 - b.val) / 2 ^ 32 = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hd]
    simp [hab]

/-- Keep the bit vector abstract when taking its last coordinate. Expanding a
subcircuit's witness output before congrArg needlessly unfolds its elaboration. -/
theorem compare_bits_value (bits : Vector (F P) 33)
    (a b : F P) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32)
    (hbits : bits =
      Utils.Bits.fieldToBits 33 (a + ((2 ^ 32 : Nat) : F P) - b)) :
    (1 : F P) - bits[(32 : Nat)] = if a.val < b.val then 1 else 0 := by
  rw [hbits]
  exact compare_top_bit a b ha hb

theorem natLT_soundness :
    GeneralFormalCircuit.Soundness (Input := NatCompare) (Output := field) (F P)
      natLTMain (fun _ _ => True) (fun i o _ => natLTSpec i o) := by
  circuit_proof_start [natLTMain, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits]
  obtain ⟨ha, hb, hd⟩ := h_holds
  refine ⟨⟨ha, hb⟩, ?_⟩
  have hs := compare_bits_value _ input_a input_b ha hb hd.2
  simpa only [Vector.getElem_map, Vector.getElem_mapRange, Fin.getElem_fin,
    Expression.eval] using hs

theorem natLT_completeness :
    GeneralFormalCircuit.Completeness (Input := NatCompare) (Output := field) (F P)
      natLTMain (fun i _ _ => natSmall i) (fun i o _ => natLTSpec i o) := by
  circuit_proof_start [natLTMain, Gadgets.ToBits.rangeCheck, Gadgets.ToBits.toBits]
  obtain ⟨ha, hb⟩ := h_assumptions
  have hdiff : (input_a + ((2 ^ 32 : Nat) : F P) - input_b).val < 2 ^ 33 := by
    rw [compare_difference _ _ ha hb]
    omega
  refine ⟨⟨ha, hb, hdiff⟩, ⟨⟨ha, hb⟩, ?_⟩⟩
  have hbits := h_env hdiff
  have hs := compare_bits_value _ input_a input_b ha hb hbits.2
  simpa only [Vector.getElem_map, Vector.getElem_mapRange, Fin.getElem_fin,
    Expression.eval] using hs

def natLT : GeneralFormalCircuit (F P) NatCompare field where
  main := natLTMain
  Assumptions _ _ := True
  Spec i o _ := natLTSpec i o
  ProverAssumptions i _ _ := natSmall i
  ProverSpec i o _ := natLTSpec i o
  soundness := natLT_soundness
  completeness := natLT_completeness

end FlashVerify.Lane.Prox.Record
