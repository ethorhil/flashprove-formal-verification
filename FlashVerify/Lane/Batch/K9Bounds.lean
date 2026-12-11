import FlashVerify.Transcript.Positions

/-! K9's unsigned comparisons. Both operands are field cells; range checks on the left operand
and the difference exclude modular wrap. Completeness is restricted to 32-bit right operands.
No upstream honest-direction lemmas are imported. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Bounds

open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)

structure Input (F : Type) where
  a : F
  b : F
deriving ProvableStruct

def bump (strict : Bool) : ℕ := if strict then 1 else 0

def Spec (strict : Bool) (x : Input (F P)) : Prop :=
  x.a.val < 2 ^ 32 ∧ x.a.val + bump strict ≤ x.b.val

def main (strict : Bool) (x : Var Input (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness (Witgen.FExpr.expr
    (x.b - x.a - Expression.const (bump strict : F P)) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) d
  assertZero (x.b - x.a - Expression.const (bump strict : F P) - d)

instance elaborated (strict : Bool) : ElaboratedCircuit (F P) Input unit (main strict) := by
  elaborate_circuit

theorem math (strict : Bool) {a b d : F P} (ha : a.val < 2 ^ 32)
    (hd : d.val < 2 ^ 32) (h : b - a - (bump strict : F P) - d = 0) :
    a.val + bump strict ≤ b.val := by
  have hb : bump strict ≤ 1 := by cases strict <;> decide
  have e : b = ((a.val + bump strict + d.val : ℕ) : F P) := by
    have : b = a + (bump strict : F P) + d := by linear_combination h
    rw [this]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem difference_small (strict : Bool) {a b : F P}
    (hab : a.val + bump strict ≤ b.val) (hb : b.val < 2 ^ 32) :
    (b - a - (bump strict : F P)).val < 2 ^ 32 := by
  have hP := P_eq
  have e : b - a - (bump strict : F P) = ((b.val - a.val - bump strict : ℕ) : F P) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [ZMod.natCast_val, ZMod.cast_id']
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  cases strict <;> simp only [bump, Bool.false_eq_true, ↓reduceIte] at hab ⊢
  · omega
  · omega

theorem soundness (strict : Bool) :
    GeneralFormalCircuit.Soundness (Input := Input) (Output := unit) (F P) (main strict)
      (fun _ _ => True) (fun x _ _ => Spec strict x) := by
  circuit_proof_start [main, Spec, Gadgets.ToBits.rangeCheck]
  obtain ⟨ha, hd, h⟩ := h_holds
  exact ⟨ha, math strict ha hd h⟩

theorem completeness (strict : Bool) :
    GeneralFormalCircuit.Completeness (Input := Input) (Output := unit) (F P) (main strict)
      (fun x _ _ => Spec strict x ∧ x.b.val < 2 ^ 32)
      (fun x _ _ => Spec strict x) := by
  circuit_proof_start [main, Spec, Gadgets.ToBits.rangeCheck]
  obtain ⟨⟨ha, hab⟩, hb⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨ha, difference_small strict hab (by omega), by ring⟩, ha, hab⟩

def circuit (strict : Bool) : GeneralFormalCircuit (F P) Input unit where
  main := main strict
  elaborated := elaborated strict
  Spec x _ _ := Spec strict x
  ProverAssumptions x _ _ := Spec strict x ∧ x.b.val < 2 ^ 32
  ProverSpec x _ _ := Spec strict x
  soundness := soundness strict
  completeness := completeness strict

theorem localLength (strict : Bool) (x : Var Input (F P)) :
    (circuit strict).localLength x = 65 := by
  simp [circuit, main, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]

theorem sub_val {a b : F P} (h : a.val ≤ b.val) : (b - a).val = b.val - a.val := by
  have e : b - a = ((b.val - a.val : ℕ) : F P) := by
    rw [Nat.cast_sub h]
    simp [ZMod.natCast_val, ZMod.cast_id']
  rw [e, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) b.val_lt)]

end FlashVerify.Lane.Batch.K9Bounds
