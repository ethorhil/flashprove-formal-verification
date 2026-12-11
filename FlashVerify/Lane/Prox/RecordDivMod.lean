import FlashVerify.Lane.Prox.RecordNat

/-! # Natural division for run placement

Four 32-bit bounds prevent field wrap in q*d+r: its maximum is P-1 for
Goldilocks. Remainder < divisor is computed, so no division equality is a
caller assumption. This is a component for the run placement check.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure NatDivOutput (F : Type) where
  q : F
  r : F
deriving ProvableStruct

theorem small_mul_add_lt (q d r : Nat)
    (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) (hr : r < 2 ^ 32) : q * d + r < P := by
  calc
    q * d + r ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 1) :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ < P := by norm_num [P, Code.pGold_eq]

def natDivSmall (i : NatCompare (F P)) : Prop :=
  i.a.val < 2 ^ 32 ∧ 0 < i.b.val ∧ i.b.val < 2 ^ 32

def natDivSpec (i : NatCompare (F P)) (o : NatDivOutput (F P)) : Prop :=
  natDivSmall i ∧ o.q.val = i.a.val / i.b.val ∧ o.r.val = i.a.val % i.b.val

theorem natDiv_value (a d q r : F P)
    (ha : a.val < 2 ^ 32) (hd : d.val < 2 ^ 32)
    (hq : q.val < 2 ^ 32) (hr : r.val < 2 ^ 32)
    (he : a = q * d + r) (hlt : r.val < d.val) : natDivSpec ⟨a, d⟩ ⟨q, r⟩ := by
  have he' : a = ((q.val * d.val + r.val : Nat) : F P) := by
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using he
  have hN := congrArg ZMod.val he'
  rw [ZMod.val_natCast_of_lt (small_mul_add_lt _ _ _ hq hd hr)] at hN
  change (a.val < 2 ^ 32 ∧ 0 < d.val ∧ d.val < 2 ^ 32) ∧
    q.val = a.val / d.val ∧ r.val = a.val % d.val
  refine ⟨⟨ha, by omega, hd⟩, ?_, ?_⟩
  · symm
    apply Nat.div_eq_of_lt_le <;> nlinarith
  · rw [hN]
    simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

def natDivMain (i : Var NatCompare (F P)) : Circuit (F P) (Var NatDivOutput (F P)) := do
  let q : Expression (F P) ← witness ((i.a.val / i.b.val).toField : field (Witgen.FExpr (F P)))
  let r : Expression (F P) ← witness ((i.a.val % i.b.val).toField : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.a
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.b
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) q
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) r
  i.a === q * i.b + r
  let below ← natLT ⟨r, i.b⟩
  below === 1
  return ⟨q, r⟩

instance natDivElaborated : ElaboratedCircuit (F P) NatCompare NatDivOutput natDivMain := by
  elaborate_circuit

theorem natDiv_soundness :
    GeneralFormalCircuit.Soundness (Input := NatCompare) (Output := NatDivOutput) (F P)
      natDivMain (fun _ _ => True) (fun i o _ => natDivSpec i o) := by
  circuit_proof_start [natDivMain, Gadgets.ToBits.rangeCheck, natLT]
  obtain ⟨ha, hd, hq, hr, he, hlt, hone⟩ := h_holds
  have hrd : (env.get (i₀ + 1)).val < input_b.val := by
    by_contra hnot
    have hz := hlt.2
    simp only [hnot, if_false] at hz
    rw [hone] at hz
    exact one_ne_zero hz
  exact natDiv_value _ _ _ _ ha hd hq hr he hrd

theorem natDiv_completeness :
    GeneralFormalCircuit.Completeness (Input := NatCompare) (Output := NatDivOutput) (F P)
      natDivMain (fun i _ _ => natDivSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [natDivMain, Gadgets.ToBits.rangeCheck, natLT]
  change input_a.val < 2 ^ 32 ∧ 0 < input_b.val ∧ input_b.val < 2 ^ 32 at h_assumptions
  obtain ⟨ha, hd0, hd⟩ := h_assumptions
  have ha64 : input_a.val % 2 ^ 64 = input_a.val := Nat.mod_eq_of_lt (by omega)
  have hd64 : input_b.val % 2 ^ 64 = input_b.val := Nat.mod_eq_of_lt (by omega)
  rw [ha64, hd64] at h_env
  obtain ⟨hqeq, hreq, hlt⟩ := h_env
  have hqn : input_a.val / input_b.val < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have hrn : input_a.val % input_b.val < 2 ^ 32 :=
    lt_trans (Nat.mod_lt _ hd0) hd
  have hq : (env.get i₀).val = input_a.val / input_b.val := by
    rw [hqeq, ZMod.val_natCast_of_lt (lt_trans hqn (record_pow_lt 32 (by omega)))]
  have hr : (env.get (i₀ + 1)).val = input_a.val % input_b.val := by
    rw [hreq, ZMod.val_natCast_of_lt (lt_trans hrn (record_pow_lt 32 (by omega)))]
  have hr32 : (env.get (i₀ + 1)).val < 2 ^ 32 := by rw [hr]; exact hrn
  have hq32 : (env.get i₀).val < 2 ^ 32 := by rw [hq]; exact hqn
  have hrd : (env.get (i₀ + 1)).val < input_b.val := by rw [hr]; exact Nat.mod_lt _ hd0
  have hN := congrArg (fun x : Nat => (x : F P)) (Nat.mod_add_div input_a.val input_b.val)
  have he : input_a = env.get i₀ * input_b + env.get (i₀ + 1) := by
    rw [hqeq, hreq]
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, add_comm, mul_comm] using hN.symm
  have hlt' := hlt ⟨hr32, hd⟩
  refine ⟨ha, hd, hq32, hr32, he, ⟨hr32, hd⟩, ?_⟩
  simpa only [natLTSpec, hrd, if_true] using hlt'.2

def natDiv : GeneralFormalCircuit (F P) NatCompare NatDivOutput where
  main := natDivMain
  Assumptions _ _ := True
  Spec i o _ := natDivSpec i o
  ProverAssumptions i _ _ := natDivSmall i
  soundness := natDiv_soundness
  completeness := natDiv_completeness

end FlashVerify.Lane.Prox.Record
