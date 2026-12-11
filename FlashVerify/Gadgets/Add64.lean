import FlashVerify.Gadgets.Add8
import Clean.Types.U64
import Clean.Utils.Tactics

/-!
Byte-constrained addition of raw 64-bit words. No whole word is encoded as
one field element. The final carry is constrained even when callers discard it.
Ported from an earlier version of this gadget (CLean f3abad7): the byte step now pulls from the
`bytes` channel lookup instead of a legacy table, so the circuit is exportable.

-/
namespace FlashVerify.Add64

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]
instance : Fact (p > 512) := .mk (by linarith [p_large_enough.elim])

structure Inputs (F : Type) where
  x : U64 F
  y : U64 F
  carryIn : F
deriving ProvableStruct

structure Outputs (F : Type) where
  z : U64 F
  carryOut : F
deriving Repr, ProvableStruct

def main (input : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let o0 ← FlashVerify.Add8.main ⟨input.x.x0, input.y.x0, input.carryIn⟩
  let o1 ← FlashVerify.Add8.main ⟨input.x.x1, input.y.x1, o0.carryOut⟩
  let o2 ← FlashVerify.Add8.main ⟨input.x.x2, input.y.x2, o1.carryOut⟩
  let o3 ← FlashVerify.Add8.main ⟨input.x.x3, input.y.x3, o2.carryOut⟩
  let o4 ← FlashVerify.Add8.main ⟨input.x.x4, input.y.x4, o3.carryOut⟩
  let o5 ← FlashVerify.Add8.main ⟨input.x.x5, input.y.x5, o4.carryOut⟩
  let o6 ← FlashVerify.Add8.main ⟨input.x.x6, input.y.x6, o5.carryOut⟩
  let o7 ← FlashVerify.Add8.main ⟨input.x.x7, input.y.x7, o6.carryOut⟩
  return { z := U64.mk o0.z o1.z o2.z o3.z o4.z o5.z o6.z o7.z, carryOut := o7.carryOut }

def Assumptions (input : Inputs (F p)) :=
  input.x.Normalized ∧ input.y.Normalized ∧ IsBool input.carryIn

def Spec (input : Inputs (F p)) (out : Outputs (F p)) :=
  out.z.value = (input.x.value + input.y.value + input.carryIn.val) % 2^64 ∧
  out.carryOut.val = (input.x.value + input.y.value + input.carryIn.val) / 2^64 ∧
  out.z.Normalized ∧ IsBool out.carryOut

instance elaborated : ElaboratedCircuit (F p) Inputs Outputs main := by
  elaborate_circuit

/-- Convert a checked byte constraint to an equality in natural numbers. -/
theorem byte_equation {x y c z k : F p}
    (hx : x.val < 256) (hy : y.val < 256) (hz : z.val < 256)
    (hc : IsBool c) (hk : IsBool k)
    (h : x + y + c - z - k * 256 = 0) :
    z.val + 256 * k.val = x.val + y.val + c.val := by
  rw [sub_eq_add_neg, sub_eq_add_neg] at h
  obtain ⟨hm, hd⟩ := Gadgets.Addition8.Theorems.soundness
    x y z c k hx hy hz hc hk h
  have hdiv := Nat.mod_add_div (x.val + y.val + c.val) 256
  omega

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [FlashVerify.Add8.main, bytes, U64.value, U64.Normalized]
  let ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := input_x
  let ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := input_y
  let ⟨x0_var, x1_var, x2_var, x3_var, x4_var, x5_var, x6_var, x7_var⟩ := input_var_x
  let ⟨y0_var, y1_var, y2_var, y3_var, y4_var, y5_var, y6_var, y7_var⟩ := input_var_y
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
  simp only [circuit_norm, explicit_provable_type, h_input] at *
  -- Range and Boolean output goals are already among the constraints.
  simp only [h_holds, and_self, and_true]
  obtain ⟨hz0, hc0, h0, hz1, hc1, h1, hz2, hc2, h2, hz3, hc3, h3,
    hz4, hc4, h4, hz5, hc5, h5, hz6, hc6, h6, hz7, hc7, h7⟩ := h_holds
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩,
    ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩, hcin⟩ := h_assumptions
  have e0 := byte_equation hx0 hy0 hz0 hcin hc0 h0
  have e1 := byte_equation hx1 hy1 hz1 hc0 hc1 h1
  have e2 := byte_equation hx2 hy2 hz2 hc1 hc2 h2
  have e3 := byte_equation hx3 hy3 hz3 hc2 hc3 h3
  have e4 := byte_equation hx4 hy4 hz4 hc3 hc4 h4
  have e5 := byte_equation hx5 hy5 hz5 hc4 hc5 h5
  have e6 := byte_equation hx6 hy6 hz6 hc5 hc6 h6
  have e7 := byte_equation hx7 hy7 hz7 hc6 hc7 h7
  -- Put the witness offsets in the same form as the output wires.
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  -- The weighted byte equations telescope over ℕ, including the top carry.
  omega

/-- Witness IR truncation is inert for a sum of two bytes and one bit. -/
theorem byte_completeness {x y c z k : F p}
    (hx : x.val < 256) (hy : y.val < 256) (hc : IsBool c)
    (hz : z = (((x + y + c).val % 2^64 % 256 : ℕ) : F p))
    (hk : k = (((x + y + c).val % 2^64 / 256 : ℕ) : F p)) :
    z.val < 256 ∧ IsBool k ∧ x + y + c - z - k * 256 = 0 := by
  have hc_bound := IsBool.val_lt_two hc
  have h512 : (x + y + c).val < 512 :=
    ByteUtils.byte_sum_and_bit_lt_512 x y c hx hy hc_bound
  have h_wrap : (x + y + c).val % 2^64 = (x + y + c).val :=
    Nat.mod_eq_of_lt (by omega)
  rw [h_wrap] at hz hk
  replace hz : z = ByteUtils.mod256 (x + y + c) := hz
  replace hk : k = FieldUtils.floorDiv (x + y + c) 256 := hk
  refine ⟨hz ▸ ByteUtils.mod256_lt (x + y + c),
    hk ▸ ByteUtils.floorDiv256_bool h512, ?_⟩
  rw [← ByteUtils.mod_add_div256 (x + y + c), hz, hk]
  ring

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [FlashVerify.Add8.main, bytes, U64.Normalized]
  let ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := input_x
  let ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩ := input_y
  let ⟨x0_var, x1_var, x2_var, x3_var, x4_var, x5_var, x6_var, x7_var⟩ := input_var_x
  let ⟨y0_var, y1_var, y2_var, y3_var, y4_var, y5_var, y6_var, y7_var⟩ := input_var_y
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
  simp only [circuit_norm, explicit_provable_type, h_input] at *
  obtain ⟨hz0, hc0, hz1, hc1, hz2, hc2, hz3, hc3,
    hz4, hc4, hz5, hc5, hz6, hc6, hz7, hc7⟩ := h_env
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩,
    ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩, hcin⟩ := h_assumptions
  have ⟨bz0, bc0, e0⟩ := byte_completeness hx0 hy0 hcin hz0 hc0
  have ⟨bz1, bc1, e1⟩ := byte_completeness hx1 hy1 bc0 hz1 hc1
  have ⟨bz2, bc2, e2⟩ := byte_completeness hx2 hy2 bc1 hz2 hc2
  have ⟨bz3, bc3, e3⟩ := byte_completeness hx3 hy3 bc2 hz3 hc3
  have ⟨bz4, bc4, e4⟩ := byte_completeness hx4 hy4 bc3 hz4 hc4
  have ⟨bz5, bc5, e5⟩ := byte_completeness hx5 hy5 bc4 hz5 hc5
  have ⟨bz6, bc6, e6⟩ := byte_completeness hx6 hy6 bc5 hz6 hc6
  have ⟨bz7, bc7, e7⟩ := byte_completeness hx7 hy7 bc6 hz7 hc7
  exact ⟨bz0, bc0, e0, bz1, bc1, e1, bz2, bc2, e2, bz3, bc3, e3,
    bz4, bc4, e4, bz5, bc5, e5, bz6, bc6, e6, bz7, bc7, e7⟩

def circuit : FormalCircuit (F p) Inputs Outputs where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

end FlashVerify.Add64
