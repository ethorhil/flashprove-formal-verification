import FlashVerify.Gadgets.Lookups
import Clean.Gadgets.Xor.Xor64

/-!
# Xor64 with channel lookups

CLean's `Gadgets.Xor64` with each legacy `lookup ByteXorTable` replaced by a pull from the
`byteXor` channel lookup. Same inputs, assumptions and spec; the byte-level lemma
`Gadgets.Xor64.soundness_to_u64` is reused unchanged.
-/

namespace FlashVerify.Xor64
open Gadgets.Xor64 (Inputs Assumptions Spec soundness_to_u64 xor_val)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]
instance : Fact (p > 512) := .mk (by linarith [p_large_enough.elim])

def main (input : Var Inputs (F p)) : Circuit (F p) (Var U64 (F p)) := do
  let z ← witness <|
    let z0 := (input.x.x0.val ^^^ input.y.x0.val).toField
    let z1 := (input.x.x1.val ^^^ input.y.x1.val).toField
    let z2 := (input.x.x2.val ^^^ input.y.x2.val).toField
    let z3 := (input.x.x3.val ^^^ input.y.x3.val).toField
    let z4 := (input.x.x4.val ^^^ input.y.x4.val).toField
    let z5 := (input.x.x5.val ^^^ input.y.x5.val).toField
    let z6 := (input.x.x6.val ^^^ input.y.x6.val).toField
    let z7 := (input.x.x7.val ^^^ input.y.x7.val).toField
    U64.mk z0 z1 z2 z3 z4 z5 z6 z7
  byteXor.channel.pull (input.x.x0, input.y.x0, z.x0)
  byteXor.channel.pull (input.x.x1, input.y.x1, z.x1)
  byteXor.channel.pull (input.x.x2, input.y.x2, z.x2)
  byteXor.channel.pull (input.x.x3, input.y.x3, z.x3)
  byteXor.channel.pull (input.x.x4, input.y.x4, z.x4)
  byteXor.channel.pull (input.x.x5, input.y.x5, z.x5)
  byteXor.channel.pull (input.x.x6, input.y.x6, z.x6)
  byteXor.channel.pull (input.x.x7, input.y.x7, z.x7)
  return z

@[reducible]
instance elaborated : ElaboratedCircuit (F p) Inputs U64 main := by
  elaborate_circuit

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [byteXor]
  rcases input_x with ⟨ x0, x1, x2, x3, x4, x5, x6, x7 ⟩
  rcases input_y with ⟨ y0, y1, y2, y3, y4, y5, y6, y7 ⟩
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
  obtain ⟨ x_norm, y_norm ⟩ := h_assumptions
  simp only [h_input, circuit_norm, explicit_provable_type] at h_holds
  apply soundness_to_u64 x_norm y_norm
  simp only [circuit_norm, explicit_provable_type]
  simp [h_holds]

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [byteXor]
  rcases input_x with ⟨ x0, x1, x2, x3, x4, x5, x6, x7 ⟩
  rcases input_y with ⟨ y0, y1, y2, y3, y4, y5, y6, y7 ⟩
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
  simp only [circuit_norm, U64.Normalized] at h_assumptions
  simp only [h_input, circuit_norm] at h_env ⊢
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_env ⊢
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ :=
    h_assumptions
  simp_all [circuit_norm]
  exact ⟨xor_val hx0 hy0, xor_val hx1 hy1, xor_val hx2 hy2, xor_val hx3 hy3,
    xor_val hx4 hy4, xor_val hx5 hy5, xor_val hx6 hy6, xor_val hx7 hy7⟩

def circuit : FormalCircuit (F p) Inputs U64 where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

end FlashVerify.Xor64
