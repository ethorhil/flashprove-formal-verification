import FlashVerify.Gadgets.Add64
import FlashVerify.Gadgets.Xor64
import FlashVerify.Gadgets.Rotation64
import Clean.Gadgets.Rotation64.Rotation64Bytes

/-!
# BLAKE2b G as an exportable CLean circuit

The mixing function G of RFC 7693 on byte-limbed 64-bit words, built from the channel-lookup
gadgets (`Add64`, `Xor64`, `Rotation64`) and the free byte rotation `Rotation64Bytes`
(rotations by 32, 24, 16 bits are whole bytes). The argument order follows FlashProve's
`Run.Blake2b.G s0 s1 a b c d`.

Spec: a natural-number reference `refG` (adapted from the earlier FlashProveMac.GSemantics).
The tie to FlashProve's `UInt64` definition is `FlashVerify.G.refG_eq` (G/Bridge.lean).
-/

namespace FlashVerify.G
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

structure Inputs (F : Type) where
  s0 : U64 F
  s1 : U64 F
  a : U64 F
  b : U64 F
  c : U64 F
  d : U64 F
deriving ProvableStruct

structure Outputs (F : Type) where
  a : U64 F
  b : U64 F
  c : U64 F
  d : U64 F
deriving ProvableStruct

/-- Addition modulo 2^64. -/
def add64 (x y : ℕ) : ℕ := (x + y) % 2^64

/-- BLAKE2b G on natural numbers: `Run.Blake2b.G`'s eight steps, with `% 2^64`, XOR and
CLean's `rotRight64`. -/
def refG (s0 s1 a b c d : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let a1 := add64 (add64 a b) s0
  let d1 := rotRight64 (d ^^^ a1) 32
  let c1 := add64 c d1
  let b1 := rotRight64 (b ^^^ c1) 24
  let a2 := add64 (add64 a1 b1) s1
  let d2 := rotRight64 (d1 ^^^ a2) 16
  let c2 := add64 c1 d2
  let b2 := rotRight64 (b1 ^^^ c2) 63
  (a2, b2, c2, d2)

def main (i : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let ab ← Add64.circuit ⟨i.a, i.b, 0⟩
  let a1 ← Add64.circuit ⟨ab.z, i.s0, 0⟩
  let da ← Xor64.circuit ⟨i.d, a1.z⟩
  let d1 ← Gadgets.Rotation64Bytes.circuit 4 da
  let c1 ← Add64.circuit ⟨i.c, d1, 0⟩
  let bc ← Xor64.circuit ⟨i.b, c1.z⟩
  let b1 ← Gadgets.Rotation64Bytes.circuit 3 bc
  let ab2 ← Add64.circuit ⟨a1.z, b1, 0⟩
  let a2 ← Add64.circuit ⟨ab2.z, i.s1, 0⟩
  let da2 ← Xor64.circuit ⟨d1, a2.z⟩
  let d2 ← Gadgets.Rotation64Bytes.circuit 2 da2
  let c2 ← Add64.circuit ⟨c1.z, d2, 0⟩
  let bc2 ← Xor64.circuit ⟨b1, c2.z⟩
  let b2 ← Rotation64.circuit 63 bc2
  return ⟨a2.z, b2, c2.z, d2⟩

instance elaborated : ElaboratedCircuit (F p) Inputs Outputs main := by
  elaborate_circuit

def Assumptions (i : Inputs (F p)) : Prop :=
  i.s0.Normalized ∧ i.s1.Normalized ∧ i.a.Normalized ∧ i.b.Normalized ∧
  i.c.Normalized ∧ i.d.Normalized

def Spec (i : Inputs (F p)) (o : Outputs (F p)) : Prop :=
  (o.a.value, o.b.value, o.c.value, o.d.value) =
    refG i.s0.value i.s1.value i.a.value i.b.value i.c.value i.d.value ∧
  o.a.Normalized ∧ o.b.Normalized ∧ o.c.Normalized ∧ o.d.Normalized

theorem add_assm {x y : U64 (F p)} (hx : x.Normalized) (hy : y.Normalized) :
    Add64.Assumptions (p := p) ⟨x, y, 0⟩ :=
  ⟨hx, hy, by simp [IsBool]⟩

theorem add_spec {x y : U64 (F p)} {o : Add64.Outputs (F p)}
    (h : Add64.Spec (p := p) ⟨x, y, 0⟩ o) :
    o.z.value = add64 x.value y.value ∧ o.z.Normalized := by
  obtain ⟨hv, -, hn, -⟩ := h
  refine ⟨?_, hn⟩
  rw [hv, ZMod.val_zero, Nat.add_zero]
  rfl

/-- The 14 sub-gadget specs, wired as in `main`, give `Spec`. -/
theorem chain {s0 s1 a b c d da d1 bc b1 da2 d2 bc2 b2 : U64 (F p)}
    {ab a1 c1 ab2 a2 c2 : Add64.Outputs (F p)}
    (hs0 : s0.Normalized) (hs1 : s1.Normalized) (ha : a.Normalized) (hb : b.Normalized)
    (hc : c.Normalized) (hd : d.Normalized)
    (h1 : Add64.Assumptions ⟨a, b, 0⟩ → Add64.Spec ⟨a, b, 0⟩ ab)
    (h2 : Add64.Assumptions ⟨ab.z, s0, 0⟩ → Add64.Spec ⟨ab.z, s0, 0⟩ a1)
    (h3 : Gadgets.Xor64.Assumptions ⟨d, a1.z⟩ → Gadgets.Xor64.Spec ⟨d, a1.z⟩ da)
    (h4 : Gadgets.Rotation64Bytes.Assumptions da → Gadgets.Rotation64Bytes.Spec 4 da d1)
    (h5 : Add64.Assumptions ⟨c, d1, 0⟩ → Add64.Spec ⟨c, d1, 0⟩ c1)
    (h6 : Gadgets.Xor64.Assumptions ⟨b, c1.z⟩ → Gadgets.Xor64.Spec ⟨b, c1.z⟩ bc)
    (h7 : Gadgets.Rotation64Bytes.Assumptions bc → Gadgets.Rotation64Bytes.Spec 3 bc b1)
    (h8 : Add64.Assumptions ⟨a1.z, b1, 0⟩ → Add64.Spec ⟨a1.z, b1, 0⟩ ab2)
    (h9 : Add64.Assumptions ⟨ab2.z, s1, 0⟩ → Add64.Spec ⟨ab2.z, s1, 0⟩ a2)
    (h10 : Gadgets.Xor64.Assumptions ⟨d1, a2.z⟩ → Gadgets.Xor64.Spec ⟨d1, a2.z⟩ da2)
    (h11 : Gadgets.Rotation64Bytes.Assumptions da2 → Gadgets.Rotation64Bytes.Spec 2 da2 d2)
    (h12 : Add64.Assumptions ⟨c1.z, d2, 0⟩ → Add64.Spec ⟨c1.z, d2, 0⟩ c2)
    (h13 : Gadgets.Xor64.Assumptions ⟨b1, c2.z⟩ → Gadgets.Xor64.Spec ⟨b1, c2.z⟩ bc2)
    (h14 : Rotation64.Assumptions bc2 → Rotation64.Spec 63 bc2 b2) :
    Spec ⟨s0, s1, a, b, c, d⟩ ⟨a2.z, b2, c2.z, d2⟩ := by
  obtain ⟨eab, nab⟩ := add_spec (h1 (add_assm ha hb))
  obtain ⟨ea1, na1⟩ := add_spec (h2 (add_assm nab hs0))
  obtain ⟨eda, nda⟩ := h3 ⟨hd, na1⟩
  obtain ⟨ed1, nd1⟩ := h4 nda
  obtain ⟨ec1, nc1⟩ := add_spec (h5 (add_assm hc nd1))
  obtain ⟨ebc, nbc⟩ := h6 ⟨hb, nc1⟩
  obtain ⟨eb1, nb1⟩ := h7 nbc
  obtain ⟨eab2, nab2⟩ := add_spec (h8 (add_assm na1 nb1))
  obtain ⟨ea2, na2⟩ := add_spec (h9 (add_assm nab2 hs1))
  obtain ⟨eda2, nda2⟩ := h10 ⟨nd1, na2⟩
  obtain ⟨ed2, nd2⟩ := h11 nda2
  obtain ⟨ec2, nc2⟩ := add_spec (h12 (add_assm nc1 nd2))
  obtain ⟨ebc2, nbc2⟩ := h13 ⟨nb1, nc2⟩
  obtain ⟨eb2, nb2⟩ := h14 nbc2
  refine ⟨?_, na2, nb2, nc2, nd2⟩
  have r4 : ((4 : Fin 8).val * 8) = 32 := rfl
  have r3 : ((3 : Fin 8).val * 8) = 24 := rfl
  have r2 : ((2 : Fin 8).val * 8) = 16 := rfl
  rw [r4] at ed1
  rw [r3] at eb1
  rw [r2] at ed2
  have r63 : ((63 : Fin 64).val) = 63 := rfl
  rw [r63] at eb2
  unfold refG
  dsimp only
  simp only [ea2, eab2, ea1, eab, eb2, ebc2, ec2, ed2, eda2, eb1, ebc, ec1, ed1, eda]

/-- Forward chaining for completeness: each sub-gadget's assumptions follow from earlier specs. -/
theorem assms {s0 s1 a b c d da d1 bc b1 da2 d2 bc2 : U64 (F p)}
    {ab a1 c1 ab2 a2 c2 : Add64.Outputs (F p)}
    (hs0 : s0.Normalized) (hs1 : s1.Normalized) (ha : a.Normalized) (hb : b.Normalized)
    (hc : c.Normalized) (hd : d.Normalized)
    (h1 : Add64.Assumptions ⟨a, b, 0⟩ → Add64.Spec ⟨a, b, 0⟩ ab)
    (h2 : Add64.Assumptions ⟨ab.z, s0, 0⟩ → Add64.Spec ⟨ab.z, s0, 0⟩ a1)
    (h3 : Gadgets.Xor64.Assumptions ⟨d, a1.z⟩ → Gadgets.Xor64.Spec ⟨d, a1.z⟩ da)
    (h4 : Gadgets.Rotation64Bytes.Assumptions da → Gadgets.Rotation64Bytes.Spec 4 da d1)
    (h5 : Add64.Assumptions ⟨c, d1, 0⟩ → Add64.Spec ⟨c, d1, 0⟩ c1)
    (h6 : Gadgets.Xor64.Assumptions ⟨b, c1.z⟩ → Gadgets.Xor64.Spec ⟨b, c1.z⟩ bc)
    (h7 : Gadgets.Rotation64Bytes.Assumptions bc → Gadgets.Rotation64Bytes.Spec 3 bc b1)
    (h8 : Add64.Assumptions ⟨a1.z, b1, 0⟩ → Add64.Spec ⟨a1.z, b1, 0⟩ ab2)
    (h9 : Add64.Assumptions ⟨ab2.z, s1, 0⟩ → Add64.Spec ⟨ab2.z, s1, 0⟩ a2)
    (h10 : Gadgets.Xor64.Assumptions ⟨d1, a2.z⟩ → Gadgets.Xor64.Spec ⟨d1, a2.z⟩ da2)
    (h11 : Gadgets.Rotation64Bytes.Assumptions da2 → Gadgets.Rotation64Bytes.Spec 2 da2 d2)
    (h12 : Add64.Assumptions ⟨c1.z, d2, 0⟩ → Add64.Spec ⟨c1.z, d2, 0⟩ c2)
    (h13 : Gadgets.Xor64.Assumptions ⟨b1, c2.z⟩ → Gadgets.Xor64.Spec ⟨b1, c2.z⟩ bc2) :
    Add64.Assumptions ⟨a, b, 0⟩ ∧ Add64.Assumptions ⟨ab.z, s0, 0⟩ ∧
    Gadgets.Xor64.Assumptions ⟨d, a1.z⟩ ∧ Gadgets.Rotation64Bytes.Assumptions da ∧
    Add64.Assumptions ⟨c, d1, 0⟩ ∧ Gadgets.Xor64.Assumptions ⟨b, c1.z⟩ ∧
    Gadgets.Rotation64Bytes.Assumptions bc ∧ Add64.Assumptions ⟨a1.z, b1, 0⟩ ∧
    Add64.Assumptions ⟨ab2.z, s1, 0⟩ ∧ Gadgets.Xor64.Assumptions ⟨d1, a2.z⟩ ∧
    Gadgets.Rotation64Bytes.Assumptions da2 ∧ Add64.Assumptions ⟨c1.z, d2, 0⟩ ∧
    Gadgets.Xor64.Assumptions ⟨b1, c2.z⟩ ∧ Rotation64.Assumptions bc2 := by
  obtain ⟨-, nab⟩ := add_spec (h1 (add_assm ha hb))
  obtain ⟨-, na1⟩ := add_spec (h2 (add_assm nab hs0))
  obtain ⟨-, nda⟩ := h3 ⟨hd, na1⟩
  obtain ⟨-, nd1⟩ := h4 nda
  obtain ⟨-, nc1⟩ := add_spec (h5 (add_assm hc nd1))
  obtain ⟨-, nbc⟩ := h6 ⟨hb, nc1⟩
  obtain ⟨-, nb1⟩ := h7 nbc
  obtain ⟨-, nab2⟩ := add_spec (h8 (add_assm na1 nb1))
  obtain ⟨-, na2⟩ := add_spec (h9 (add_assm nab2 hs1))
  obtain ⟨-, nda2⟩ := h10 ⟨nd1, na2⟩
  obtain ⟨-, nd2⟩ := h11 nda2
  obtain ⟨-, nc2⟩ := add_spec (h12 (add_assm nc1 nd2))
  obtain ⟨-, nbc2⟩ := h13 ⟨nb1, nc2⟩
  exact ⟨add_assm ha hb, add_assm nab hs0, ⟨hd, na1⟩, nda, add_assm hc nd1, ⟨hb, nc1⟩, nbc,
    add_assm na1 nb1, add_assm nab2 hs1, ⟨nd1, na2⟩, nda2, add_assm nc1 nd2, ⟨nb1, nc2⟩, nbc2⟩

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [Add64.circuit, Xor64.circuit, Rotation64.circuit,
    Gadgets.Rotation64Bytes.circuit]
  obtain ⟨hs0, hs1, ha, hb, hc, hd⟩ := h_assumptions
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h_holds
  have hS := chain hs0 hs1 ha hb hc hd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact hS

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start [Add64.circuit, Xor64.circuit, Rotation64.circuit,
    Gadgets.Rotation64Bytes.circuit]
  obtain ⟨hs0, hs1, ha, hb, hc, hd⟩ := h_assumptions
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h_env
  have hA := assms hs0 hs1 ha hb hc hd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  exact hA

def circuit : FormalCircuit (F p) Inputs Outputs where
  main
  elaborated
  Assumptions
  Spec
  soundness
  completeness

end FlashVerify.G
