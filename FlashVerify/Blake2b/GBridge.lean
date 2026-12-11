import FlashVerify.Blake2b.G
import Run.Blake2b.Compress
import Clean.Utils.Rotation

/-!
# The natural-number G is FlashProve's `Run.Blake2b.G`

`refG_eq`: on the `toNat` of `UInt64` words, `FlashVerify.G.refG` is exactly FlashProve's
`Run.Blake2b.G` (Run/Blake2b/Compress.lean), component by component.
-/

namespace FlashVerify.G
open Run.Blake2b (rotr64)

/-- FlashProve's `rotr64` (shift and or on `UInt64`) as a bit vector rotation. -/
theorem rotr64_toBitVec (w : UInt64) (c : ℕ) (hc0 : 0 < c) (hc : c < 64) :
    (rotr64 w (UInt64.ofNat c)).toBitVec = w.toBitVec.rotateRight c := by
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt hc]
  ext i hi
  simp only [rotr64, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft,
    BitVec.rotateRightAux, BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
    UInt64.toNat_toBitVec]
  simp only [BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft, BitVec.toNat_umod, UInt64.toNat_toBitVec, BitVec.toNat_ofNat]
  have h1 : (UInt64.ofNat c).toNat = c := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have hle : UInt64.ofNat c ≤ 64 := by
    rw [UInt64.le_iff_toNat_le, h1]; exact Nat.le_of_lt hc
  have h2 : (64 - UInt64.ofNat c).toNat = 64 - c := by
    rw [UInt64.toNat_sub_of_le _ _ hle, h1]; rfl
  have h64 : BitVec.toNat (64 : BitVec 64) = 64 := rfl
  have hm : 64 - c < 64 := by omega
  simp only [h1, h2, h64, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hm]

/-- FlashProve's `rotr64` is CLean's `rotRight64` on natural numbers. -/
theorem rotr64_toNat (w : UInt64) (c : ℕ) (hc0 : 0 < c) (hc : c < 64) :
    (rotr64 w (UInt64.ofNat c)).toNat = rotRight64 w.toNat c := by
  rw [Utils.Rotation.rotRight64_eq_bv_rotate w.toNat w.toNat_lt c, ← UInt64.toNat_toBitVec,
    rotr64_toBitVec w c hc0 hc]
  congr 2
  simp

theorem refG_eq (s0 s1 a b c d : UInt64) :
    refG s0.toNat s1.toNat a.toNat b.toNat c.toNat d.toNat =
      ((Run.Blake2b.G s0 s1 a b c d).a.toNat, (Run.Blake2b.G s0 s1 a b c d).b.toNat,
        (Run.Blake2b.G s0 s1 a b c d).c.toNat, (Run.Blake2b.G s0 s1 a b c d).d.toNat) := by
  have r32 : ∀ w : UInt64, (rotr64 w 32).toNat = rotRight64 w.toNat 32 :=
    fun w => rotr64_toNat w 32 (by norm_num) (by norm_num)
  have r24 : ∀ w : UInt64, (rotr64 w 24).toNat = rotRight64 w.toNat 24 :=
    fun w => rotr64_toNat w 24 (by norm_num) (by norm_num)
  have r16 : ∀ w : UInt64, (rotr64 w 16).toNat = rotRight64 w.toNat 16 :=
    fun w => rotr64_toNat w 16 (by norm_num) (by norm_num)
  have r63 : ∀ w : UInt64, (rotr64 w 63).toNat = rotRight64 w.toNat 63 :=
    fun w => rotr64_toNat w 63 (by norm_num) (by norm_num)
  simp only [refG, add64, Run.Blake2b.G, UInt64.toNat_add, UInt64.toNat_xor, r32, r24, r16, r63]

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- A word of the circuit as FlashProve's `UInt64`. -/
def toU (x : U64 (F p)) : UInt64 := UInt64.ofNat x.value

theorem toU_toNat {x : U64 (F p)} (hx : x.Normalized) : (toU x).toNat = x.value := by
  unfold toU
  exact UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using U64.value_lt_of_normalized hx)

/-- **G against FlashProve's definition.** If the G circuit's spec holds on normalized inputs,
its four output words are exactly `Run.Blake2b.G` of the input words. -/
theorem spec_eq_G {i : Inputs (F p)} {o : Outputs (F p)} (hi : Assumptions i) (h : Spec i o) :
    o.a.value = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).a.toNat ∧
    o.b.value = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).b.toNat ∧
    o.c.value = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).c.toNat ∧
    o.d.value = (Run.Blake2b.G (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)).d.toNat := by
  obtain ⟨hs0, hs1, ha, hb, hc, hd⟩ := hi
  obtain ⟨hv, -⟩ := h
  have e := refG_eq (toU i.s0) (toU i.s1) (toU i.a) (toU i.b) (toU i.c) (toU i.d)
  rw [toU_toNat hs0, toU_toNat hs1, toU_toNat ha, toU_toNat hb, toU_toNat hc, toU_toNat hd,
    ← hv] at e
  simp only [Prod.mk.injEq] at e
  exact e

end FlashVerify.G
