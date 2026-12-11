import Clean.Air.Lookup

/-!
# Byte lookups as channels

CLean's exporter (`Backends.lower`) accepts only channel lookups (`Air.Flat.Lookup`), while CLean's
verified gadgets still use legacy static tables (`ByteTable`, `ByteXorTable`). These two lookups
state the same facts as those tables, so the gadget proofs carry over with only the lookup changed.
-/

namespace FlashVerify
open Air.Flat

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- The bytes `0, ..., 255`. -/
def bytes : Lookup (F p) field where
  name := "bytes"
  height := 256
  row i := pure i
  rowOf value := value.val
  Contains value := value.val < 256
  contains_iff value := by
    simp only [circuit_norm, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    constructor
    · intro h
      refine ⟨value.val.toUInt64, ?_, ?_⟩ <;> simp [h]
    · rintro ⟨i, hi, rfl⟩
      rwa [ZMod.val_cast_of_lt (by linarith [p_large_enough.out])]

/-- All `(x, y, x xor y)` for bytes `x`, `y`; row `256 x + y`. -/
def byteXor : Lookup (F p) fieldTriple where
  name := "byte_xor"
  height := 65536
  row i := pure ((i >>> 8).toField, (i &&& 255).toField, ((i >>> 8) ^^^ (i &&& 255)).toField)
  rowOf v := v.1.val * 256 + v.2.1.val
  Contains v := v.1.val < 256 ∧ v.2.1.val < 256 ∧ v.2.2.val = v.1.val ^^^ v.2.1.val
  contains_iff v := by
    obtain ⟨x, y, z⟩ := v
    simp only [circuit_norm, Witgen.eval, explicit_provable_type, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    have hp : 256 < p := by linarith [p_large_enough.out]
    constructor
    · rintro ⟨hx, hy, hz⟩
      have hlt : x.val * 256 + y.val < 2 ^ 64 := by omega
      have hi : (UInt64.ofNat (x.val * 256 + y.val)).toNat = x.val * 256 + y.val := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      refine ⟨UInt64.ofNat (x.val * 256 + y.val), by rw [hi]; omega, ?_⟩
      have h1 : (x.val * 256 + y.val) >>> 8 = x.val := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      have h2 : (x.val * 256 + y.val) &&& 255 = y.val := by
        rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hi, h1, h2, ← hz]
      simp only [ZMod.natCast_zmod_val]
    · rintro ⟨i, hi, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have h1 : i.toNat >>> 8 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
      have h2 : (i.toNat &&& 255) < 256 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
      have h3 : ((i.toNat >>> 8) ^^^ (i.toNat &&& 255)) < 256 := Nat.xor_lt_two_pow (n := 8) h1 h2
      rw [ZMod.val_cast_of_lt (lt_trans h1 hp), ZMod.val_cast_of_lt (lt_trans h2 hp),
        ZMod.val_cast_of_lt (lt_trans h3 hp)]
      exact ⟨h1, h2, rfl⟩

end FlashVerify
