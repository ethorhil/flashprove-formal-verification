import FlashVerify.Blake2b.GBridge
import Run.Blake2b.SaltedPlain
import FlashVerify.Blake2b.Salted80
import Fmt.Rules23

/-!
# Byte layer: circuit byte cells and FlashProve's bytes

A circuit word `U64` has eight byte limbs, the lowest first. FlashProve reads words from bytes with
`load64Plain` (little-endian) and writes them back with `store64`. This file proves that, on byte
cells, both are just the limb order:
* `load64Plain_word`: `load64Plain` of eight bytes is `toU` of the word with those limbs;
* `long8_toU`: the eight bytes `store64` writes for `toU x` are `x`'s limbs;
plus reads through `++` and `extract`, and the byte array of a vector of cells (`toBA`).
-/

namespace FlashVerify.Bytes
open Run.Blake2b
open FlashVerify.G (toU toU_toNat)

/-! ## Words from eight bytes -/

/-- `load64Plain`'s expression on eight bytes. -/
def w8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toUInt64 <<< 0) ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

theorem shl_toNat (b : UInt8) (s : ℕ) (hs : s ≤ 56) :
    (b.toUInt64 <<< (UInt64.ofNat s)).toNat = b.toNat * 2 ^ s := by
  have hb := b.toNat_lt
  have hs' : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [UInt64.toNat_shiftLeft, hs', Nat.mod_eq_of_lt (by omega : s < 64), UInt8.toNat_toUInt64,
    Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  calc b.toNat * 2 ^ s < 256 * 2 ^ s := by
        exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s)
    _ ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hs)
    _ = 2 ^ 64 := by norm_num

/-- `acc ||| (b <<< s)` is `acc + b * 2^s` when `acc < 2^s`. -/
theorem or_shl {acc s : ℕ} (b : ℕ) (h : acc < 2 ^ s) : acc ||| b * 2 ^ s = b * 2 ^ s + acc := by
  rw [← Nat.shiftLeft_eq, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h]

theorem w8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (w8 b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 256 ^ 2 + b3.toNat * 256 ^ 3 + b4.toNat * 256 ^ 4 +
        b5.toNat * 256 ^ 5 + b6.toNat * 256 ^ 6 + b7.toNat * 256 ^ 7 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  unfold w8
  simp only [UInt64.toNat_or]
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, show (40 : UInt64) = UInt64.ofNat 40 from rfl,
    show (48 : UInt64) = UInt64.ofNat 48 from rfl, show (56 : UInt64) = UInt64.ofNat 56 from rfl]
  rw [shl_toNat b0 0 (by norm_num), shl_toNat b1 8 (by norm_num), shl_toNat b2 16 (by norm_num),
    shl_toNat b3 24 (by norm_num), shl_toNat b4 32 (by norm_num), shl_toNat b5 40 (by norm_num),
    shl_toNat b6 48 (by norm_num), shl_toNat b7 56 (by norm_num)]
  rw [or_shl _ (by omega : b0.toNat * 2 ^ 0 < 2 ^ 8)]
  rw [or_shl _ (by omega : b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 0 < 2 ^ 16)]
  rw [or_shl _ (by omega : b2.toNat * 2 ^ 16 + (b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 0) < 2 ^ 24)]
  rw [or_shl _ (by omega : b3.toNat * 2 ^ 24 + (b2.toNat * 2 ^ 16 + (b1.toNat * 2 ^ 8 +
    b0.toNat * 2 ^ 0)) < 2 ^ 32)]
  rw [or_shl _ (by omega : b4.toNat * 2 ^ 32 + (b3.toNat * 2 ^ 24 + (b2.toNat * 2 ^ 16 +
    (b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 0))) < 2 ^ 40)]
  rw [or_shl _ (by omega : b5.toNat * 2 ^ 40 + (b4.toNat * 2 ^ 32 + (b3.toNat * 2 ^ 24 +
    (b2.toNat * 2 ^ 16 + (b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 0)))) < 2 ^ 48)]
  rw [or_shl _ (by omega : b6.toNat * 2 ^ 48 + (b5.toNat * 2 ^ 40 + (b4.toNat * 2 ^ 32 +
    (b3.toNat * 2 ^ 24 + (b2.toNat * 2 ^ 16 + (b1.toNat * 2 ^ 8 + b0.toNat * 2 ^ 0))))) < 2 ^ 56)]
  ring

/-- `load64Plain` reads `w8` of the eight bytes at `k`. -/
theorem load64Plain_w8 (a : ByteArray) (k : ℕ) {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (e0 : a.data.getD (k + 0) 0 = b0) (e1 : a.data.getD (k + 1) 0 = b1)
    (e2 : a.data.getD (k + 2) 0 = b2) (e3 : a.data.getD (k + 3) 0 = b3)
    (e4 : a.data.getD (k + 4) 0 = b4) (e5 : a.data.getD (k + 5) 0 = b5)
    (e6 : a.data.getD (k + 6) 0 = b6) (e7 : a.data.getD (k + 7) 0 = b7) :
    load64Plain a k = w8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  obtain ⟨x⟩ := a
  unfold load64Plain w8
  simp only [byteOrZero_mk]
  simp only at e0 e1 e2 e3 e4 e5 e6 e7
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

/-! ## Byte cells -/

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- A byte cell as a byte. -/
def u8 (a : F p) : UInt8 := UInt8.ofNat a.val

omit [Fact p.Prime] p_large_enough in
theorem u8_toNat {a : F p} (h : a.val < 256) : (u8 a).toNat = a.val := by
  unfold u8; rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by simpa [UInt8.size] using h)]

/-- A word of a circuit is `w8` of its limbs. -/
theorem toU_eq_w8 {x : U64 (F p)} (hx : x.Normalized) :
    toU x = w8 (u8 x.x0) (u8 x.x1) (u8 x.x2) (u8 x.x3) (u8 x.x4) (u8 x.x5) (u8 x.x6) (u8 x.x7) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  apply UInt64.toNat_inj.mp
  rw [toU_toNat ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, w8_toNat, u8_toNat h0, u8_toNat h1, u8_toNat h2,
    u8_toNat h3, u8_toNat h4, u8_toNat h5, u8_toNat h6, u8_toNat h7]
  rfl

/-- **Load.** Eight byte cells at `k`, read by `load64Plain`, are the word with those limbs. -/
theorem load64Plain_word (a : ByteArray) (k : ℕ) {x : U64 (F p)} (hx : x.Normalized)
    (e0 : a.data.getD (k + 0) 0 = u8 x.x0) (e1 : a.data.getD (k + 1) 0 = u8 x.x1)
    (e2 : a.data.getD (k + 2) 0 = u8 x.x2) (e3 : a.data.getD (k + 3) 0 = u8 x.x3)
    (e4 : a.data.getD (k + 4) 0 = u8 x.x4) (e5 : a.data.getD (k + 5) 0 = u8 x.x5)
    (e6 : a.data.getD (k + 6) 0 = u8 x.x6) (e7 : a.data.getD (k + 7) 0 = u8 x.x7) :
    load64Plain a k = toU x := by
  rw [load64Plain_w8 a k e0 e1 e2 e3 e4 e5 e6 e7, toU_eq_w8 hx]

/-- **Store.** The eight bytes that `store64` writes for a circuit word are its limbs. -/
theorem long8_toU {x : U64 (F p)} (hx : x.Normalized) :
    long8 (toU x) = #[u8 x.x0, u8 x.x1, u8 x.x2, u8 x.x3, u8 x.x4, u8 x.x5, u8 x.x6, u8 x.x7] := by
  have hv := toU_toNat hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  have byte : ∀ (s : ℕ) (c : F p), s < 64 → c.val < 256 →
      (toU x).toNat / 2 ^ s % 256 = c.val → ((toU x) >>> (UInt64.ofNat s)).toUInt8 = u8 c := by
    intro s c hs hc h
    apply UInt8.toNat_inj.mp
    have hs' : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs', Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow, u8_toNat hc, h]
  simp only [U64.value] at hv
  unfold long8
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, show (16 : UInt64) = UInt64.ofNat 16 from rfl,
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, show (32 : UInt64) = UInt64.ofNat 32 from rfl,
    show (40 : UInt64) = UInt64.ofNat 40 from rfl, show (48 : UInt64) = UInt64.ofNat 48 from rfl,
    show (56 : UInt64) = UInt64.ofNat 56 from rfl]
  have b0 : (toU x).toUInt8 = u8 x.x0 := by
    have := byte 0 x.x0 (by norm_num) h0 (by rw [hv]; omega)
    simpa using this
  rw [b0, byte 8 x.x1 (by norm_num) h1 (by rw [hv]; omega),
    byte 16 x.x2 (by norm_num) h2 (by rw [hv]; omega),
    byte 24 x.x3 (by norm_num) h3 (by rw [hv]; omega),
    byte 32 x.x4 (by norm_num) h4 (by rw [hv]; omega),
    byte 40 x.x5 (by norm_num) h5 (by rw [hv]; omega),
    byte 48 x.x6 (by norm_num) h6 (by rw [hv]; omega),
    byte 56 x.x7 (by norm_num) h7 (by rw [hv]; omega)]


/-! ## Reads through `++` and `extract` -/

theorem getD_def (x : Array UInt8) (i : ℕ) : x.getD i 0 = (x[i]?).getD 0 := by simp

/-- A long word depends on its eight bytes only. -/
theorem load_congr {a b : ByteArray} {k l : ℕ}
    (h : ∀ j, j < 8 → a.data.getD (k + j) 0 = b.data.getD (l + j) 0) :
    load64Plain a k = load64Plain b l := by
  obtain ⟨x⟩ := a; obtain ⟨y⟩ := b
  unfold load64Plain
  simp only [byteOrZero_mk]
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem load_append_left (a b : ByteArray) (k : ℕ) (hk : k + 8 ≤ a.size) :
    load64Plain (a ++ b) k = load64Plain a k :=
  load_congr fun j hj => by
    rw [ByteArray.data_append, getD_def, getD_def,
      Array.getElem?_append_left (by rw [ByteArray.size_data]; omega)]

theorem load_append_right (a b : ByteArray) (k : ℕ) :
    load64Plain (a ++ b) (a.size + k) = load64Plain b k :=
  load_congr fun j hj => by
    rw [ByteArray.data_append, getD_def, getD_def,
      Array.getElem?_append_right (by rw [ByteArray.size_data]; omega), ByteArray.size_data]
    congr 2; omega

theorem load_beyond (a : ByteArray) (k : ℕ) (hk : a.size ≤ k) : load64Plain a k = 0 := by
  have : load64Plain a k = load64Plain ByteArray.empty 0 := load_congr fun j hj => by
    rw [getD_def, getD_def, Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega),
      Array.getElem?_eq_none (by simp [ByteArray.data_empty])]
  rw [this]; decide

theorem load_extract (a : ByteArray) (s e k : ℕ) (h : s + k + 8 ≤ e) (he : e ≤ a.size) :
    load64Plain (a.extract s e) k = load64Plain a (s + k) :=
  load_congr fun j hj => by
    rw [ByteArray.data_extract, getD_def, getD_def, Array.getElem?_extract,
      if_pos (by rw [ByteArray.size_data]; omega)]
    congr 2; omega

/-! ## Vectors of byte cells -/

/-- A vector of byte cells as a byte array. -/
def toBA {n : ℕ} (v : Vector (F p) n) : ByteArray := ⟨(v.map u8).toArray⟩

omit [Fact p.Prime] p_large_enough in
theorem size_toBA {n : ℕ} (v : Vector (F p) n) : (toBA v).size = n := by
  simp [toBA, ByteArray.size]

omit [Fact p.Prime] p_large_enough in
theorem getD_toBA {n : ℕ} (v : Vector (F p) n) (i : ℕ) (hi : i < n) :
    (toBA v).data.getD i 0 = u8 v[i] := by
  simp [toBA, hi]

/-- The word of the eight cells at `k`. -/
def wordAt {α : Type} {n : ℕ} (v : Vector α n) (k : ℕ) (hk : k + 8 ≤ n) : U64 α :=
  ⟨v[k], v[k + 1], v[k + 2], v[k + 3], v[k + 4], v[k + 5], v[k + 6], v[k + 7]⟩

/-- All cells are bytes. -/
def AllBytes {n : ℕ} (v : Vector (F p) n) : Prop := ∀ i : Fin n, v[i].val < 256

omit [Fact p.Prime] p_large_enough in
theorem wordAt_normalized {n : ℕ} {v : Vector (F p) n} (hv : AllBytes v) (k : ℕ) (hk : k + 8 ≤ n) :
    (wordAt v k hk).Normalized :=
  ⟨hv ⟨k, by omega⟩, hv ⟨k + 1, by omega⟩, hv ⟨k + 2, by omega⟩, hv ⟨k + 3, by omega⟩,
    hv ⟨k + 4, by omega⟩, hv ⟨k + 5, by omega⟩, hv ⟨k + 6, by omega⟩, hv ⟨k + 7, by omega⟩⟩

/-- **Load from cells.** -/
theorem load_toBA {n : ℕ} (v : Vector (F p) n) (hv : AllBytes v) (k : ℕ) (hk : k + 8 ≤ n) :
    load64Plain (toBA v) k = toU (wordAt v k hk) :=
  load64Plain_word _ k (wordAt_normalized hv k hk)
    (getD_toBA v _ (by omega)) (getD_toBA v _ (by omega)) (getD_toBA v _ (by omega))
    (getD_toBA v _ (by omega)) (getD_toBA v _ (by omega)) (getD_toBA v _ (by omega))
    (getD_toBA v _ (by omega)) (getD_toBA v _ (by omega))

/-! ## The vertex hash as one compression -/

/-- The first word of the parameter block of a 32-byte digest, xored into `IV.h0`. -/
def H0 : UInt64 := IV.h0 ^^^ parameterBlockFirstWord 0 32

/-- The last-block flag. -/
def ones : UInt64 := 0xffffffffffffffff

/-- The state in which a vertex block is compressed, from the configuration's 32 byte cells (salt
`cfg[0:16]`, personalization `cfg[16:32]`). -/
def vState (c : Vector (F p) 32) : State :=
  ⟨⟨H0, IV.h1, IV.h2, IV.h3, IV.h4 ^^^ toU (wordAt c 0 (by norm_num)),
    IV.h5 ^^^ toU (wordAt c 8 (by norm_num)), IV.h6 ^^^ toU (wordAt c 16 (by norm_num)),
    IV.h7 ^^^ toU (wordAt c 24 (by norm_num))⟩, 80, 0, ones, 0⟩

/-- The vertex block: label 166, the two children, zeros. -/
def vBlock (l r : Vector (F p) 32) : MessageBlock :=
  ⟨166, 0, toU (wordAt l 0 (by norm_num)), toU (wordAt l 8 (by norm_num)),
    toU (wordAt l 16 (by norm_num)), toU (wordAt l 24 (by norm_num)),
    toU (wordAt r 0 (by norm_num)), toU (wordAt r 8 (by norm_num)),
    toU (wordAt r 16 (by norm_num)), toU (wordAt r 24 (by norm_num)), 0, 0, 0, 0, 0, 0⟩

theorem size_label : (Fmt.label 166 0 0).size = 16 := by decide

/-- **The vertex hash is one compression**, on the words read from the byte cells. -/
theorem formatHash_vertex (c l r : Vector (F p) 32) (hc : AllBytes c) (hl : AllBytes l)
    (hr : AllBytes r) :
    Fmt.formatHash 166 0 0 (toBA c) (toBA l ++ toBA r) =
      (compress (vState c) (vBlock l r)).h.bytes 32 := by
  have hfit : Fmt.fit 32 (toBA c) = toBA c := by
    unfold Fmt.fit
    rw [if_pos (by rw [size_toBA])]
    have e := ByteArray.extract_zero_size (b := toBA c)
    rwa [size_toBA] at e
  have hsize : (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)).size = 80 := by
    rw [ByteArray.size_append, ByteArray.size_append, size_label, size_toBA, size_toBA]
  unfold Fmt.formatHash
  rw [hfit, show Fmt.dlen 166 = 32 from rfl]
  unfold Fmt.blake2b
  rw [Salted80.salted80 _ _ _ hsize]
  have hL := size_toBA l
  have hR := size_toBA r
  have hC := size_toBA c
  -- the message words
  have mLab : ∀ k, k + 8 ≤ 16 → load64Plain (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)) k =
      load64Plain (Fmt.label 166 0 0) k := fun k hk =>
    load_append_left _ _ k (by rw [size_label]; exact hk)
  have mL : ∀ q (hq : q + 8 ≤ 32), load64Plain (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)) (16 + q) =
      toU (wordAt l q hq) := fun q hq => by
    rw [← size_label, load_append_right, load_append_left _ _ q (by rw [hL]; exact hq),
      load_toBA l hl q hq]
  have mR : ∀ q (hq : q + 8 ≤ 32), load64Plain (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)) (48 + q) =
      toU (wordAt r q hq) := fun q hq => by
    rw [show 48 + q = (Fmt.label 166 0 0).size + ((toBA l).size + q) by rw [size_label, hL]; omega,
      load_append_right, load_append_right, load_toBA r hr q hq]
  have mZ : ∀ k, 80 ≤ k → load64Plain (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)) k = 0 :=
    fun k hk => load_beyond _ k (by rw [hsize]; exact hk)
  have hblock : MessageBlock.ofBytesPlain (Fmt.label 166 0 0 ++ (toBA l ++ toBA r)) 0 =
      vBlock l r := by
    unfold MessageBlock.ofBytesPlain vBlock
    simp only [Nat.zero_add, Nat.mul_zero, Nat.mul_one]
    rw [mLab 0 (by norm_num), mLab (8 * 1) (by norm_num),
      show 8 * 2 = 16 + 0 from rfl, mL 0 (by norm_num), show 8 * 3 = 16 + 8 from rfl, mL 8 (by norm_num),
      show 8 * 4 = 16 + 16 from rfl, mL 16 (by norm_num), show 8 * 5 = 16 + 24 from rfl,
      mL 24 (by norm_num),
      show 8 * 6 = 48 + 0 from rfl, mR 0 (by norm_num), show 8 * 7 = 48 + 8 from rfl, mR 8 (by norm_num),
      show 8 * 8 = 48 + 16 from rfl, mR 16 (by norm_num), show 8 * 9 = 48 + 24 from rfl,
      mR 24 (by norm_num),
      mZ _ (by norm_num), mZ _ (by norm_num), mZ _ (by norm_num), mZ _ (by norm_num),
      mZ _ (by norm_num), mZ _ (by norm_num)]
    have e0 : load64Plain (Fmt.label 166 0 0) 0 = 166 := by decide
    have e1 : load64Plain (Fmt.label 166 0 0) (8 * 1) = 0 := by decide
    rw [e0, e1]
  have hstate : Salted80.lastState ((toBA c).extract 0 16) ((toBA c).extract 16 32) = vState c := by
    unfold Salted80.lastState firstStateSaltedPlain initParam init0 vState H0
    rw [load_extract _ 0 16 0 (by norm_num) (by omega), load_extract _ 0 16 8 (by norm_num) (by omega),
      load_extract _ 16 32 0 (by norm_num) (by omega), load_extract _ 16 32 8 (by norm_num) (by omega),
      load_toBA c hc 0 (by norm_num), load_toBA c hc 8 (by norm_num),
      load_toBA c hc 16 (by norm_num), load_toBA c hc 24 (by norm_num)]
    simp only [UInt64.xor_zero]
    rfl
  rw [hblock, hstate]

/-- **Store to cells.** The 32-byte digest of a chaining value whose first four words are circuit
words is the byte array of those words' limbs. -/
theorem bytes32_toBA {a b c d : U64 (F p)} (ha : a.Normalized) (hb : b.Normalized)
    (hc : c.Normalized) (hd : d.Normalized) (e f g h : UInt64) :
    (ChainingValue.mk (toU a) (toU b) (toU c) (toU d) e f g h).bytes 32 =
      toBA #v[a.x0, a.x1, a.x2, a.x3, a.x4, a.x5, a.x6, a.x7, b.x0, b.x1, b.x2, b.x3, b.x4, b.x5,
        b.x6, b.x7, c.x0, c.x1, c.x2, c.x3, c.x4, c.x5, c.x6, c.x7, d.x0, d.x1, d.x2, d.x3, d.x4,
        d.x5, d.x6, d.x7] := by
  unfold ChainingValue.bytes ChainingValue.bytes64
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  simp only [data_store64, long8_toU ha, long8_toU hb, long8_toU hc, long8_toU hd]
  apply Array.toList_inj.mp
  have e0 : (ByteArray.emptyWithCapacity 64).data = #[] := rfl
  simp [toBA, long8, e0]

end FlashVerify.Bytes
