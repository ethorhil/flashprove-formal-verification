import FlashVerify.Blake2b.Bytes
import FlashVerify.Gadgets.Lookups
import Fmt.Rules5
import Fmt.Rules6
import Code.Field
import OnBytes.Slice.Field

/-!
# Transcript draws and the test of work

FlashProve's verifier draws challenges from the words of its transcript hashes (`Fmt.Dr`,
`Fmt/Rules6.lean`): a base-field element takes the next word if it is below p (`Fld.tryWord`),
else tries the next, up to six times (`drawFN`). A fixed circuit layout needs fixed word positions,
so `DrawF` **requires the first try to succeed** (word < p). That is sound against `drawFN`
(`drawFN_first`). It is complete except for transcripts where a drawn word is at least p, about
2⁻³² per word; such a transcript has no proof in this layout.

The test of work (`Fmt.passesA`, R5.5): the low w bits of the first word of the test block are 0.
`Work` checks that on byte cells.
-/

namespace FlashVerify.Draw
open FlashVerify.G (toU toU_toNat)
open FlashVerify.Bytes

/-! ## Words of a digest -/

theorem byteAt_toUInt64 (b : ByteArray) (i : Nat) :
    (Fmt.byteAt b i).toUInt64 = Run.Blake2b.byteOrZero b i := by
  unfold Fmt.byteAt Run.Blake2b.byteOrZero
  split <;> rfl

/-- FlashProve's `Fmt.wordAt` is `load64Plain`. -/
theorem wordAt_eq (b : ByteArray) (i : Nat) : Fmt.wordAt b i = Run.Blake2b.load64Plain b i := by
  unfold Fmt.wordAt Run.Blake2b.load64Plain
  simp only [byteAt_toUInt64, UInt64.shiftLeft_zero, Nat.add_zero]

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

/-- **Word `k` of a digest held in 32 byte cells** is the circuit word of cells `8k .. 8k + 7`. -/
theorem digestWord_toBA (v : Vector (F p) 32) (hv : AllBytes v) (k : ℕ) (hk : 8 * k + 8 ≤ 32) :
    Fmt.digestWord (toBA v) k = toU (wordAt v (8 * k) hk) := by
  rw [Fmt.digestWord, wordAt_eq, load_toBA v hv]

/-! ## A base-field draw: the word, if it is below p -/

/-- The Goldilocks prime. -/
abbrev P : ℕ := Code.pGold

instance : Fact (P > 2^16 + 2^8) := ⟨by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num⟩

theorem P_eq : P = 2 ^ 64 - 2 ^ 32 + 1 := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num

/-- The low and high 32 bits of a word, as expressions. -/
def lo32 (w : Var U64 (F P)) : Expression (F P) := w.x0 + w.x1 * 256 + w.x2 * 65536 + w.x3 * 16777216
def hi32 (w : Var U64 (F P)) : Expression (F P) := w.x4 + w.x5 * 256 + w.x6 * 65536 + w.x7 * 16777216

/-- `lo · (1 − d z) = 0` with `d = hi − (2³² − 1)` and `z` witnessed as `d⁻¹`: either the high half
is not all ones, or the low half is 0. That is: the word is below p = 2⁶⁴ − 2³² + 1. -/
def drawMain (w : Var U64 (F P)) : Circuit (F P) (Expression (F P)) := do
  let d := hi32 w - 4294967295
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr d) : field (Witgen.FExpr (F P)))
  assertZero (lo32 w * (1 - d * z))
  return lo32 w + hi32 w * 4294967296

instance drawElaborated : ElaboratedCircuit (F P) U64 field drawMain := by
  elaborate_circuit

def DrawSpec (w : U64 (F P)) (x : field (F P)) : Prop := (toU w).toNat < P ∧ x.val = (toU w).toNat

/-- Four byte cells as a natural number below 2³². -/
theorem cast4 {a b c d : F P} : a + b * 256 + c * 65536 + d * 16777216 =
    ((a.val + b.val * 256 + c.val * 65536 + d.val * 16777216 : ℕ) : F P) := by
  push_cast [ZMod.natCast_zmod_val]; rfl

theorem val_cast_lt {n : ℕ} (h : n < P) : ((n : ℕ) : F P).val = n := ZMod.val_natCast_of_lt h

/-- The arithmetic of `drawMain`, on values. -/
theorem draw_math {a0 a1 a2 a3 a4 a5 a6 a7 z : F P}
    (hn : (⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ : U64 (F P)).Normalized)
    (h : (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216) *
      (1 - (a4 + a5 * 256 + a6 * 65536 + a7 * 16777216 - 4294967295) * z) = 0) :
    DrawSpec ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
      (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216 +
        (a4 + a5 * 256 + a6 * 65536 + a7 * 16777216) * 4294967296) := by
  have hv := toU_toNat hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp only [U64.value] at hv
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 hv
  rw [cast4, cast4] at h ⊢
  set L := a0.val + a1.val * 256 + a2.val * 65536 + a3.val * 16777216 with hLdef
  set H := a4.val + a5.val * 256 + a6.val * 65536 + a7.val * 16777216 with hHdef
  have hP := P_eq
  have hL : L < 2 ^ 32 := by omega
  have hH : H < 2 ^ 32 := by omega
  have hw : (toU ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩).toNat = L + 2 ^ 32 * H := by rw [hv]; omega
  have hlt : L + 2 ^ 32 * H < P := by
    rcases mul_eq_zero.mp h with hz | hz
    · have : L = 0 := by have := congrArg ZMod.val hz; rwa [val_cast_lt (by omega), ZMod.val_zero] at this
      omega
    · have hne : H ≠ 4294967295 := by
        intro hH1
        rw [hH1] at hz
        norm_num at hz
      omega
  refine ⟨hw ▸ hlt, ?_⟩
  rw [hw, show ((L : ℕ) : F P) + ((H : ℕ) : F P) * 4294967296 = ((L + 2 ^ 32 * H : ℕ) : F P) by
    push_cast; ring, val_cast_lt hlt]

theorem draw_soundness : Soundness (F P) drawMain U64.Normalized DrawSpec := by
  circuit_proof_start [drawMain, lo32, hi32]
  rcases input with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := h_input
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at h_holds ⊢
  exact draw_math h_assumptions h_holds

/-- The completeness arithmetic: with `z = d⁻¹`, an honest word below p satisfies the constraint. -/
theorem draw_complete_math {a0 a1 a2 a3 a4 a5 a6 a7 : F P}
    (hn : (⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ : U64 (F P)).Normalized)
    (hlt : (toU ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩).toNat < P) :
    (a0 + a1 * 256 + a2 * 65536 + a3 * 16777216) *
      (1 - (a4 + a5 * 256 + a6 * 65536 + a7 * 16777216 - 4294967295) *
        (a4 + a5 * 256 + a6 * 65536 + a7 * 16777216 - 4294967295)⁻¹) = 0 := by
  have hv := toU_toNat hn
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hn
  simp only [U64.value] at hv
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 hv
  rw [cast4, cast4]
  set L := a0.val + a1.val * 256 + a2.val * 65536 + a3.val * 16777216 with hLdef
  set H := a4.val + a5.val * 256 + a6.val * 65536 + a7.val * 16777216 with hHdef
  have hP := P_eq
  by_cases hd : ((H : ℕ) : F P) - 4294967295 = 0
  · have hH1 : H = 4294967295 := by
      have e : ((H : ℕ) : F P) = ((4294967295 : ℕ) : F P) := by rw [sub_eq_zero] at hd; rw [hd]; norm_num
      have := congrArg ZMod.val e
      rwa [val_cast_lt (by omega), val_cast_lt (by omega)] at this
    have hL0 : L = 0 := by omega
    rw [hL0]; simp
  · rw [mul_inv_cancel₀ hd, sub_self, mul_zero]

/-- **A base-field draw.** Soundness assumes only that the eight cells are bytes; its spec says the
word is below p and the output is that word. Completeness needs an honest word below p. -/
def DrawF : GeneralFormalCircuit (F P) U64 field where
  main := drawMain
  Assumptions w _ := w.Normalized
  Spec w x _ := DrawSpec w x
  ProverAssumptions w _ _ := w.Normalized ∧ (toU w).toNat < P
  soundness := by
    circuit_proof_start [drawMain, lo32, hi32]
    rcases input with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := h_input
    rw [e0, e1, e2, e3, e4, e5, e6, e7] at h_holds ⊢
    exact draw_math h_assumptions h_holds
  completeness := by
    circuit_proof_start [drawMain, lo32, hi32]
    rcases input with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := h_input
    obtain ⟨hn, hlt⟩ := h_assumptions
    simp only [e0, e1, e2, e3, e4, e5, e6, e7] at h_env ⊢
    rw [h_env]
    exact draw_complete_math hn hlt

/-! ## Against FlashProve's draws -/

/-- A word below p passes `Fld.tryWord` at the second field unchanged. -/
theorem tryWord_of_lt {w : UInt64} (h : w.toNat < P) : Fmt.Fld.tryWord .two w = some w := by
  have : w.toNat < Fmt.Fld.two.p := by rw [OnBytes.Slice.two_p]; exact h
  simp [Fmt.Fld.tryWord, this]

/-- **The first try succeeds**: if the next word is below p, `drawFN` takes it and moves one word. -/
theorem drawFN_first (r : Fmt.Row) (c n : ℕ) (h : (r c).toNat < P) :
    Fmt.drawFN .two (n + 1) r c = (r c, c + 1) := by
  simp only [Fmt.drawFN, Fmt.Dr.bind, Fmt.Dr.word, tryWord_of_lt h, Fmt.Dr.pure]

/-- So `drawF` (six tries) is the next word, one word on. -/
theorem drawF_first (r : Fmt.Row) (c : ℕ) (h : (r c).toNat < P) :
    Fmt.drawF .two r c = (r c, c + 1) := drawFN_first r c 5 h

/-- An element of E from three accepted words. -/
theorem drawE_first (r : Fmt.Row) (c : ℕ) (h0 : (r c).toNat < P) (h1 : (r (c + 1)).toNat < P)
    (h2 : (r (c + 2)).toNat < P) : Fmt.drawE .two r c = ((r c, r (c + 1), r (c + 2)), c + 3) := by
  simp only [Fmt.drawE, Fmt.Dr.bind, drawF_first r c h0, drawF_first r (c + 1) h1,
    drawF_first r (c + 1 + 1) h2, Fmt.Dr.pure]

/-- **A non-zero element of E**: if the first draw is not zero, `drawNZ` takes it. (In the circuit,
`E3.Inv` on the drawn element proves it is not zero.) -/
theorem drawNZ_first (r : Fmt.Row) (c : ℕ) (h0 : (r c).toNat < P) (h1 : (r (c + 1)).toNat < P)
    (h2 : (r (c + 2)).toNat < P) (hnz : (r c, r (c + 1), r (c + 2)) ≠ (0, 0, 0)) :
    Fmt.drawNZ .two r c = ((r c, r (c + 1), r (c + 2)), c + 3) := by
  simp only [Fmt.drawNZ, Fmt.Dr.bind, drawE_first r c h0 h1 h2, if_neg hnz, Fmt.Dr.pure]

/-- **A position below 2^k** is the low k bits of the next word. -/
theorem drawPos_eq (k : ℕ) (r : Fmt.Row) (c : ℕ) :
    Fmt.drawPos k r c = ((r c).toNat % 2 ^ k, c + 1) := rfl

/-- The low 32 bits of a circuit word are its low four byte cells. -/
theorem toU_mod32 {x : U64 (F P)} (hx : x.Normalized) :
    (toU x).toNat % 2 ^ 32 = x.x0.val + x.x1.val * 256 + x.x2.val * 65536 + x.x3.val * 16777216 := by
  rw [toU_toNat hx]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [U64.value]
  omega

/-! ## The test of work -/

section Work
variable {q : ℕ} [Fact q.Prime] [Fact (q > 2^16 + 2^8)]

/-- The low `w` bits of a word are 0: the bytes below `w / 8` are 0, and byte `w / 8` is
`2^(w % 8) · k` for a byte `k` (range-checked through the `bytes` lookup). -/
def workMain (w : ℕ) (x : Var U64 (F q)) : Circuit (F q) Unit := do
  let b : Vector (Expression (F q)) 8 := #v[x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]
  Circuit.forEach (b.take (w / 8)) fun e => assertZero e
  let bf := b[w / 8]!
  let k : Expression (F q) ← witness
    ((bf.val >>> (UInt64.ofNat (w % 8) : Witgen.U64Expr (F q))).toField : field (Witgen.FExpr (F q)))
  assertZero (bf - ((2 ^ (w % 8) : ℕ) : F q) * k)
  bytes.channel.pull k

instance workElaborated (w : ℕ) : ElaboratedCircuit (F q) U64 unit (workMain w) := by
  elaborate_circuit

/-- FlashProve's test of work on the word (`Fmt.passesA`: `wordAt … 0 % 2^w = 0`). -/
def WorkSpec (w : ℕ) (x : U64 (F q)) : Prop := (toU x).toNat % 2 ^ w = 0

/-- A byte that is `c` times a byte-range cell, as natural numbers. -/
theorem byte_eq_mul {a k : F q} (c : ℕ) (hc : c ≤ 256) (hk : k.val < 256)
    (h : a - ((c : ℕ) : F q) * k = 0) : a.val = c * k.val := by
  have hq : (2^16 + 2^8 : ℕ) < q := (inferInstance : Fact (q > 2^16 + 2^8)).out
  rw [sub_eq_zero] at h
  rw [h, ← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.val_natCast_of_lt (by nlinarith),
    ZMod.natCast_zmod_val]

omit [Fact q.Prime] [Fact (q > 2^16 + 2^8)] in
theorem val_zero_of {a : F q} (h : a = 0) : a.val = 0 := by rw [h, ZMod.val_zero]

theorem work_soundness (w : ℕ) (hw : w = 20 ∨ w = 28 ∨ w = 32) :
    FormalAssertion.Soundness (F q) (workMain w) U64.Normalized (WorkSpec w) := by
  rcases hw with rfl | rfl | rfl
  all_goals
    circuit_proof_start [workMain, bytes]
    rcases input with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := h_input
    have hv := toU_toNat h_assumptions
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h_assumptions
    simp only [U64.value] at hv
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 hv
    obtain ⟨hz, hk, hkr⟩ := h_holds
    simp only [WorkSpec, hv]
  · have z0 := hz ⟨0, by norm_num⟩
    have z1 := hz ⟨1, by norm_num⟩
    simp [e0, e1] at z0 z1 hk
    simp only [e2] at hk
    have := byte_eq_mul 16 (by norm_num) hkr (by simpa using hk)
    rw [val_zero_of z0, val_zero_of z1]
    omega
  · have z0 := hz ⟨0, by norm_num⟩
    have z1 := hz ⟨1, by norm_num⟩
    have z2 := hz ⟨2, by norm_num⟩
    simp [e0, e1, e2] at z0 z1 z2 hk
    simp only [e3] at hk
    have := byte_eq_mul 16 (by norm_num) hkr (by simpa using hk)
    rw [val_zero_of z0, val_zero_of z1, val_zero_of z2]
    omega
  · have z0 := hz ⟨0, by norm_num⟩
    have z1 := hz ⟨1, by norm_num⟩
    have z2 := hz ⟨2, by norm_num⟩
    have z3 := hz ⟨3, by norm_num⟩
    simp [e0, e1, e2, e3] at z0 z1 z2 z3
    rw [val_zero_of z0, val_zero_of z1, val_zero_of z2, val_zero_of z3]
    omega

omit [Fact q.Prime] [Fact (q > 2^16 + 2^8)] in
theorem zero_of_val {a : F q} (h : a.val = 0) : a = 0 := (ZMod.val_eq_zero a).mp h

omit [Fact (q > 2^16 + 2^8)] in
theorem sub_mul_div {a : F q} (c : ℕ) (h : a.val % c = 0) :
    a - ((c : ℕ) : F q) * ((a.val / c : ℕ) : F q) = 0 := by
  rw [sub_eq_zero, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h),
    ZMod.natCast_zmod_val]

theorem val_small {n : ℕ} (h : n < 256) : ((n : ℕ) : F q).val = n := by
  have hq : (2^16 + 2^8 : ℕ) < q := (inferInstance : Fact (q > 2^16 + 2^8)).out
  exact ZMod.val_natCast_of_lt (by omega)

theorem work_completeness (w : ℕ) (hw : w = 20 ∨ w = 28 ∨ w = 32) :
    FormalAssertion.Completeness (F q) (workMain w) U64.Normalized (WorkSpec w) := by
  rcases hw with rfl | rfl | rfl
  all_goals
    circuit_proof_start [workMain, bytes]
    rcases input with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
    simp only [circuit_norm, explicit_provable_type, U64.mk.injEq] at h_input
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := h_input
    have hv := toU_toNat h_assumptions
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h_assumptions
    simp only [U64.value] at hv
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 hv
    simp only [WorkSpec, hv] at h_spec
    norm_num at h_env ⊢
  · simp only [e2, Nat.shiftRight_eq_div_pow] at h_env
    rw [h_env]
    refine ⟨?_, by simpa [e2] using sub_mul_div (a := a2) 16 (by omega), by rw [val_small (by omega)]; omega⟩
    intro i; fin_cases i
    · simpa [e0] using zero_of_val (a := a0) (by omega)
    · simpa [e1] using zero_of_val (a := a1) (by omega)
  · simp only [e3, Nat.shiftRight_eq_div_pow] at h_env
    rw [h_env]
    refine ⟨?_, by simpa [e3] using sub_mul_div (a := a3) 16 (by omega), by rw [val_small (by omega)]; omega⟩
    intro i; fin_cases i
    · simpa [e0] using zero_of_val (a := a0) (by omega)
    · simpa [e1] using zero_of_val (a := a1) (by omega)
    · simpa [e2] using zero_of_val (a := a2) (by omega)
  · simp only [e4] at h_env
    rw [h_env]
    refine ⟨?_, by simp [e4], by rw [val_small (by omega)]; omega⟩
    intro i; fin_cases i
    · simpa [e0] using zero_of_val (a := a0) (by omega)
    · simpa [e1] using zero_of_val (a := a1) (by omega)
    · simpa [e2] using zero_of_val (a := a2) (by omega)
    · simpa [e3] using zero_of_val (a := a3) (by omega)

/-- **The test of work** for the bit counts of the full-size plan (20, 28, 32). -/
def Work (w : ℕ) (hw : w = 20 ∨ w = 28 ∨ w = 32) : FormalAssertion (F q) U64 where
  main := workMain w
  Assumptions := U64.Normalized
  Spec := WorkSpec w
  soundness := work_soundness w hw
  completeness := work_completeness w hw

omit [Fact q.Prime] [Fact (q > 2^16 + 2^8)] in
/-- Against FlashProve's `passesA`: if the first word of the test block is the checked word, the
test passes. -/
theorem passesA_of_spec {w : ℕ} {x : U64 (F q)} (bs : Array ByteArray)
    (hword : Fmt.wordAt (bs.getD 0 ByteArray.empty) 0 = toU x) (h : WorkSpec w x) :
    Fmt.passesA w bs = true := by
  unfold Fmt.passesA
  rw [hword]
  simp [WorkSpec] at h
  simp [h]

end Work

end FlashVerify.Draw
