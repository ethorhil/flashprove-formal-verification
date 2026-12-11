import FlashVerify.Lane.Batch.K10Checks
import FlashVerify.Lane.Enc.Rows
import FlashVerify.Transcript.Positions

/-!
# K10-C: the `closeShapeB` check row on the shape cells (circuit, sound and complete)

The row asserts `ShapeOk` (K10Checks.lean) on the shape cells `ShapeCells n` (K10Cells.lean), at the
closing's constants `K = P.k`, `R = P.rows` and the plan's member count `n = m + 1`:

* every equation of `ShapeOk` is one `assertZero` (no cell);
* a Bool or an "either" clause is one product constraint (no cell);
* `0 < x` / `x = 0` reads `IsZeroField` (2 cells);
* every `≤` is `Le` (`a < 2^32`, `d = b − a`, `d < 2^32`: 65 cells), on operands range-checked to
  32 bits where a sum could wrap; `id < nOrc` is Enc.Rows' `Lt` (`a` range-checked, so `id`
  cannot wrap);
* `2^gh` is the one-hot selector `Sel` over `0 … K` (`K + 1` cells), which also gives `gh ≤ K`;
* "some member folds" is `(∑ folded_i) · inv = 1` (1 cell).

**Circuits** (`GeneralFormalCircuit`s): `Le`, `memC K` (spec `MemSpec`: `MemOkB` at `2^K` and `pw`,
`id < nOrc`, `id ≠ m`, `kept` a Bool, output `mfThere`), `Sel K` (spec: `gh = j`, output `2^j`,
`j ≤ K`), and the row `shapeC P m` (spec `ShapeOk P (absShape x)`). Soundness for any cells at
constants with `K < 32`, `R, m + 1 < 2^32` (`ConstOk`); completeness for cells meeting `ShapeOk`,
`ShapeWF` (true at every cut, `shape_wf_of_rel`) and `ShapeSmall` (the numbers the range checks
read below `2^32`, `nOrc ≤ 2^32`).

**At chunk D's cut:** `shape_row_sound` (cut relation + row constraints ⇒ upstream's
`closeShapeB P (recOf s) = true`) and `shape_row_complete` (`closeShapeB` yes + small numbers ⇒
the row's prover assumptions).

**Measured** (CLean's `localLength`, proved: `le_length` 65, `mem_length` 328, `shape_length`):
the row at `n` members costs `K + 132 + 328 n` cells. At the stored closings `K ∈ {7, 8}`
(`K10Kind.pars_closed`); with ~15 members per closing group (contract.md 16.1, an estimate, not
decided here) that is ~5.06k cells per link, ~126k over the 25 closings.

**Not done here:** wiring `shape_row_sound` into `StepDuty` in place of `BeforeD.shape`
(K10Chunk.lean).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10ShapeRow

open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)
open FlashVerify.Lane.Enc.Rows (Lt LtSpec)
open FlashVerify.Lane.Batch.K10Cells
open FlashVerify.Lane.Batch.K10Checks

/-! ## 1. `a ≤ b` on cells -/

structure LeIn (F : Type) where
  a : F
  b : F
deriving ProvableStruct

/-- `a ≤ b`: range-check `a` (32 bits), witness `d = b − a`, range-check `d` (32 bits), assert
`b − a − d = 0`. -/
def leMain (x : Var LeIn (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) ← witness (Witgen.FExpr.expr (x.b - x.a) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) d
  assertZero (x.b - x.a - d)

instance leElaborated : ElaboratedCircuit (F P) LeIn unit leMain := by
  elaborate_circuit

theorem le_length (x : Var LeIn (F P)) (i : ℕ) : (leMain x).localLength i = 65 := by
  simp [leMain, circuit_norm, Gadgets.ToBits.rangeCheck, Gadgets.toBits]

/-- The spec: `a` is a 32-bit number at most `b`. -/
def LeSpec (x : LeIn (F P)) : Prop := x.a.val < 2 ^ 32 ∧ x.a.val ≤ x.b.val

theorem le_math {a b d : F P} (ha : a.val < 2 ^ 32) (hd : d.val < 2 ^ 32) (h : b - a - d = 0) :
    a.val ≤ b.val := by
  have e : b = ((a.val + d.val : ℕ) : F P) := by
    have : b = a + d := by linear_combination h
    rw [this]; push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem le_soundness :
    GeneralFormalCircuit.Soundness (Input := LeIn) (Output := unit) (F P) leMain (fun _ _ => True)
      (fun x _ _ => LeSpec x) := by
  circuit_proof_start [leMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨ha, hd, h⟩ := h_holds
  exact ⟨ha, le_math ha hd h⟩

theorem le_complete_math {a b : F P} (hab : a.val ≤ b.val) (hb : b.val < 2 ^ 32) :
    (b - a).val < 2 ^ 32 := by
  have e : b - a = ((b.val - a.val : ℕ) : F P) := by
    rw [Nat.cast_sub hab]
    simp [ZMod.natCast_val, ZMod.cast_id']
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem le_completeness :
    GeneralFormalCircuit.Completeness (Input := LeIn) (Output := unit) (F P) leMain
      (fun x _ _ => LeSpec x ∧ x.b.val < 2 ^ 32) (fun x _ _ => LeSpec x) := by
  circuit_proof_start [leMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨⟨ha, hab⟩, hb⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨ha, le_complete_math hab hb, by ring⟩, ha, hab⟩

/-- **`a ≤ b` on cells** (`a` below `2^32`); complete where also `b < 2^32`. -/
def Le : GeneralFormalCircuit (F P) LeIn unit where
  main := leMain
  elaborated := leElaborated
  Assumptions _ _ := True
  Spec x _ _ := LeSpec x
  ProverAssumptions x _ _ := LeSpec x ∧ x.b.val < 2 ^ 32
  ProverSpec x _ _ := LeSpec x
  soundness := le_soundness
  completeness := le_completeness

/-- `z = [x = 0]` (as CLean's `IsZeroField`: witness `inv = x⁻¹`, `z = 1 − x·inv`, `x·z = 0`;
2 cells). -/
def isZero (x : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  let inv : Expression (F P) ← witness (Witgen.FExpr.inv (Witgen.FExpr.expr x) :
    field (Witgen.FExpr (F P)))
  let z : Expression (F P) ← witness (Witgen.FExpr.expr (1 - x * inv) : field (Witgen.FExpr (F P)))
  assertZero (z - (1 - x * inv))
  assertZero (x * z)
  return z

/-! ## 2. One member's row -/

/-- A member's cells and the numbers it is compared with. -/
structure MemIn (F : Type) where
  id : F
  there : F
  mainRows : F
  maskRows : F
  code : F
  maskCode : F
  kept : F
  mfThere : F
  mf : F
  kfThere : F
  kf : F
  vcode : F
  vmaskCode : F
  pw : F
  nOrc : F
  m : F
deriving ProvableStruct

/-- **One member's row** (`MemOkB` at `2^K` and `pw`; the member is an oracle of the
statement and not the fresh mask). Returns the member's folded bit (`mfThere`). -/
def memMain (K : ℕ) (x : Var MemIn (F P)) : Circuit (F P) (Expression (F P)) := do
  assertZero (x.there - 1)
  assertZero (x.mainRows * (x.code - x.vcode))
  assertZero (x.maskRows * (x.maskCode - x.vmaskCode))
  assertZero (x.kept * (x.kept - 1))
  assertZero (x.mfThere * (x.mfThere - 1))
  assertZero (x.kfThere * (x.kfThere - 1))
  let z ← isZero x.mainRows
  assertZero (x.mfThere - (1 - z) * (1 - x.kept))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.mf
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.mainRows
  Le ⟨x.mfThere * (x.mf + x.mainRows), Expression.const ((2 ^ K : ℕ) : F P)⟩
  let zm ← isZero x.maskRows
  assertZero (x.kfThere * zm)
  assertZero ((1 - x.kfThere) * x.maskRows)
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.kf
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.maskRows
  Le ⟨x.kfThere * (x.kf + x.maskRows), x.pw⟩
  Lt ⟨x.id, x.nOrc⟩
  let inv : Expression (F P) ← witness (Witgen.FExpr.inv (Witgen.FExpr.expr (x.id - x.m)) :
    field (Witgen.FExpr (F P)))
  assertZero ((x.id - x.m) * inv - 1)
  return x.mfThere

instance memElaborated (K : ℕ) : ElaboratedCircuit (F P) MemIn field (memMain K) := by
  elaborate_circuit

/-- **Measured: one member costs 328 cells.** -/
theorem mem_length (K : ℕ) (x : Var MemIn (F P)) (i : ℕ) : (memMain K x).localLength i = 328 := by
  simp [memMain, Le, Lt, isZero, circuit_norm, Gadgets.ToBits.rangeCheck,
    Gadgets.toBits]

/-- A member's input read as numbers. -/
def absIn (x : MemIn (F P)) : MemV :=
  ⟨x.id.val, x.there.val, x.mainRows.val, x.maskRows.val, x.code.val, x.maskCode.val, x.kept.val,
    x.mfThere.val, x.mf.val, x.kfThere.val, x.kf.val⟩

/-- **The member's spec**: `MemOkB` at the fold's codes, `2^K` and `pw`; an oracle of the statement
(`id < nOrc`) other than the fresh mask; `kept` a Bool; the output is `mfThere`. -/
def MemPre (K : ℕ) (x : MemIn (F P)) : Prop :=
  MemOkB x.vcode.val x.vmaskCode.val (2 ^ K) x.pw.val (absIn x) ∧ x.id.val < x.nOrc.val ∧
    x.id.val ≠ x.m.val ∧ x.kept.val ≤ 1

/-- The member's spec with its output. -/
def MemSpec (K : ℕ) (x : MemIn (F P)) (out : F P) : Prop := MemPre K x ∧ out = x.mfThere

/-- The member's numbers that completeness needs small. -/
def MemSmall (x : MemIn (F P)) : Prop :=
  x.mf.val < 2 ^ 32 ∧ x.mainRows.val < 2 ^ 32 ∧ x.kf.val < 2 ^ 32 ∧ x.maskRows.val < 2 ^ 32 ∧
    x.pw.val < 2 ^ 32 ∧ x.nOrc.val ≤ 2 ^ 32

/-! Value-level facts the member and row proofs use. -/

theorem val_one' : (1 : F P).val = 1 := by
  haveI : Fact (1 < P) := ⟨by rw [P_eq]; norm_num⟩
  exact ZMod.val_one P

theorem val_of_one {x : F P} (h : x - 1 = 0) : x.val = 1 := by rw [sub_eq_zero.1 h, val_one']

theorem bool_of {x : F P} (h : x * (x - 1) = 0) : x = 0 ∨ x = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

theorem val_le_one_of {x : F P} (h : x * (x - 1) = 0) : x.val ≤ 1 := by
  rcases bool_of h with h | h <;> simp [h, val_one']

theorem val_eq_of {a b : F P} (h : a - b = 0) : a.val = b.val := by rw [sub_eq_zero.1 h]

theorem eq_of_val {a b : F P} (h : a.val = b.val) : a = b := ZMod.val_injective P h

theorem val_pos_of_ne {x : F P} (h : x ≠ 0) : 0 < x.val := by
  rcases Nat.eq_zero_or_pos x.val with h0 | h0
  · exact absurd ((ZMod.val_eq_zero x).1 h0) h
  · exact h0

theorem val_add32 {a b : F P} (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (a + b).val = a.val + b.val := by
  have hP := P_eq
  exact ZMod.val_add_of_lt (by omega)

theorem val_cast_lt {a : ℕ} (h : a < 2 ^ 33) : ((a : ℕ) : F P).val = a := by
  have hP := P_eq
  exact ZMod.val_natCast_of_lt (by omega)

theorem val_pow {K : ℕ} (hK : K < 32) : (((2 ^ K : ℕ) : ℕ) : F P).val = 2 ^ K :=
  ZMod.val_natCast_of_lt (pow_lt_P (by omega))

/-- **The member's soundness, on values.** -/
theorem mem_math {K : ℕ} (hK : K < 32) {x : MemIn (F P)} {i1 z i2 zm inv : F P}
    (h1 : x.there - 1 = 0) (h2 : x.mainRows * (x.code - x.vcode) = 0)
    (h3 : x.maskRows * (x.maskCode - x.vmaskCode) = 0) (h4 : x.kept * (x.kept - 1) = 0)
    (h5 : x.mfThere * (x.mfThere - 1) = 0) (h6 : x.kfThere * (x.kfThere - 1) = 0)
    (h7 : z - (1 - x.mainRows * i1) = 0) (h8 : x.mainRows * z = 0)
    (h9 : x.mfThere - (1 - z) * (1 - x.kept) = 0)
    (h10 : x.mf.val < 2 ^ 32) (h11 : x.mainRows.val < 2 ^ 32)
    (h12 : LeSpec ⟨x.mfThere * (x.mf + x.mainRows), ((2 ^ K : ℕ) : F P)⟩)
    (h13 : zm - (1 - x.maskRows * i2) = 0) (_h14 : x.maskRows * zm = 0)
    (h15 : x.kfThere * zm = 0) (h16 : (1 - x.kfThere) * x.maskRows = 0)
    (h17 : x.kf.val < 2 ^ 32) (h18 : x.maskRows.val < 2 ^ 32)
    (h19 : LeSpec ⟨x.kfThere * (x.kf + x.maskRows), x.pw⟩)
    (h20 : LtSpec ⟨x.id, x.nOrc⟩) (h21 : (x.id - x.m) * inv - 1 = 0) :
    MemSpec K x x.mfThere := by
  have one_ne : (1 : F P) ≠ 0 := one_ne_zero
  refine ⟨⟨⟨val_of_one h1, ?_, ?_, ?_, ?_⟩, h20.2, ?_, val_le_one_of h4⟩, rfl⟩
  · rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl ((ZMod.val_eq_zero _).2 h)
    · exact Or.inr (val_eq_of h)
  · rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl ((ZMod.val_eq_zero _).2 h)
    · exact Or.inr (val_eq_of h)
  · rcases bool_of h5 with hm | hm
    · refine Or.inr ⟨by simp [absIn, hm], ?_⟩
      rintro ⟨hp, hk⟩
      have hr : x.mainRows ≠ 0 := fun e => by simp [absIn, e] at hp
      have hz : z = 0 := (mul_eq_zero.1 h8).resolve_left hr
      have hk' : x.kept = 0 := (ZMod.val_eq_zero _).1 hk
      rw [hm, hz, hk'] at h9
      exact one_ne (by linear_combination -h9)
    · have hr : x.mainRows ≠ 0 := by
        intro e
        rw [e] at h7
        rw [hm, show z = 1 by linear_combination h7] at h9
        exact one_ne (by linear_combination h9)
      have hz : z = 0 := (mul_eq_zero.1 h8).resolve_left hr
      have hk : x.kept = 0 := by rw [hm, hz] at h9; linear_combination h9
      refine Or.inl ⟨by simp [absIn, hm, val_one'], ⟨val_pos_of_ne hr, by simp [absIn, hk]⟩, ?_⟩
      have := h12.2
      simp only [hm, one_mul, val_add32 h10 h11, val_pow hK] at this
      exact this
  · rcases bool_of h6 with hk | hk
    · refine Or.inr ⟨by simp [absIn, hk], ?_⟩
      rw [hk, sub_zero, one_mul] at h16
      simp [absIn, h16]
    · have hz : zm = 0 := by rw [hk, one_mul] at h15; exact h15
      have hr : x.maskRows ≠ 0 := by
        intro e
        rw [e, hz] at h13
        exact one_ne (by linear_combination -h13)
      refine Or.inl ⟨by simp [absIn, hk, val_one'], val_pos_of_ne hr, ?_⟩
      have := h19.2
      simp only [hk, one_mul, val_add32 h17 h18] at this
      exact this
  · intro e
    rw [eq_of_val e, sub_self, zero_mul] at h21
    exact one_ne (by linear_combination -h21)

theorem mem_soundness (K : ℕ) :
    GeneralFormalCircuit.Soundness (Input := MemIn) (Output := field) (F P) (memMain K)
      (fun _ _ => K < 32) (fun x out _ => MemSpec K x out) := by
  circuit_proof_start [memMain, isZero, Le, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21⟩ := h_holds
  exact mem_math h_assumptions h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
    h20 h21

theorem eq_one_of_val {x : F P} (h : x.val = 1) : x = 1 := eq_of_val (h.trans val_one'.symm)

theorem bool_of_val {x : F P} (h : x.val ≤ 1) : x * (x - 1) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · rw [(ZMod.val_eq_zero x).1 h]; ring
  · rw [eq_one_of_val h]; ring

theorem isZ_mul (x : F P) : x * (1 - x * x⁻¹) = 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [mul_inv_cancel₀ h]; ring

theorem isZ_ne {x : F P} (h : x ≠ 0) : 1 - x * x⁻¹ = 0 := by rw [mul_inv_cancel₀ h]; ring

theorem prod_of_or {a b c : F P} (h : a.val = 0 ∨ b.val = c.val) : a * (b - c) = 0 := by
  rcases h with h | h
  · rw [(ZMod.val_eq_zero a).1 h, zero_mul]
  · rw [eq_of_val h, sub_self, mul_zero]

/-- **The member's completeness, on values** (the constraints that are not sub-circuits). -/
theorem mem_cmath {K : ℕ} (hK : K < 32) {x : MemIn (F P)} (hp : MemPre K x) (hs : MemSmall x) :
    x.there - 1 = 0 ∧ x.mainRows * (x.code - x.vcode) = 0 ∧
    x.maskRows * (x.maskCode - x.vmaskCode) = 0 ∧ x.kept * (x.kept - 1) = 0 ∧
    x.mfThere * (x.mfThere - 1) = 0 ∧ x.kfThere * (x.kfThere - 1) = 0 ∧
    x.mfThere - (1 - (1 - x.mainRows * x.mainRows⁻¹)) * (1 - x.kept) = 0 ∧
    (LeSpec ⟨x.mfThere * (x.mf + x.mainRows), ((2 ^ K : ℕ) : F P)⟩ ∧
      (((2 ^ K : ℕ) : ℕ) : F P).val < 2 ^ 32) ∧
    x.kfThere * (1 - x.maskRows * x.maskRows⁻¹) = 0 ∧ (1 - x.kfThere) * x.maskRows = 0 ∧
    (LeSpec ⟨x.kfThere * (x.kf + x.maskRows), x.pw⟩ ∧ x.pw.val < 2 ^ 32) ∧
    (LtSpec ⟨x.id, x.nOrc⟩ ∧ x.nOrc.val ≤ 2 ^ 32) ∧ (x.id - x.m) * (x.id - x.m)⁻¹ - 1 = 0 := by
  obtain ⟨⟨hth, hc, hmc, hmf, hkf⟩, hid, hm, hk⟩ := hp
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have pK : 2 ^ K < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hK
  have hP := P_eq
  simp only [absIn] at hth hc hmc hmf hkf
  refine ⟨by rw [eq_one_of_val hth]; ring, prod_of_or hc, prod_of_or hmc, bool_of_val hk, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ⟨⟨?_, hid⟩, s6⟩, ?_⟩
  · rcases hmf with ⟨h, -⟩ | ⟨h, -⟩ <;> exact bool_of_val (by omega)
  · rcases hkf with ⟨h, -⟩ | ⟨h, -⟩ <;> exact bool_of_val (by omega)
  · rcases hmf with ⟨h, ⟨hr, hk0⟩, -⟩ | ⟨h, hn⟩
    · have hr' : x.mainRows ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hr; omega
      rw [eq_one_of_val h, (ZMod.val_eq_zero _).1 hk0, mul_inv_cancel₀ hr']; ring
    · rw [(ZMod.val_eq_zero _).1 h]
      by_cases hr : x.mainRows = 0
      · simp [hr]
      · have hk1 : x.kept = 1 := by
          have : x.kept.val ≠ 0 := fun e => hn ⟨val_pos_of_ne hr, e⟩
          exact eq_one_of_val (by omega)
        rw [hk1]; ring
  · simp only [LeSpec]
    rw [val_pow hK]
    rcases hmf with ⟨h, -, hb⟩ | ⟨h, -⟩
    · rw [eq_one_of_val h, one_mul, val_add32 s1 s2]
      exact ⟨⟨by omega, hb⟩, pK⟩
    · rw [(ZMod.val_eq_zero _).1 h, zero_mul, ZMod.val_zero]
      exact ⟨⟨by norm_num, Nat.zero_le _⟩, pK⟩
  · rcases hkf with ⟨h, hr, -⟩ | ⟨h, -⟩
    · have hr' : x.maskRows ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hr; omega
      rw [isZ_ne hr', mul_zero]
    · rw [(ZMod.val_eq_zero _).1 h, zero_mul]
  · rcases hkf with ⟨h, -⟩ | ⟨-, h⟩
    · rw [eq_one_of_val h, sub_self, zero_mul]
    · rw [(ZMod.val_eq_zero _).1 h, mul_zero]
  · refine ⟨?_, s5⟩
    simp only [LeSpec]
    rcases hkf with ⟨h, -, hb⟩ | ⟨h, -⟩
    · rw [eq_one_of_val h, one_mul, val_add32 s3 s4]
      exact ⟨by omega, hb⟩
    · rw [(ZMod.val_eq_zero _).1 h, zero_mul, ZMod.val_zero]
      exact ⟨by omega, by omega⟩
  · show x.id.val < 2 ^ 32
    omega
  · have : x.id - x.m ≠ 0 := fun e => hm (val_eq_of e)
    rw [mul_inv_cancel₀ this, sub_self]

theorem mem_completeness (K : ℕ) :
    GeneralFormalCircuit.Completeness (Input := MemIn) (Output := field) (F P) (memMain K)
      (fun x _ _ => MemPre K x ∧ MemSmall x ∧ K < 32) (fun x out _ => MemSpec K x out) := by
  circuit_proof_start [memMain, isZero, Le, Lt, Gadgets.ToBits.rangeCheck]
  obtain ⟨hp, hs, hK⟩ := h_assumptions
  obtain ⟨e0, e1, -, e3, e4, -, -, e7⟩ := h_env
  simp only [Nat.add_assoc, Nat.reduceAdd] at e0 e1 e3 e4 e7 ⊢
  rw [e1, e0, e4, e3, e7]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := mem_cmath hK hp hs
  exact ⟨⟨c1, c2, c3, c4, c5, c6, sub_self _, isZ_mul _, c7, hs.1, hs.2.1, c8, sub_self _,
    isZ_mul _, c9, c10, hs.2.2.1, hs.2.2.2.1, c11, c12, c13⟩, hp, rfl⟩

/-- **One member's row as a circuit**: sound for any cells (at `K < 32`); complete for cells meeting
`MemPre` whose numbers are below `2^32` (`nOrc ≤ 2^32`). -/
def memC (K : ℕ) : GeneralFormalCircuit (F P) MemIn field where
  main := memMain K
  elaborated := memElaborated K
  Assumptions _ _ := K < 32
  Spec x out _ := MemSpec K x out
  ProverAssumptions x _ _ := MemPre K x ∧ MemSmall x ∧ K < 32
  ProverSpec x out _ := MemSpec K x out
  soundness := mem_soundness K
  completeness := mem_completeness K

theorem memC_length (K : ℕ) (x : Var MemIn (F P)) (i : ℕ) : (memC K x).localLength i = 328 := by
  simp only [memC, circuit_norm]

theorem memC_ll (K : ℕ) (x : Var MemIn (F P)) : (memC K).localLength x = 328 :=
  ((memC K).base.localLength_eq x 0).symm.trans (mem_length K x 0)

/-! ## 3. The whole row -/

/-- A sum of expressions. -/
def sumE : List (Expression (F P)) → Expression (F P)
  | [] => 0
  | e :: l => e + sumE l

/-- Member `i`'s input. -/
def memIn {n : ℕ} (x : Var (ShapeCells n) (F P)) (pw : Expression (F P)) (i : Fin n) :
    Var MemIn (F P) :=
  ⟨x.mems.id[i], x.mems.there[i], x.mems.mainRows[i], x.mems.maskRows[i], x.mems.code[i],
    x.mems.maskCode[i], x.mems.kept[i], x.mems.mfThere[i], x.mems.mf[i], x.mems.kfThere[i],
    x.mems.kf[i], x.fr.code, x.fr.maskCode, pw, x.st.nOrc, x.fr.m⟩

/-- One cell of the `2^gh` selector: `[gh = j]`, a Bool. -/
def selCell (gh : Expression (F P)) (j : ℕ) : Circuit (F P) (Expression (F P)) := do
  let c : Expression (F P) ← witness (Witgen.FExpr.ite
    (Witgen.BExpr.feq (Witgen.FExpr.expr gh) (Witgen.FExpr.const ((j : ℕ) : F P)))
    (Witgen.FExpr.const 1) (Witgen.FExpr.const 0) : field (Witgen.FExpr (F P)))
  assertZero (c * (c - 1))
  return c

theorem sel_length (gh : Expression (F P)) (j i : ℕ) : (selCell gh j).localLength i = 1 := by
  simp [selCell, circuit_norm]

theorem eval_sumE (env : Environment (F P)) (l : List (Expression (F P))) :
    Expression.eval env (sumE l) = (l.map (Expression.eval env)).sum := by
  induction l with
  | nil => simp [sumE, circuit_norm]
  | cons e l ih => simp [sumE, circuit_norm, ih]

theorem eval_sumE_fin (env : Environment (F P)) {n : ℕ} (f : Fin n → Expression (F P)) :
    Expression.eval env (sumE ((List.finRange n).map f)) = ∑ j, Expression.eval env (f j) := by
  rw [eval_sumE, List.map_map, Fin.sum_univ_def]
  rfl

/-- **The `2^gh` selector**: `K + 1` Bool cells summing to 1, `∑ j·e_j = gh`; returns
`∑ 2^j·e_j`. -/
def selMain (K : ℕ) (gh : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  let e ← Circuit.mapFinRange (K + 1) (fun j => selCell gh j.val) ⟨1, fun j o => sel_length _ _ o⟩
  assertZero (sumE ((List.finRange (K + 1)).map fun j => e[j]) - 1)
  assertZero (sumE ((List.finRange (K + 1)).map fun j => Expression.const ((j.val : ℕ) : F P) * e[j])
    - gh)
  return sumE ((List.finRange (K + 1)).map fun j => Expression.const ((2 ^ j.val : ℕ) : F P) * e[j])

instance selElaborated (K : ℕ) : ElaboratedCircuit (F P) field field (selMain K) := by
  elaborate_circuit

theorem selMain_length (K : ℕ) (gh : Expression (F P)) (i : ℕ) :
    (selMain K gh).localLength i = K + 1 := by
  simp [selMain, circuit_norm, sel_length]

/-- The selector's spec: `gh = j` and the output is `2^j`, for some `j ≤ K`. -/
def SelSpec (K : ℕ) (gh pw : F P) : Prop := ∃ j : ℕ, j ≤ K ∧ gh.val = j ∧ pw.val = 2 ^ j

theorem sum_single {K : ℕ} {c : Fin (K + 1) → F P} {j0 : Fin (K + 1)} (h1 : c j0 = 1)
    (hz : ∀ j, j ≠ j0 → c j = 0) (g : Fin (K + 1) → F P) : ∑ j, g j * c j = g j0 := by
  rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [hz j hj, mul_zero]) (by simp), h1, mul_one]

theorem pow_lt33 {j K : ℕ} (hj : j ≤ K) (hK : K < 32) : 2 ^ j < 2 ^ 33 :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **The selector's soundness, on values.** -/
theorem sel_math {K : ℕ} (hK : K < 32) {c : Fin (K + 1) → F P} {gh : F P}
    (hb : ∀ j, c j * (c j - 1) = 0) (h1 : ∑ j, c j - 1 = 0)
    (h2 : ∑ j, ((j.val : ℕ) : F P) * c j - gh = 0) :
    SelSpec K gh (∑ j : Fin (K + 1), ((2 ^ j.val : ℕ) : F P) * c j) := by
  classical
  have hc : ∀ j, c j = ((if c j = 1 then 1 else 0 : ℕ) : F P) := by
    intro j
    rcases bool_of (hb j) with h | h <;> simp [h]
  have hsum : ∑ j, c j = (((Finset.univ.filter (fun j => c j = 1)).card : ℕ) : F P) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hc j)
  have hcard : (Finset.univ.filter (fun j => c j = 1)).card = 1 := by
    have hle : (Finset.univ.filter (fun j => c j = 1)).card ≤ K + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have e : (((Finset.univ.filter (fun j => c j = 1)).card : ℕ) : F P) = ((1 : ℕ) : F P) := by
      rw [← hsum, sub_eq_zero.1 h1, Nat.cast_one]
    have := congrArg ZMod.val e
    rwa [val_cast_lt (by omega), val_cast_lt (by omega)] at this
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.1 hcard
  have hz : ∀ j, j ≠ j0 → c j = 0 := by
    intro j hj
    rcases bool_of (hb j) with h | h
    · exact h
    · exfalso
      have : j ∈ Finset.univ.filter (fun j => c j = 1) := by simp [h]
      rw [hj0] at this
      exact hj (Finset.mem_singleton.1 this)
  have h1' : c j0 = 1 := by
    have : j0 ∈ Finset.univ.filter (fun j => c j = 1) := by rw [hj0]; simp
    simpa using this
  have hj : j0.val ≤ K := by omega
  refine ⟨j0.val, hj, ?_, ?_⟩
  · rw [← sub_eq_zero.1 h2, sum_single h1' hz, val_cast_lt (by omega)]
  · rw [sum_single h1' hz, val_cast_lt (pow_lt33 hj hK)]

/-- **The selector's completeness, on values.** -/
theorem sel_cmath {K : ℕ} (hK : K < 32) {gh : F P} (hg : gh.val ≤ K) {c : Fin (K + 1) → F P}
    (hc : ∀ j : Fin (K + 1), c j = if gh = ((j.val : ℕ) : F P) then 1 else 0) :
    (∀ j, c j * (c j - 1) = 0) ∧ ∑ j, c j - 1 = 0 ∧ ∑ j, ((j.val : ℕ) : F P) * c j - gh = 0 ∧
      SelSpec K gh (∑ j : Fin (K + 1), ((2 ^ j.val : ℕ) : F P) * c j) := by
  have hP := P_eq
  let j0 : Fin (K + 1) := ⟨gh.val, by omega⟩
  have h1 : c j0 = 1 := by rw [hc]; simp [j0, ZMod.natCast_zmod_val]
  have hz : ∀ j, j ≠ j0 → c j = 0 := by
    intro j hj
    rw [hc]
    have : gh ≠ ((j.val : ℕ) : F P) := by
      intro e
      apply hj
      ext
      have := congrArg ZMod.val e
      rw [val_cast_lt (by omega)] at this
      simp [j0, this]
    simp [this]
  refine ⟨fun j => ?_, ?_, ?_, ⟨gh.val, hg, rfl, ?_⟩⟩
  · rw [hc]; split_ifs <;> ring
  · have := sum_single h1 hz (fun _ => 1)
    simp only [one_mul] at this
    rw [this, sub_self]
  · rw [sum_single h1 hz (fun j => ((j.val : ℕ) : F P))]
    simp [j0, ZMod.natCast_zmod_val]
  · rw [sum_single h1 hz (fun j => ((2 ^ j.val : ℕ) : F P)), val_cast_lt (pow_lt33 hg hK)]

theorem sel_soundness (K : ℕ) :
    GeneralFormalCircuit.Soundness (Input := field) (Output := field) (F P) (selMain K)
      (fun _ _ => K < 32) (fun gh pw _ => SelSpec K gh pw) := by
  circuit_proof_start [selMain, selCell]
  obtain ⟨hb, h1, h2⟩ := h_holds
  simp only [eval_sumE_fin, circuit_norm, Nat.mul_one] at hb h1 h2 ⊢
  exact sel_math h_assumptions (c := fun j => env.get (i₀ + j)) hb h1 h2

theorem sel_completeness (K : ℕ) :
    GeneralFormalCircuit.Completeness (Input := field) (Output := field) (F P) (selMain K)
      (fun gh _ _ => gh.val ≤ K ∧ K < 32) (fun gh pw _ => SelSpec K gh pw) := by
  circuit_proof_start [selMain, selCell]
  simp only [eval_sumE_fin, circuit_norm, Nat.mul_one] at h_env ⊢
  obtain ⟨a, b, c, d⟩ := sel_cmath h_assumptions.2 h_assumptions.1
    (c := fun j => env.get (i₀ + j)) h_env
  exact ⟨⟨a, b, c⟩, d⟩

/-- **The selector as a circuit.** -/
def Sel (K : ℕ) : GeneralFormalCircuit (F P) field field where
  main := selMain K
  elaborated := selElaborated K
  Assumptions _ _ := K < 32
  Spec gh pw _ := SelSpec K gh pw
  ProverAssumptions gh _ _ := gh.val ≤ K ∧ K < 32
  ProverSpec gh pw _ := SelSpec K gh pw
  soundness := sel_soundness K
  completeness := sel_completeness K

/-- **The `closeShapeB` row** at the closing's `K = P.k`, `R = P.rows` and `n = m + 1` members (a group has one). -/
def shapeMain (K R m : ℕ) (x : Var (ShapeCells (m + 1)) (F P)) : Circuit (F P) Unit := do
  -- the link's shape, group and mask named; nothing owed; due; the moment
  assertZero (x.fr.linkThere - 1)
  assertZero (x.fr.gqThere - 1)
  assertZero (x.fr.maskThere - 1)
  assertZero (x.fr.owedNone - 1)
  assertZero (x.fr.next - 1)
  assertZero (x.fr.moment - x.fr.reqMom)
  -- the beginning
  assertZero (x.st.grpThere - 1)
  assertZero x.st.inRun
  assertZero (x.st.nMem - Expression.const ((m + 1 : ℕ) : F P))
  -- the counts
  assertZero (x.st.runCount - Expression.const ((R : ℕ) : F P))
  assertZero (x.st.lk - x.fr.gk)
  assertZero (x.st.lh - x.fr.gh)
  assertZero (x.fr.gk - Expression.const ((K : ℕ) : F P))
  -- the fold's scalars
  assertZero (x.st.cThere - 1)
  assertZero (x.st.zkThere - 1)
  assertZero (Expression.const ((if 1 ≤ K then 0 else 1 : ℕ) : F P))
  let pw ← Sel K x.fr.gh
  Le ⟨x.st.zkLogN, x.st.cLogN⟩
  Le ⟨Expression.const ((2 * K + 1 : ℕ) : F P) - x.fr.gh, x.st.zkEll⟩
  assertZero (x.st.keptSize - Expression.const ((m + 1 : ℕ) : F P))
  assertZero (x.st.mfSize - Expression.const ((m + 1 : ℕ) : F P))
  assertZero (x.st.kfSize - Expression.const ((m + 1 : ℕ) : F P))
  -- the members, and one that folds
  let fds ← Circuit.mapFinRange (m + 1) (fun i => memC K (memIn x pw i))
    ⟨328, fun i o => memC_length K _ o⟩
  let inv : Expression (F P) ← witness (Witgen.FExpr.inv (Witgen.FExpr.expr (sumE fds.toList)) :
    field (Witgen.FExpr (F P)))
  assertZero (sumE fds.toList * inv - 1)
  -- the fresh mask and its spending
  assertZero (x.ms.there - 1)
  assertZero x.ms.main
  assertZero (x.ms.mask - pw)
  assertZero (x.ms.maskCode - x.fr.maskCode)
  assertZero x.ms.sampled
  assertZero x.ms.answers
  assertZero x.ms.spent

instance shapeElaborated (K R m : ℕ) :
    ElaboratedCircuit (F P) (ShapeCells (m + 1)) unit (shapeMain K R m) := by
  elaborate_circuit

/-! ## 4. The row's soundness and completeness against `ShapeOk` -/

/-- Member `i`'s input, on values. -/
def memVal {n : ℕ} (x : ShapeCells n (F P)) (pw : F P) (i : Fin n) : MemIn (F P) :=
  ⟨x.mems.id[i], x.mems.there[i], x.mems.mainRows[i], x.mems.maskRows[i], x.mems.code[i],
    x.mems.maskCode[i], x.mems.kept[i], x.mems.mfThere[i], x.mems.mf[i], x.mems.kfThere[i],
    x.mems.kf[i], x.fr.code, x.fr.maskCode, pw, x.st.nOrc, x.fr.m⟩

theorem absIn_memVal {n : ℕ} (x : ShapeCells n (F P)) (pw : F P) (i : Fin n) :
    absIn (memVal x pw i) = absMem x.mems i := rfl

theorem forall_mems {n : ℕ} {x : ShapeCells n (F P)} {p : MemV → Prop} :
    (∀ w ∈ (absShape x).mems, p w) ↔ ∀ i : Fin n, p (absMem x.mems i) := by
  simp [absShape]

theorem exists_mems {n : ℕ} {x : ShapeCells n (F P)} {p : MemV → Prop} :
    (∃ w ∈ (absShape x).mems, p w) ↔ ∃ i : Fin n, p (absMem x.mems i) := by
  simp [absShape]

/-- The numbers of the view that completeness needs below `2^32` (the rest are bits, equal to
constants, or bounded by these). -/
def ShapeSmall (v : ShapeV) : Prop :=
  v.cLogN < 2 ^ 32 ∧ v.zkEll < 2 ^ 32 ∧ v.nOrc ≤ 2 ^ 32 ∧
    ∀ w ∈ v.mems, w.mf < 2 ^ 32 ∧ w.mainRows < 2 ^ 32 ∧ w.kf < 2 ^ 32 ∧ w.maskRows < 2 ^ 32

/-- The constants the row is laid at: `K < 32`, and `R`, `m + 1` below `2^32`. -/
def ConstOk (K R m : ℕ) : Prop := K < 32 ∧ R < 2 ^ 32 ∧ m + 1 < 2 ^ 32

theorem cast_sub_gh {c j : ℕ} {gh : F P} (hg : gh.val = j) (hj : j ≤ c) :
    ((c : ℕ) : F P) - gh = ((c - j : ℕ) : F P) := by
  rw [Nat.cast_sub hj, ← hg, ZMod.natCast_zmod_val]

theorem val_cast_eq {a : F P} {c : ℕ} (hc : c < 2 ^ 32) (h : a - ((c : ℕ) : F P) = 0) :
    a.val = c := by
  rw [sub_eq_zero.1 h, val_cast_lt (by omega)]

/-- A sum of Bool cells with one cell `1` is not zero (fewer than `P` cells). -/
theorem sum_bool_ne {n : ℕ} (hn : n < 2 ^ 32) {c : Fin n → F P} (hb : ∀ i, c i = 0 ∨ c i = 1)
    {i0 : Fin n} (h1 : c i0 = 1) : ∑ i, c i ≠ 0 := by
  classical
  have hc : ∀ j, c j = ((if c j = 1 then 1 else 0 : ℕ) : F P) := by
    intro j
    rcases hb j with h | h <;> simp [h]
  have hsum : ∑ j, c j = (((Finset.univ.filter (fun j => c j = 1)).card : ℕ) : F P) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hc j)
  have hle : (Finset.univ.filter (fun j => c j = 1)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hpos : 0 < (Finset.univ.filter (fun j => c j = 1)).card :=
    Finset.card_pos.2 ⟨i0, by simp [h1]⟩
  rw [hsum]
  intro e
  have := congrArg ZMod.val e
  rw [val_cast_lt (by omega), ZMod.val_zero] at this
  omega

/-- **The row's soundness, on values.** -/
theorem shape_math {Q : VerifiableInference.Desc.First.Close.Par} {m : ℕ}
    (hc : ConstOk Q.k Q.rows m) {x : ShapeCells (m + 1) (F P)} {pw inv : F P}
    {outs : Fin (m + 1) → F P}
    (a1 : x.fr.linkThere - 1 = 0) (a2 : x.fr.gqThere - 1 = 0) (a3 : x.fr.maskThere - 1 = 0)
    (a4 : x.fr.owedNone - 1 = 0) (a5 : x.fr.next - 1 = 0) (a6 : x.fr.moment - x.fr.reqMom = 0)
    (b1 : x.st.grpThere - 1 = 0) (b2 : x.st.inRun = 0)
    (b3 : x.st.nMem - ((m + 1 : ℕ) : F P) = 0)
    (c1 : x.st.runCount - ((Q.rows : ℕ) : F P) = 0) (c2 : x.st.lk - x.fr.gk = 0)
    (c3 : x.st.lh - x.fr.gh = 0) (c4 : x.fr.gk - ((Q.k : ℕ) : F P) = 0)
    (d1 : x.st.cThere - 1 = 0) (d2 : x.st.zkThere - 1 = 0)
    (d3 : ((if 1 ≤ Q.k then 0 else 1 : ℕ) : F P) = 0)
    (hs : SelSpec Q.k x.fr.gh pw)
    (l1 : LeSpec ⟨x.st.zkLogN, x.st.cLogN⟩)
    (l2 : LeSpec ⟨((2 * Q.k + 1 : ℕ) : F P) - x.fr.gh, x.st.zkEll⟩)
    (e1 : x.st.keptSize - ((m + 1 : ℕ) : F P) = 0) (e2 : x.st.mfSize - ((m + 1 : ℕ) : F P) = 0)
    (e3 : x.st.kfSize - ((m + 1 : ℕ) : F P) = 0)
    (hmem : ∀ i : Fin (m + 1), MemSpec Q.k (memVal x pw i) (outs i))
    (hinv : (∑ i, outs i) * inv - 1 = 0)
    (f1 : x.ms.there - 1 = 0) (f2 : x.ms.main = 0) (f3 : x.ms.mask - pw = 0)
    (f4 : x.ms.maskCode - x.fr.maskCode = 0) (f5 : x.ms.sampled = 0) (f6 : x.ms.answers = 0)
    (f7 : x.ms.spent = 0) :
    ShapeOk Q (absShape x) := by
  obtain ⟨hK, hR, hm⟩ := hc
  obtain ⟨j, hj, hgh, hpw⟩ := hs
  have hgk : x.fr.gk.val = Q.k := val_cast_eq (by omega) c4
  have hk1 : 1 ≤ Q.k := by
    by_contra h
    rw [if_neg h, Nat.cast_one] at d3
    exact one_ne_zero d3
  have hn : x.st.nMem.val = m + 1 := val_cast_eq hm b3
  have hfold : ∃ i : Fin (m + 1), outs i ≠ 0 := by
    have : ∑ i, outs i ≠ 0 := fun e => by rw [e, zero_mul] at hinv; exact one_ne_zero (by
      linear_combination -hinv)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨i, hi⟩
  have hl2 : (((2 * Q.k + 1 : ℕ) : F P) - x.fr.gh).val ≤ x.st.zkEll.val := l2.2
  rw [cast_sub_gh hgh (by omega), val_cast_lt (by omega)] at hl2
  have hm1 : (((m + 1 : ℕ) : F P)).val = m + 1 := val_cast_lt (by omega)
  refine ⟨val_of_one a1, val_of_one a2, val_of_one a3, ⟨val_of_one a4, val_of_one a5,
    val_eq_of a6⟩, ⟨val_of_one b1, by simp [absShape, b2], by show 0 < x.st.nMem.val; omega,
    forall_mems.2 fun i => (hmem i).1.2.1⟩, ⟨(val_cast_eq hR c1).symm, val_eq_of c2, val_eq_of c3,
    hgk.symm⟩, ⟨val_of_one d1, val_of_one d2, by simp [absShape, hgk, hk1],
    by simp [absShape, hgk, hgh, hj], l1.2, by simp only [absShape, hgk, hgh]; omega,
    by show x.st.keptSize.val = x.st.nMem.val; rw [val_eq_of e1, hm1, hn],
    by show x.st.mfSize.val = x.st.nMem.val; rw [val_eq_of e2, hm1, hn],
    by show x.st.kfSize.val = x.st.nMem.val; rw [val_eq_of e3, hm1, hn],
    forall_mems.2 fun i => ?_, exists_mems.2 ?_⟩,
    ⟨val_of_one f1, by simp [absShape, f2], ?_, val_eq_of f4, by simp [absShape, f5],
    by simp [absShape, f6], forall_mems.2 fun i => (hmem i).1.2.2.1⟩,
    ⟨val_of_one f1, by simp [absShape, f5], by simp [absShape, f6], by simp [absShape, f7]⟩⟩
  · have h : MemOkB x.fr.code.val x.fr.maskCode.val (2 ^ Q.k) pw.val (absMem x.mems i) :=
      (hmem i).1.1
    show MemOkB x.fr.code.val x.fr.maskCode.val (2 ^ x.fr.gk.val) (2 ^ x.fr.gh.val) (absMem x.mems i)
    rw [hgk, hgh, ← hpw]
    exact h
  · obtain ⟨i, hi⟩ := hfold
    refine ⟨i, ?_⟩
    have h := (hmem i).1.1
    rw [(hmem i).2] at hi
    rw [absIn_memVal] at h
    obtain ⟨hth, -, -, hmf, -⟩ := h
    rcases hmf with ⟨-, h2, -⟩ | ⟨h0, -⟩
    · exact ⟨hth, h2⟩
    · exact absurd ((ZMod.val_eq_zero x.mems.mfThere[i]).1 h0) hi
  · show x.ms.mask.val = 2 ^ x.fr.gh.val
    rw [val_eq_of f3, hpw, hgh]

theorem eval_memIn (env : Environment (F P)) {n : ℕ} (xv : Var (ShapeCells n) (F P))
    (pwv : Expression (F P)) (i : Fin n) :
    ProvableStruct.eval env (memIn xv pwv i) = memVal (eval env xv) (Expression.eval env pwv) i := by
  simp [memIn, memVal, circuit_norm, explicit_provable_type]

theorem eval_mf (env : Environment (F P)) {n : ℕ} (xv : Var (ShapeCells n) (F P))
    (pwv : Expression (F P)) (i : Fin n) :
    Expression.eval env (memIn xv pwv i).mfThere = (ProvableStruct.eval env (memIn xv pwv i)).mfThere := by
  simp [memIn, circuit_norm, explicit_provable_type]

theorem toList_mapFinRange {α : Type} {n : ℕ} (f : Fin n → α) :
    (Vector.mapFinRange n f).toList = (List.finRange n).map f := by
  apply List.ext_getElem <;> simp [Vector.getElem_mapFinRange]

theorem eval_sumE_vec (env : Environment (F P)) {n : ℕ} (f : Fin n → Expression (F P)) :
    Expression.eval env (sumE (Vector.mapFinRange n f).toList) = ∑ i, Expression.eval env (f i) := by
  rw [toList_mapFinRange, eval_sumE_fin]

/-- **The row's soundness, in the shape `circuit_proof_start` leaves.** -/
theorem shape_sound_of {Q : VerifiableInference.Desc.First.Close.Par} {m : ℕ}
    (hc : ConstOk Q.k Q.rows m) (env : Environment (F P)) (xv : Var (ShapeCells (m + 1)) (F P))
    (pwv : Expression (F P)) (inv : F P) {x : ShapeCells (m + 1) (F P)} (hx : eval env xv = x)
    (a1 : x.fr.linkThere - 1 = 0) (a2 : x.fr.gqThere - 1 = 0) (a3 : x.fr.maskThere - 1 = 0)
    (a4 : x.fr.owedNone - 1 = 0) (a5 : x.fr.next - 1 = 0) (a6 : x.fr.moment - x.fr.reqMom = 0)
    (b1 : x.st.grpThere - 1 = 0) (b2 : x.st.inRun = 0)
    (b3 : x.st.nMem - ((m + 1 : ℕ) : F P) = 0)
    (c1 : x.st.runCount - ((Q.rows : ℕ) : F P) = 0) (c2 : x.st.lk - x.fr.gk = 0)
    (c3 : x.st.lh - x.fr.gh = 0) (c4 : x.fr.gk - ((Q.k : ℕ) : F P) = 0)
    (d1 : x.st.cThere - 1 = 0) (d2 : x.st.zkThere - 1 = 0)
    (d3 : ((if 1 ≤ Q.k then 0 else 1 : ℕ) : F P) = 0)
    (hs : Q.k < 32 → SelSpec Q.k x.fr.gh (Expression.eval env pwv))
    (l1 : LeSpec ⟨x.st.zkLogN, x.st.cLogN⟩)
    (l2 : LeSpec ⟨((2 * Q.k + 1 : ℕ) : F P) - x.fr.gh, x.st.zkEll⟩)
    (e1 : x.st.keptSize - ((m + 1 : ℕ) : F P) = 0) (e2 : x.st.mfSize - ((m + 1 : ℕ) : F P) = 0)
    (e3 : x.st.kfSize - ((m + 1 : ℕ) : F P) = 0)
    (hmem : ∀ i : Fin (m + 1), Q.k < 32 → MemSpec Q.k (ProvableStruct.eval env (memIn xv pwv i))
      (ProvableStruct.eval env (memIn xv pwv i)).mfThere)
    (hinv : Expression.eval env (sumE (Vector.mapFinRange (m + 1)
      fun i => (memIn xv pwv i).mfThere).toList) * inv - 1 = 0)
    (f1 : x.ms.there - 1 = 0) (f2 : x.ms.main = 0)
    (f3 : x.ms.mask - Expression.eval env pwv = 0)
    (f4 : x.ms.maskCode - x.fr.maskCode = 0) (f5 : x.ms.sampled = 0) (f6 : x.ms.answers = 0)
    (f7 : x.ms.spent = 0) :
    ShapeOk Q (absShape x) := by
  rw [eval_sumE_vec] at hinv
  simp only [eval_mf] at hinv
  refine shape_math hc a1 a2 a3 a4 a5 a6 b1 b2 b3 c1 c2 c3 c4 d1 d2 d3 (hs hc.1) l1 l2 e1 e2 e3
    (fun i => ?_) hinv f1 f2 f3 f4 f5 f6 f7
  have h := hmem i hc.1
  simp only [eval_memIn, hx] at h ⊢
  exact h

theorem shape_soundness (Q : VerifiableInference.Desc.First.Close.Par) (m : ℕ) :
    GeneralFormalCircuit.Soundness (Input := ShapeCells (m + 1)) (Output := unit) (F P)
      (shapeMain Q.k Q.rows m) (fun _ _ => ConstOk Q.k Q.rows m)
      (fun x _ _ => ShapeOk Q (absShape x)) := by
  circuit_proof_start [shapeMain, Sel, Le, memC]
  obtain ⟨a1, a2, a3, a4, a5, a6, b1, b2, b3, c1, c2, c3, c4, d1, d2, d3, hs, l1, l2, e1, e2, e3,
    hmem, hinv, f1, f2, f3, f4, f5, f6, f7⟩ := h_holds
  refine shape_sound_of h_assumptions env _ _ _ ?_ a1 a2 a3 a4 a5 a6 b1 b2 b3 c1 c2 c3 c4 d1 d2 d3
    hs l1 l2 e1 e2 e3 hmem hinv f1 f2 f3 f4 f5 f6 f7
  simp only [circuit_norm, explicit_provable_type, ShapeCells.mk.injEq, FrameCells.mk.injEq,
    StCells.mk.injEq, MemsCells.mk.injEq, MaskCells.mk.injEq]
  exact h_input

/-- The view's facts the cells always meet at the cut (`nMem` is the member count; kept marks are
Bools), proved from the tie in `shape_wf_of_rel`. -/
def ShapeWF (m : ℕ) (v : ShapeV) : Prop := v.nMem = m + 1 ∧ ∀ w ∈ v.mems, w.kept ≤ 1

theorem sub_cast {a : F P} {c : ℕ} (hc : c < 2 ^ 33) (h : a.val = c) : a - ((c : ℕ) : F P) = 0 :=
  sub_eq_zero.2 (eq_of_val (by rw [val_cast_lt hc]; exact h))

theorem sub_one_of {a : F P} (h : a.val = 1) : a - 1 = 0 := sub_eq_zero.2 (eq_one_of_val h)

/-- **The row's completeness, in the shape `circuit_proof_start` leaves.** -/
theorem shape_complete_of {Q : VerifiableInference.Desc.First.Close.Par} {m : ℕ}
    (env : Environment (F P)) (xv : Var (ShapeCells (m + 1)) (F P)) (pwv : Expression (F P))
    (invc : F P) {x : ShapeCells (m + 1) (F P)} (hx : eval env xv = x)
    (hA : ShapeOk Q (absShape x) ∧ ShapeSmall (absShape x) ∧ ShapeWF m (absShape x) ∧
      ConstOk Q.k Q.rows m)
    (hsel : x.fr.gh.val ≤ Q.k ∧ Q.k < 32 →
      (Q.k < 32 → SelSpec Q.k x.fr.gh (Expression.eval env pwv)) ∧
        SelSpec Q.k x.fr.gh (Expression.eval env pwv))
    (hinv : invc = (Expression.eval env (sumE (Vector.mapFinRange (m + 1)
      fun i => (memIn xv pwv i).mfThere).toList))⁻¹) :
    (x.fr.linkThere - 1 = 0 ∧ x.fr.gqThere - 1 = 0 ∧ x.fr.maskThere - 1 = 0 ∧
      x.fr.owedNone - 1 = 0 ∧ x.fr.next - 1 = 0 ∧ x.fr.moment - x.fr.reqMom = 0 ∧
      x.st.grpThere - 1 = 0 ∧ x.st.inRun = 0 ∧ x.st.nMem - ((m + 1 : ℕ) : F P) = 0 ∧
      x.st.runCount - ((Q.rows : ℕ) : F P) = 0 ∧ x.st.lk - x.fr.gk = 0 ∧
      x.st.lh - x.fr.gh = 0 ∧ x.fr.gk - ((Q.k : ℕ) : F P) = 0 ∧
      x.st.cThere - 1 = 0 ∧ x.st.zkThere - 1 = 0 ∧
      ((if 1 ≤ Q.k then 0 else 1 : ℕ) : F P) = 0 ∧
      (x.fr.gh.val ≤ Q.k ∧ Q.k < 32) ∧
      (LeSpec ⟨x.st.zkLogN, x.st.cLogN⟩ ∧ x.st.cLogN.val < 2 ^ 32) ∧
      (LeSpec ⟨((2 * Q.k + 1 : ℕ) : F P) - x.fr.gh, x.st.zkEll⟩ ∧ x.st.zkEll.val < 2 ^ 32) ∧
      x.st.keptSize - ((m + 1 : ℕ) : F P) = 0 ∧ x.st.mfSize - ((m + 1 : ℕ) : F P) = 0 ∧
      x.st.kfSize - ((m + 1 : ℕ) : F P) = 0 ∧
      (∀ i : Fin (m + 1), MemPre Q.k (ProvableStruct.eval env (memIn xv pwv i)) ∧
        MemSmall (ProvableStruct.eval env (memIn xv pwv i)) ∧ Q.k < 32) ∧
      Expression.eval env (sumE (Vector.mapFinRange (m + 1)
        fun i => (memIn xv pwv i).mfThere).toList) * invc - 1 = 0 ∧
      x.ms.there - 1 = 0 ∧ x.ms.main = 0 ∧ x.ms.mask - Expression.eval env pwv = 0 ∧
      x.ms.maskCode - x.fr.maskCode = 0 ∧ x.ms.sampled = 0 ∧ x.ms.answers = 0 ∧
      x.ms.spent = 0) ∧
    ShapeOk Q (absShape x) := by
  obtain ⟨hS, hsm, ⟨hn, hkb⟩, hK, hR, hm⟩ := hA
  obtain ⟨h1, h2, h3, ⟨f1, f2, f3⟩, ⟨g1, g2, g3, g4⟩, ⟨c1, c2, c3, c4⟩,
    ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩, ⟨k1, k2, k3, k4, k5, k6, k7⟩,
    ⟨-, -, -, s4⟩⟩ := hS
  obtain ⟨sc, se, so, sw⟩ := hsm
  simp only [absShape] at h1 h2 h3 f1 f2 f3 g1 g2 g3 c1 c2 c3 c4 o1 o2 o3 o4 o5
  simp only [absShape] at o6 o7 o8 o9 k1 k2 k3 k4 k5 k6 s4 hn sc se so
  have hP := P_eq
  have pK : 2 ^ Q.k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hK
  have hgh : x.fr.gh.val ≤ Q.k := by omega
  obtain ⟨j, hj, hghj, hpw⟩ := (hsel ⟨hgh, hK⟩).2
  have hpw' : (Expression.eval env pwv).val = 2 ^ x.fr.gh.val := by rw [hpw, hghj]
  have pg : 2 ^ x.fr.gh.val ≤ 2 ^ Q.k := Nat.pow_le_pow_right (by norm_num) hgh
  have hmv : ∀ i, ProvableStruct.eval env (memIn xv pwv i) = memVal x (Expression.eval env pwv) i :=
    fun i => by rw [eval_memIn, hx]
  have hmok : ∀ i : Fin (m + 1), MemOkB x.fr.code.val x.fr.maskCode.val (2 ^ Q.k)
      (Expression.eval env pwv).val (absMem x.mems i) := by
    intro i
    have h : MemOkB x.fr.code.val x.fr.maskCode.val (2 ^ x.fr.gk.val) (2 ^ x.fr.gh.val)
      (absMem x.mems i) := forall_mems.1 o10 i
    rw [c4, hpw']
    exact h
  have hbool : ∀ i : Fin (m + 1), x.mems.mfThere[i] = 0 ∨ x.mems.mfThere[i] = 1 := by
    intro i
    obtain ⟨-, -, -, hmf, -⟩ := hmok i
    rcases hmf with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr (eq_one_of_val h)
    · exact Or.inl ((ZMod.val_eq_zero _).1 h)
  obtain ⟨i0, hi0⟩ := exists_mems.1 o11
  have hone : x.mems.mfThere[i0] = 1 := by
    obtain ⟨-, -, -, hmf, -⟩ := hmok i0
    rcases hmf with ⟨h, -⟩ | ⟨-, h⟩
    · exact eq_one_of_val h
    · exact absurd ⟨hi0.2.1, hi0.2.2⟩ h
  have hsum := sum_bool_ne (by omega) hbool hone
  refine ⟨⟨sub_one_of h1, sub_one_of h2, sub_one_of h3, sub_one_of f1, sub_one_of f2,
    sub_eq_zero.2 (eq_of_val f3), sub_one_of g1, (ZMod.val_eq_zero _).1 g2,
    sub_cast (by omega) hn, sub_cast (by omega) c1.symm, sub_eq_zero.2 (eq_of_val c2),
    sub_eq_zero.2 (eq_of_val c3), sub_cast (by omega) c4.symm, sub_one_of o1, sub_one_of o2,
    by rw [if_pos (by omega)]; simp, ⟨hgh, hK⟩, ⟨⟨show x.st.zkLogN.val < 2 ^ 32 by omega, o5⟩, sc⟩, ⟨?_, se⟩,
    sub_cast (by omega) (o7.trans hn), sub_cast (by omega) (o8.trans hn),
    sub_cast (by omega) (o9.trans hn), fun i => ?_, ?_, sub_one_of k1, (ZMod.val_eq_zero _).1 k2,
    sub_eq_zero.2 (eq_of_val (by rw [k3, hpw'])), sub_eq_zero.2 (eq_of_val k4),
    (ZMod.val_eq_zero _).1 k5, (ZMod.val_eq_zero _).1 k6, (ZMod.val_eq_zero _).1 s4⟩, ?_⟩
  · simp only [LeSpec]
    rw [cast_sub_gh rfl (by omega), val_cast_lt (by omega)]
    exact ⟨by omega, by omega⟩
  · rw [hmv]
    obtain ⟨w1, w2, w3, w4⟩ := forall_mems.1 sw i
    exact ⟨⟨hmok i, forall_mems.1 g4 i, forall_mems.1 k7 i, forall_mems.1 hkb i⟩,
      ⟨w1, w2, w3, w4, show (Expression.eval env pwv).val < 2 ^ 32 by omega, so⟩, hK⟩
  · rw [hinv, eval_sumE_vec]
    simp only [eval_mf, hmv]
    have hsum' : ∑ i, (memVal x (Expression.eval env pwv) i).mfThere ≠ 0 := hsum
    rw [mul_inv_cancel₀ hsum', sub_self]
  · exact ⟨h1, h2, h3, ⟨f1, f2, f3⟩, ⟨g1, g2, g3, g4⟩, ⟨c1, c2, c3, c4⟩,
      ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩, ⟨k1, k2, k3, k4, k5, k6, k7⟩,
      ⟨k1, k5, k6, s4⟩⟩

theorem shape_completeness (Q : VerifiableInference.Desc.First.Close.Par) (m : ℕ) :
    GeneralFormalCircuit.Completeness (Input := ShapeCells (m + 1)) (Output := unit) (F P)
      (shapeMain Q.k Q.rows m)
      (fun x _ _ => ShapeOk Q (absShape x) ∧ ShapeSmall (absShape x) ∧ ShapeWF m (absShape x) ∧
        ConstOk Q.k Q.rows m)
      (fun x _ _ => ShapeOk Q (absShape x)) := by
  circuit_proof_start [shapeMain, Sel, Le, memC]
  have hsel := h_env.1
  have hinv := h_env.2.2.2.2
  refine shape_complete_of env.toEnvironment _ _ _ ?_ h_assumptions hsel ?_
  · simp only [circuit_norm, explicit_provable_type, ShapeCells.mk.injEq, FrameCells.mk.injEq,
      StCells.mk.injEq, MemsCells.mk.injEq, MaskCells.mk.injEq]
    exact h_input
  · rw [← hinv]
    congr 1
    omega

/-- **The `closeShapeB` row as a circuit** at the closing's `Par` and `m + 1` members: sound for
any cells (spec `ShapeOk`, at constants meeting `ConstOk`); complete for cells meeting `ShapeOk`
whose numbers are small (`ShapeSmall`) and that meet `ShapeWF`. -/
def shapeC (Q : VerifiableInference.Desc.First.Close.Par) (m : ℕ) :
    GeneralFormalCircuit (F P) (ShapeCells (m + 1)) unit where
  main := shapeMain Q.k Q.rows m
  elaborated := shapeElaborated Q.k Q.rows m
  Assumptions _ _ := ConstOk Q.k Q.rows m
  Spec x _ _ := ShapeOk Q (absShape x)
  ProverAssumptions x _ _ := ShapeOk Q (absShape x) ∧ ShapeSmall (absShape x) ∧
    ShapeWF m (absShape x) ∧ ConstOk Q.k Q.rows m
  ProverSpec x _ _ := ShapeOk Q (absShape x)
  soundness := shape_soundness Q m
  completeness := shape_completeness Q m

/-! ## 5. At chunk D's cut -/

section cut
open VerifiableInference.Desc
open ProofFile.Honest.K10.YesFree (closeShapeB)
open FlashVerify.Pilot

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

/-- At the cut the cells meet `ShapeWF`: the member count is `nMem`, kept marks are Bools. -/
theorem shape_wf_of_rel {m : ℕ} {x : (relShape (m + 1)).Cells (F P)} {s : First.S}
    (h : (relShape (m + 1)).rel.Rel x s) : ShapeWF m (absShape x.1) := by
  have ht := tie_of_rel h
  have hl : (absShape x.1).mems.length = m + 1 := by simp [absShape]
  refine ⟨?_, ?_⟩
  · rw [ht] at hl ⊢
    simpa [shapeV] using hl
  · rw [ht]
    intro w hw
    simp only [shapeV, List.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact bit_le_one _

/-- **Soundness at the cut**: where the cut relates the cells to the state and the row's
constraints hold on them, upstream's `closeShapeB` says yes at the state's record. -/
theorem shape_row_sound (Q : VerifiableInference.Desc.First.Close.Par) {m : ℕ}
    (hc : ConstOk Q.k Q.rows m) {x : (relShape (m + 1)).Cells (F P)} {s : First.S}
    (h : (relShape (m + 1)).rel.Rel x s) (env : Environment (F P))
    (xv : Var (ShapeCells (m + 1)) (F P)) (hx : eval env xv = x.1) (i₀ : ℕ)
    (hh : ConstraintsHold.Soundness env ((shapeMain Q.k Q.rows m xv).operations i₀)) :
    closeShapeB Q (K9.recOf s) = true :=
  (closeShape_cells Q h).2 (shape_soundness Q m i₀ env xv x.1 hx hc hh).1

/-- **Completeness at the cut**: where `closeShapeB` says yes and the state's numbers are small,
the cells meet the row's prover assumptions. -/
theorem shape_row_complete (Q : VerifiableInference.Desc.First.Close.Par) {m : ℕ}
    (hc : ConstOk Q.k Q.rows m) {x : (relShape (m + 1)).Cells (F P)} {s : First.S}
    (h : (relShape (m + 1)).rel.Rel x s) (hB : closeShapeB Q (K9.recOf s) = true)
    (hs : ShapeSmall (shapeV (K9.recOf s))) :
    ShapeOk Q (absShape x.1) ∧ ShapeSmall (absShape x.1) ∧ ShapeWF m (absShape x.1) ∧
      ConstOk Q.k Q.rows m :=
  ⟨(closeShape_cells Q h).1 hB, by rw [tie_of_rel h]; exact hs, shape_wf_of_rel h, hc⟩

end cut

/-- **Measured: the row costs `K + 132 + 328 n` cells at `n = m + 1` members.** -/
theorem shape_length (K R m : ℕ) (x : Var (ShapeCells (m + 1)) (F P)) (i : ℕ) :
    (shapeMain K R m x).localLength i = K + 132 + 328 * (m + 1) := by
  simp only [shapeMain, Le, Sel, circuit_norm, memC_ll]
  omega

end FlashVerify.Lane.Batch.K10ShapeRow
