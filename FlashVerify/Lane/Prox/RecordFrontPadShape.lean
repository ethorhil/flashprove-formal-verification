import FlashVerify.Lane.Prox.RecordFrontPadCheck

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

structure PadShape (F : Type) where
  mask : F
  rows : F
  len : F
  amount : F
  stride : F
deriving ProvableStruct

def padShapeSmall (codes : OnBytes.Codes) (s : ShapeCells (F P)) : Prop :=
  publicNatSmall (codeLengths codes.base) ∧ publicNatSmall (codeLengths codes.mask) ∧
  padRows (shapeAbs s) < 2 ^ 32 ∧ s.answers.val < 2 ^ 32 ∧
  padEach (shapeAbs s) * s.answers.val ≤ padLength codes (shapeAbs s)

def padShapeSpec (codes : OnBytes.Codes) (s : ShapeCells (F P))
    (o : PadShape (F P)) : Prop :=
  padShapeSmall codes s ∧
  o.mask = bit (decide (0 < s.maskRows.val)) ∧
  o.rows = (padRows (shapeAbs s) : F P) ∧
  o.len = (padLength codes (shapeAbs s) : F P) ∧
  o.amount = (padEach (shapeAbs s) * s.answers.val : Nat) ∧
  o.stride = (2 ^ OnBytes.ceilLog2 (padRows (shapeAbs s)) : Nat)

def padShapeMain (codes : OnBytes.Codes) (hb : codes.base.size < P)
    (hz : codes.mask.size < P) (s : Var ShapeCells (F P)) :
    Circuit (F P) (Var PadShape (F P)) := do
  let noMask ← Gadgets.IsZeroField.circuit s.maskRows
  let main3 ← Gadgets.IsZeroField.circuit (s.mainDeg - 3)
  let mask := 1 - noMask
  let rows := mask * s.maskRows + noMask * s.mainRows
  let each := 3 - 2 * (mask + noMask * main3)
  let lb ← publicNat (codeLengths codes.base) hb s.code
  let lz ← publicNat (codeLengths codes.mask) hz s.maskCode
  let len := mask * lz + noMask * lb
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) s.answers
  let amount := each * s.answers
  let tooMany ← natLT ⟨len, amount⟩
  tooMany === 0
  let stride ← powCeil 32 (by omega) rows
  return ⟨mask, rows, len, amount, stride⟩

instance padShapeElaborated (codes : OnBytes.Codes) (hb : codes.base.size < P)
    (hz : codes.mask.size < P) :
    ElaboratedCircuit (F P) ShapeCells PadShape (padShapeMain codes hb hz) := by
  elaborate_circuit

theorem padLength_small (codes : OnBytes.Codes) (s : OnBytes.OracleShape)
    (hb : publicNatSmall (codeLengths codes.base))
    (hz : publicNatSmall (codeLengths codes.mask)) : padLength codes s < 2 ^ 32 := by
  have b := publicNat_getD_small (codeLengths codes.base) hb s.code
  have z := publicNat_getD_small (codeLengths codes.mask) hz s.maskCode
  rw [codeLengths_getD] at b z
  unfold padLength
  split <;> assumption

theorem padShape_values (codes : OnBytes.Codes) (s : ShapeCells (F P))
    (noMask main3 lb lz : F P)
    (hm : noMask = if s.maskRows = 0 then 1 else 0)
    (h3 : main3 = if s.mainDeg = 3 then 1 else 0)
    (hbase : publicNatSpec (codeLengths codes.base) s.code lb)
    (hmask : publicNatSpec (codeLengths codes.mask) s.maskCode lz) :
    let mask := 1 - noMask
    let rows := mask * s.maskRows + noMask * s.mainRows
    let each := 3 - 2 * (mask + noMask * main3)
    let len := mask * lz + noMask * lb
    mask = bit (decide (0 < s.maskRows.val)) ∧
    rows = (padRows (shapeAbs s) : F P) ∧
    each = (padEach (shapeAbs s) : F P) ∧
    len = (padLength codes (shapeAbs s) : F P) := by
  have hzero : s.maskRows.val = 0 ↔ s.maskRows = 0 := by
    simpa using (val_eq_iff s.maskRows 0)
  have hthree : s.mainDeg.val = 3 ↔ s.mainDeg = 3 := by
    simpa using (val_eq_iff s.mainDeg 3)
  have hc3 : (3 : F P).val = 3 := ZMod.val_natCast_of_lt (by norm_num [P, Code.pGold_eq])
  have hb : lb = ((codes.base.getD s.code.val default).ell : F P) := by
    rw [← codeLengths_getD, ← hbase.2, ZMod.natCast_zmod_val]
  have hz : lz = ((codes.mask.getD s.maskCode.val default).ell : F P) := by
    rw [← codeLengths_getD, ← hmask.2, ZMod.natCast_zmod_val]
  rw [hm, h3, hb, hz]
  by_cases hm0 : s.maskRows = 0
  · have hmn : ¬0 < s.maskRows.val := by rw [← hzero] at hm0; omega
    by_cases hd : s.mainDeg = 3
    · norm_num [hm0, hd, bit, padRows, padEach, padLength, shapeAbs, hc3]
    · simp [hm0, hd, bit, padRows, padEach, padLength, shapeAbs, hmn,
        show s.mainDeg.val ≠ 3 from fun h => hd (hthree.mp h)]
  · have hmn : 0 < s.maskRows.val := by rw [← hzero] at hm0; omega
    norm_num [hm0, bit, padRows, padEach, padLength, shapeAbs, hmn]

theorem padEach_le (s : OnBytes.OracleShape) : padEach s ≤ 3 := by
  unfold padEach
  split <;> omega

theorem padRows_lt (s : ShapeCells (F P)) : padRows (shapeAbs s) < P := by
  unfold padRows
  split
  · exact ZMod.val_lt s.maskRows
  · exact ZMod.val_lt s.mainRows

theorem padShape_of_values (codes : OnBytes.Codes) (s : ShapeCells (F P))
    (noMask main3 lb lz less stride : F P)
    (hm : noMask = if s.maskRows = 0 then 1 else 0)
    (h3 : main3 = if s.mainDeg = 3 then 1 else 0)
    (hbase : publicNatSpec (codeLengths codes.base) s.code lb)
    (hmask : publicNatSpec (codeLengths codes.mask) s.maskCode lz)
    (ha : s.answers.val < 2 ^ 32)
    (hlt : natLTSpec ⟨(1 - noMask) * lz + noMask * lb,
      (3 - 2 * (1 - noMask + noMask * main3)) * s.answers⟩ less)
    (hlt0 : less = 0)
    (hs : powCeilSpec 32 ((1 - noMask) * s.maskRows + noMask * s.mainRows) stride) :
    padShapeSpec codes s ⟨1 - noMask, (1 - noMask) * s.maskRows + noMask * s.mainRows,
      (1 - noMask) * lz + noMask * lb,
      (3 - 2 * (1 - noMask + noMask * main3)) * s.answers, stride⟩ := by
  have hv := padShape_values codes s _ _ _ _ hm h3 hbase hmask
  dsimp only at hv
  obtain ⟨hmv, hrv, hev, hlv⟩ := hv
  have hamount : (3 - 2 * (1 - noMask + noMask * main3)) * s.answers =
      ((padEach (shapeAbs s) * s.answers.val : Nat) : F P) := by
    rw [hev, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hamt : padEach (shapeAbs s) * s.answers.val < P := by
    have he := padEach_le (shapeAbs s)
    have hp : 3 * 2 ^ 32 < P := by norm_num [P, Code.pGold_eq]
    nlinarith
  have hlen := padLength_small codes (shapeAbs s) hbase.1 hmask.1
  have hlenP := lt_trans hlen (record_pow_lt 32 (by omega))
  have hfit : padEach (shapeAbs s) * s.answers.val ≤ padLength codes (shapeAbs s) := by
    have hl := hlt.2
    rw [hamount, hlv, ZMod.val_natCast_of_lt hamt,
      ZMod.val_natCast_of_lt hlenP] at hl
    by_contra hn
    simp [show padLength codes (shapeAbs s) < padEach (shapeAbs s) * s.answers.val by omega,
      hlt0] at hl
  have hrange : padRows (shapeAbs s) < 2 ^ 32 := by
    have hh := hs.1
    rwa [hrv, ZMod.val_natCast_of_lt (padRows_lt s)] at hh
  refine ⟨⟨hbase.1, hmask.1, hrange, ha, hfit⟩, hmv, hrv, hlv, hamount, ?_⟩
  have hh := hs.2
  rwa [hrv, ZMod.val_natCast_of_lt (padRows_lt s)] at hh

theorem padShape_soundness (codes : OnBytes.Codes) (hb : codes.base.size < P)
    (hz : codes.mask.size < P) :
    GeneralFormalCircuit.Soundness (F P) (padShapeMain codes hb hz)
      (fun _ _ => True) (fun i o _ => padShapeSpec codes i o) := by
  circuit_proof_start [padShapeMain, Gadgets.IsZeroField.circuit, publicNat,
    Gadgets.ToBits.rangeCheck, natLT, powCeil]
  obtain ⟨hm, h3, hbase, hmask, ha, hlt, hlt0, hs⟩ := h_holds
  have hv := padShape_of_values codes
    ⟨input_code, input_mainRows, input_mainDeg, input_maskRows, input_maskCode, input_answers⟩
    _ _ _ _ _ _ hm (by simpa only [sub_eq_zero] using h3) hbase hmask ha hlt hlt0 hs
  simpa only [Nat.reduceAdd] using hv

theorem padShape_completeness (codes : OnBytes.Codes) (hb : codes.base.size < P)
    (hz : codes.mask.size < P) :
    GeneralFormalCircuit.Completeness (F P) (padShapeMain codes hb hz)
      (fun i _ _ => padShapeSmall codes i) (fun i o _ => padShapeSpec codes i o) := by
  circuit_proof_start [padShapeMain, Gadgets.IsZeroField.circuit, publicNat,
    Gadgets.ToBits.rangeCheck, natLT, powCeil]
  let s : ShapeCells (F P) :=
    ⟨input_code, input_mainRows, input_mainDeg, input_maskRows, input_maskCode, input_answers⟩
  change padShapeSmall codes s at h_assumptions
  obtain ⟨hm, h3, hbase, hmask, hlt, hs⟩ := h_env
  have hbase' := hbase h_assumptions.1
  have hmask' := hmask h_assumptions.2.1
  let lb := env.get (i₀ + 2 + 2 + (codes.base.size * 2 + codes.base.size * 3) +
    codes.base.size * 2)
  let lz := env.get (i₀ + 2 + 2 +
    (codes.base.size * 2 + codes.base.size * 3 + (codes.base.size * 2 + 3)) +
    (codes.mask.size * 2 + codes.mask.size * 3) + codes.mask.size * 2)
  have hv := padShape_values codes s _ _ _ _ hm
    (by simpa only [sub_eq_zero] using h3) hbase' hmask'
  dsimp only at hv
  obtain ⟨hmv, hrv, hev, hlv⟩ := hv
  have hamount : (3 - 2 * (1 - env.get (i₀ + 1) +
      env.get (i₀ + 1) * env.get (i₀ + 2 + 1))) * input_answers =
      ((padEach (shapeAbs s) * s.answers.val : Nat) : F P) := by
    rw [hev, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hlen := padLength_small codes (shapeAbs s) h_assumptions.1 h_assumptions.2.1
  have hamt : padEach (shapeAbs s) * s.answers.val < 2 ^ 32 :=
    lt_of_le_of_lt h_assumptions.2.2.2.2 hlen
  have hsmall : natSmall ⟨(1 - env.get (i₀ + 1)) * lz + env.get (i₀ + 1) * lb,
      (3 - 2 * (1 - env.get (i₀ + 1) + env.get (i₀ + 1) *
        env.get (i₀ + 2 + 1))) * input_answers⟩ := by
    change natSmall ⟨_, _⟩
    constructor
    · rw [hlv, ZMod.val_natCast_of_lt (lt_trans hlen (record_pow_lt 32 (by omega)))]
      exact hlen
    · rw [hamount, ZMod.val_natCast_of_lt (lt_trans hamt (record_pow_lt 32 (by omega)))]
      exact hamt
  have hlt' := hlt hsmall
  have hlt0 := hlt'.2
  rw [hlv, hamount, ZMod.val_natCast_of_lt (lt_trans hlen (record_pow_lt 32 (by omega))),
    ZMod.val_natCast_of_lt (lt_trans hamt (record_pow_lt 32 (by omega))),
    if_neg (Nat.not_lt.mpr h_assumptions.2.2.2.2)] at hlt0
  have hrange : ((1 - env.get (i₀ + 1)) * input_maskRows +
      env.get (i₀ + 1) * input_mainRows).val < 2 ^ 32 := by
    rw [hrv, ZMod.val_natCast_of_lt (padRows_lt s)]
    exact h_assumptions.2.2.1
  refine ⟨⟨h_assumptions.1, h_assumptions.2.1, h_assumptions.2.2.2.1,
    hsmall, hlt0, hrange⟩, ?_⟩
  have hout := padShape_of_values codes s _ _ _ _ _ _ hm
    (by simpa only [sub_eq_zero] using h3) hbase' hmask'
    h_assumptions.2.2.2.1 hlt' hlt0 (hs hrange)
  simpa only [Nat.reduceAdd, s] using hout

def padShape (codes : OnBytes.Codes) (hb : codes.base.size < P)
    (hz : codes.mask.size < P) : GeneralFormalCircuit (F P) ShapeCells PadShape where
  main := padShapeMain codes hb hz
  Assumptions _ _ := True
  Spec i o _ := padShapeSpec codes i o
  ProverAssumptions i _ _ := padShapeSmall codes i
  ProverSpec i o _ := padShapeSpec codes i o
  soundness := padShape_soundness codes hb hz
  completeness := padShape_completeness codes hb hz

end FlashVerify.Lane.Prox.RecordFront
