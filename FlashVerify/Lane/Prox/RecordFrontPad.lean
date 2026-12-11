import FlashVerify.Lane.Prox.RecordFront

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem ceilLog2_threshold (m k : Nat) :
    2 ^ k < m ↔ k < OnBytes.ceilLog2 m := by
  unfold OnBytes.ceilLog2
  by_cases hm : m ≤ 1
  · rw [if_pos hm]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  · rw [if_neg hm, Nat.lt_succ_iff, Nat.le_log2 (by omega : m - 1 ≠ 0)]
    omega

theorem pow_prefix_sum (n c : Nat) :
    (1 : F P) + ((List.range n).map fun k =>
      if k < c then ((2 ^ k : Nat) : F P) else 0).sum =
      ((2 ^ min c n : Nat) : F P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases h : n < c
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        if_pos h]
      rw [show min c (n + 1) = n + 1 by omega, Nat.pow_succ, Nat.cast_mul]
      have hn : min c n = n := by omega
      rw [hn] at ih
      rw [show (1 : F P) +
          (((List.range n).map fun k => if k < c then ((2 ^ k : Nat) : F P) else 0).sum +
            ((2 ^ n : Nat) : F P)) =
          (1 + ((List.range n).map fun k =>
            if k < c then ((2 ^ k : Nat) : F P) else 0).sum) +
            ((2 ^ n : Nat) : F P) by ring, ih]
      norm_num
      ring
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        if_neg h, add_zero]
      rw [ih]
      congr 2
      omega

def powCeilMain (n : Nat) (hn : n ≤ 32) (x : Expression (F P)) :
    Circuit (F P) (Expression (F P)) := do
  Gadgets.ToBits.rangeCheck n (record_pow_lt n (by omega)) x
  let flags ← Circuit.map (Vector.range n) fun k =>
    natLT ⟨Expression.const ((2 ^ k : Nat) : F P), x⟩
  return 1 + cellSum ((Vector.ofFn fun k : Fin n =>
    Expression.const ((2 ^ k.val : Nat) : F P) * flags[k]).toList)

instance powCeilElaborated (n : Nat) (hn : n ≤ 32) :
    ElaboratedCircuit (F P) field field (powCeilMain n hn) := by
  elaborate_circuit

def powCeilSpec (n : Nat) (x o : F P) : Prop :=
  x.val < 2 ^ n ∧ o = ((2 ^ OnBytes.ceilLog2 x.val : Nat) : F P)

theorem powCeil_value {n : Nat} (x : F P) (hx : x.val < 2 ^ n) (flags : Vector (F P) n)
    (h : ∀ k : Fin n, flags[k] = if 2 ^ k.val < x.val then 1 else 0) :
    (1 : F P) + ((List.finRange n).map fun k =>
      ((2 ^ k.val : Nat) : F P) * flags[k]).sum =
      ((2 ^ OnBytes.ceilLog2 x.val : Nat) : F P) := by
  have hc : OnBytes.ceilLog2 x.val ≤ n := by
    by_contra hn
    have := (ceilLog2_threshold x.val n).mpr (by omega)
    omega
  have he : ((List.finRange n).map fun k =>
      ((2 ^ k.val : Nat) : F P) * flags[k]) =
      (List.range n).map fun k =>
        if k < OnBytes.ceilLog2 x.val then ((2 ^ k : Nat) : F P) else 0 := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro k _
    rw [h k]
    by_cases hk : 2 ^ k.val < x.val
    · simp [hk, (ceilLog2_threshold x.val k.val).mp hk]
    · simp [hk, show ¬k.val < OnBytes.ceilLog2 x.val from
        fun hn => hk ((ceilLog2_threshold x.val k.val).mpr hn)]
  rw [he, pow_prefix_sum, Nat.min_eq_left hc]

theorem powCeil_soundness (n : Nat) (hn : n ≤ 32) :
    GeneralFormalCircuit.Soundness (Input := field) (Output := field) (F P)
      (powCeilMain n hn) (fun _ _ => True) (fun i o _ => powCeilSpec n i o) := by
  circuit_proof_start [powCeilMain, Gadgets.ToBits.rangeCheck, natLT]
  obtain ⟨hx, hflags⟩ := h_holds
  refine ⟨hx, ?_⟩
  let flags : Vector (F P) n := Vector.ofFn fun k =>
    1 - env.get (i₀ + n + k.val * 97 + 32 + 32 + 32)
  have hflags' : ∀ k : Fin n, flags[k] = if 2 ^ k.val < input.val then 1 else 0 := by
    intro k
    have hk := (hflags k).2
    have hp := record_pow_lt k.val (by omega)
    simpa only [flags, Vector.getElem_ofFn, Vector.getElem_range, Fin.getElem_fin,
      ZMod.val_natCast_of_lt hp, circuit_norm] using hk
  have hv := powCeil_value input hx flags hflags'
  simp only [cellSum_eval, Vector.toList_ofFn, List.map_ofFn, Function.comp_def,
    circuit_norm]
  rw [List.ofFn_eq_map]
  simpa only [flags, Vector.getElem_ofFn, Vector.getElem_mapIdx,
    Fin.getElem_fin, circuit_norm] using hv

theorem powCeil_completeness (n : Nat) (hn : n ≤ 32) :
    GeneralFormalCircuit.Completeness (Input := field) (Output := field) (F P)
      (powCeilMain n hn) (fun i _ _ => i.val < 2 ^ n) (fun i o _ => powCeilSpec n i o) := by
  circuit_proof_start [powCeilMain, Gadgets.ToBits.rangeCheck, natLT]
  have hx : input.val < 2 ^ 32 := lt_of_lt_of_le h_assumptions
    (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hn)
  have hb (k : Fin n) : natSmall ⟨((2 ^ k.val : Nat) : F P), input⟩ := by
    have hp := record_pow_lt k.val (by omega)
    refine ⟨?_, hx⟩
    simpa only [ZMod.val_natCast_of_lt hp] using
      (Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (lt_of_lt_of_le k.isLt hn))
  refine ⟨⟨h_assumptions, ?_⟩, h_assumptions, ?_⟩
  · intro k
    simpa only [Vector.getElem_range, Fin.getElem_fin] using hb k
  · let flags : Vector (F P) n := Vector.ofFn fun k =>
      1 - env.get (i₀ + n + k.val * 97 + 32 + 32 + 32)
    have hflags' : ∀ k : Fin n, flags[k] = if 2 ^ k.val < input.val then 1 else 0 := by
      intro k
      have hk := h_env k (by
        simpa only [Vector.getElem_range, Fin.getElem_fin] using hb k)
      have hp := record_pow_lt k.val (by omega)
      simpa only [flags, Vector.getElem_ofFn, Vector.getElem_range, Fin.getElem_fin,
        ZMod.val_natCast_of_lt hp, circuit_norm] using hk.2
    have hv := powCeil_value input h_assumptions flags hflags'
    simp only [cellSum_eval, Vector.toList_ofFn, List.map_ofFn, Function.comp_def,
      circuit_norm]
    rw [List.ofFn_eq_map]
    simpa only [flags, Vector.getElem_ofFn, Vector.getElem_mapIdx,
      Fin.getElem_fin, circuit_norm] using hv

def powCeil (n : Nat) (hn : n ≤ 32) : GeneralFormalCircuit (F P) field field where
  main := powCeilMain n hn
  Assumptions _ _ := True
  Spec i o _ := powCeilSpec n i o
  ProverAssumptions i _ _ := i.val < 2 ^ n
  ProverSpec i o _ := powCeilSpec n i o
  soundness := powCeil_soundness n hn
  completeness := powCeil_completeness n hn

def padRows (s : OnBytes.OracleShape) : Nat :=
  if decide (0 < s.maskRows) then s.maskRows else s.mainRows

def padEach (s : OnBytes.OracleShape) : Nat :=
  if decide (0 < s.maskRows) || s.mainDeg == 3 then 1 else 3

def padPart (s : OnBytes.OracleShape) : OnBytes.Part :=
  if decide (0 < s.maskRows) then .mask else .main

def padLength (codes : OnBytes.Codes) (s : OnBytes.OracleShape) : Nat :=
  if decide (0 < s.maskRows) then (codes.mask.getD s.maskCode default).ell
  else (codes.base.getD s.code default).ell

theorem range_blocks (answers each : Nat) :
    (List.range answers).flatMap (fun i =>
      (List.range each).map fun t => each * i + t) = List.range (each * answers) := by
  induction answers with
  | zero => simp
  | succ answers ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.mul_succ, List.range_add]

theorem pad_rowBits (codes : OnBytes.Codes) (s : OnBytes.OracleShape) :
    (if (OnBytes.Send.cube codes s).hasMask then (OnBytes.Send.cube codes s).maskRowBits
      else (OnBytes.Send.cube codes s).mainRowBits) = OnBytes.ceilLog2 (padRows s) := by
  by_cases hm : 0 < s.maskRows
  · simp [OnBytes.Send.cube, padRows, hm]
  · cases hr : s.mainRows with
    | zero => simp [OnBytes.Send.cube, padRows, hm, hr, OnBytes.ceilLog2]
    | succ r => simp [OnBytes.Send.cube, padRows, hm, hr]

def padData (codes : OnBytes.Codes) (s : OnBytes.OracleShape) : List (OnBytes.Part × Nat) :=
  (List.range (padEach s * s.answers)).map fun k =>
    (padPart s, (padRows s - 1) +
      (padLength codes s - padEach s * s.answers + k) * 2 ^ OnBytes.ceilLog2 (padRows s))

/-- Strip answer labels and basis values, which frontL does not read, while
retaining the exact public pad order and every repeated place. -/
theorem padMade_data (codes : OnBytes.Codes) (s : OnBytes.OracleShape) :
    (VerifiableInference.Desc.Own.padMade codes s).map
      (fun ps => ps.map fun q => (q.part, q.index)) =
      if padLength codes s < padEach s * s.answers then none else some (padData codes s) := by
  dsimp only [VerifiableInference.Desc.Own.padMade]
  rw [pad_rowBits codes s]
  change (if padLength codes s < padEach s * s.answers then none else
    some ((List.range s.answers).flatMap fun i =>
      (List.range (padEach s)).map fun t =>
        ({ part := padPart s,
           index := (padRows s - 1) +
             (padLength codes s - padEach s * s.answers + padEach s * i + t) *
               2 ^ OnBytes.ceilLog2 (padRows s),
           answer := i, basis := OnBytes.thetaE t } : OnBytes.PadPlace))).map
      (fun ps => ps.map fun q => (q.part, q.index)) = _
  by_cases hf : padLength codes s < padEach s * s.answers
  · simp only [hf, if_true, Option.map_none]
  · simp only [hf, if_false, Option.map_some, padData]
    rw [← range_blocks s.answers (padEach s)]
    simp only [List.map_flatMap, List.map_map, Function.comp_def, Nat.add_assoc]

theorem pad_index_lt (len rows stride amount k : Nat)
    (hl : len < 2 ^ 32) (hs : stride ≤ 2 ^ 32) (hs0 : 0 < stride)
    (hr : rows ≤ stride) (ha : amount ≤ len) (hk : k < amount) :
    rows - 1 + (len - amount + k) * stride < P := by
  have hp : len - amount + k < len := by omega
  have hr' : rows - 1 < stride := by omega
  have hidx : rows - 1 + (len - amount + k) * stride < len * stride := by
    nlinarith
  have hcap : len * stride ≤ (2 ^ 32 - 1) * 2 ^ 32 :=
    Nat.mul_le_mul (by omega) hs
  have hb : (2 ^ 32 - 1) * 2 ^ 32 < P := by norm_num [P, Code.pGold_eq]
  omega

def publicNatSmall {n : Nat} (values : Vector Nat n) : Prop :=
  ∀ v ∈ values.toList, v < 2 ^ 32

def publicNatMain {n : Nat} (values : Vector Nat n) (hn : n < P)
    (index : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  (.const (bit (values.toList.all fun v => decide (v < 2 ^ 32))) : Expression (F P)) === 1
  scalarRead n hn.le ⟨Expression.const (n : F P), index,
    values.map fun v : Nat => Expression.const (v : F P)⟩

instance publicNatElaborated {n : Nat} (values : Vector Nat n) (hn : n < P) :
    ElaboratedCircuit (F P) field field (publicNatMain values hn) := by
  elaborate_circuit

def publicNatSpec {n : Nat} (values : Vector Nat n) (index out : F P) : Prop :=
  publicNatSmall values ∧ out.val = values.toList.getD index.val 0

theorem cast_getD {n : Nat} (values : Vector Nat n) (index : Nat) :
    (values.map fun v : Nat => (v : F P)).toList.getD index 0 =
      ((values.toList.getD index 0 : Nat) : F P) := by
  simp only [Vector.toList_map, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : values.toList[index]? <;> simp

theorem publicNat_getD_small {n : Nat} (values : Vector Nat n)
    (h : publicNatSmall values) (index : Nat) : values.toList.getD index 0 < 2 ^ 32 := by
  by_cases hi : index < values.toList.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (List.getElem_mem hi)
  · have hin : ¬index < n := by simpa using hi
    simp [List.getD_eq_getElem?_getD, hin]

theorem publicNat_value {n : Nat} (values : Vector Nat n) (hn : n < P)
    (index out : F P) (hsmall : publicNatSmall values)
    (hread : scalarReadSpec ⟨(n : F P), index, values.map fun v : Nat => (v : F P)⟩ out) :
    publicNatSpec values index out := by
  change out = ((values.map fun v : Nat => (v : F P)).toList.take (n : F P).val).getD index.val 0 at hread
  rw [ZMod.val_natCast_of_lt hn, List.take_of_length_le (by simp), cast_getD] at hread
  refine ⟨hsmall, ?_⟩
  rw [hread, ZMod.val_natCast_of_lt
    (lt_trans (publicNat_getD_small values hsmall index.val) (record_pow_lt 32 (by omega)))]

theorem publicNat_soundness {n : Nat} (values : Vector Nat n) (hn : n < P) :
    GeneralFormalCircuit.Soundness (Input := field) (Output := field) (F P)
      (publicNatMain values hn) (fun _ _ => True) (fun i o _ => publicNatSpec values i o) := by
  circuit_proof_start [publicNatMain, scalarRead]
  obtain ⟨hsmall, hread⟩ := h_holds
  apply publicNat_value values hn input _
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp ((bit_eq_one _).mp hsmall) v hv)
  · simpa only [eval_vector, Vector.map_map, circuit_norm, Function.comp_def] using hread

theorem publicNat_completeness {n : Nat} (values : Vector Nat n) (hn : n < P) :
    GeneralFormalCircuit.Completeness (Input := field) (Output := field) (F P)
      (publicNatMain values hn) (fun _ _ _ => publicNatSmall values)
      (fun i o _ => publicNatSpec values i o) := by
  circuit_proof_start [publicNatMain, scalarRead]
  constructor
  · apply (bit_eq_one _).mpr
    apply List.all_eq_true.mpr
    intro v hv
    exact decide_eq_true (h_assumptions v hv)
  · apply publicNat_value values hn input _ h_assumptions
    simpa only [eval_vector, Vector.map_map, circuit_norm, Function.comp_def] using h_env

def publicNat {n : Nat} (values : Vector Nat n) (hn : n < P) :
    GeneralFormalCircuit (F P) field field where
  main := publicNatMain values hn
  Assumptions _ _ := True
  Spec i o _ := publicNatSpec values i o
  ProverAssumptions _ _ _ := publicNatSmall values
  ProverSpec i o _ := publicNatSpec values i o
  soundness := publicNat_soundness values hn
  completeness := publicNat_completeness values hn

end FlashVerify.Lane.Prox.RecordFront
