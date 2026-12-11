import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Lane.Prox.RecordRun

/-! # Dense-variable index computation from cells -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def indexBit (j d : Nat) : Nat := j / 2 ^ d % 2

def bitData (j : Nat) : Vector (Ext (F P)) 64 :=
  Vector.ofFn fun k => ⟨(indexBit j k.val : F P), 0, 0⟩

def bitExprData (j : Nat) : Vector (Ext (Expression (F P))) 64 :=
  Vector.ofFn fun k => ⟨Expression.const (indexBit j k.val : F P), 0, 0⟩

def bitAtMain (j : Nat) (d : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  let r ← select 64 ⟨d, bitExprData j⟩
  return r.c0

instance bitAtElaborated (j : Nat) :
    ElaboratedCircuit (F P) field field (bitAtMain j) := by
  elaborate_circuit

theorem indexBit_high (j d : Nat) (hj : j < 2 ^ 64) (hd : 64 ≤ d) :
    indexBit j d = 0 := by
  have hpow : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  simp [indexBit, Nat.div_eq_of_lt (lt_of_lt_of_le hj hpow)]

theorem bitData_value (j : Nat) (hj : j < 2 ^ 64) (d : Nat) :
    toE ((bitData j).toList.getD d ⟨0, 0, 0⟩) =
      (⟨(indexBit j d : F P), 0, 0⟩ : Cb.Gl.E) := by
  by_cases hd : d < 64
  · simp [bitData, List.getD_eq_getElem?_getD, hd, toE]
  · rw [indexBit_high j d hj (by omega)]
    simp [List.getD_eq_getElem?_getD, hd, toE]

theorem bitAt_soundness (j : Nat) (hj : j < 2 ^ 64) :
    Soundness (Input := field) (Output := field) (F P) (bitAtMain j)
      (fun _ => True) (fun d o => o = (indexBit j d.val : F P)) := by
  circuit_proof_start [bitAtMain, select]
  have he : eval env (bitExprData j) = bitData j := by
    apply Vector.ext
    intro k hk
    simp [bitExprData, bitData, eval_vector, ext_eval, circuit_norm, explicit_provable_type]
  rw [he] at h_holds
  have hr := h_holds
  rw [selectSpec, selectSum_getD (by norm_num [P, Code.pGold_eq]),
    bitData_value j hj] at hr
  exact congrArg Code.Cubic.c0 hr

theorem bitAt_completeness (j : Nat) :
    Completeness (Input := field) (Output := field) (F P) (bitAtMain j)
      (fun _ => True) := by
  circuit_proof_start [bitAtMain, select]

def bitAt (j : Nat) (hj : j < 2 ^ 64) : FormalCircuit (F P) field field where
  main := bitAtMain j
  Spec d o := o = (indexBit j d.val : F P)
  soundness := bitAt_soundness j hj
  completeness := bitAt_completeness j

theorem denseIndex_shift (ds : List Nat) (i j : Nat) :
    OnBytes.denseIndex ds i j = 2 ^ i * OnBytes.denseIndex ds 0 j := by
  induction ds generalizing i with
  | nil => simp [OnBytes.denseIndex]
  | cons d ds ih =>
    simp only [OnBytes.denseIndex]
    rw [ih (i + 1), ih 1]
    simp only [Nat.pow_zero, Nat.pow_one, Nat.pow_succ]
    ring

theorem denseIndex_lt (ds : List Nat) (j : Nat) :
    OnBytes.denseIndex ds 0 j < 2 ^ ds.length := by
  induction ds with
  | nil => simp [OnBytes.denseIndex]
  | cons d ds ih =>
    rw [OnBytes.denseIndex, denseIndex_shift ds 1]
    have hb : j / 2 ^ d % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [List.length_cons, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.pow_succ]
    omega

theorem denseIndex_zipIdx (ds : List Nat) (i j : Nat) :
    OnBytes.denseIndex ds i j =
      (ds.zipIdx.map fun p => indexBit j p.1 * 2 ^ (i + p.2)).sum := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    simp only [OnBytes.denseIndex, List.zipIdx_cons', List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, Nat.add_zero, indexBit]
    rw [ih]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p _
    dsimp only [Prod.map]
    congr 2
    omega

structure DenseIndexInput (n : Nat) (F : Type) where
  count : F
  vars : Vector F n
deriving ProvableStruct

def denseIndexExpr {n : Nat} (mask bits : Vector (Expression (F P)) n) :
    Expression (F P) :=
  cellSum ((List.finRange n).map fun k =>
    mask[k] * bits[k] * Expression.const ((2 ^ k.val : Nat) : F P))

def denseIndexMain (n : Nat) (hn : n ≤ P) (j : Nat) (hj : j < 2 ^ 64)
    (i : Var (DenseIndexInput n) (F P)) : Circuit (F P) (Expression (F P)) := do
  let mask ← prefixCircuit n hn i.count
  let bits ← Circuit.map i.vars (bitAt j hj)
  let result <== denseIndexExpr mask bits
  return result

instance denseIndexElaborated (n : Nat) (hn : n ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (DenseIndexInput n) field (denseIndexMain n hn j hj) := by
  elaborate_circuit

def denseIndexSpec {n : Nat} (j : Nat) (i : DenseIndexInput n (F P)) (o : F P) : Prop :=
  o = (OnBytes.denseIndex ((i.vars.toList.take i.count.val).map ZMod.val) 0 j : F P)

theorem denseIndex_prefix_sum {n : Nat} (j : Nat) (i : DenseIndexInput n (F P)) :
    (((List.finRange n).map fun k =>
      if k.val < i.count.val then indexBit j i.vars[k].val * 2 ^ k.val else 0).sum) =
      OnBytes.denseIndex ((i.vars.toList.take i.count.val).map ZMod.val) 0 j := by
  have prefix_sum (xs : List Nat) (count : Nat) :
      (xs.zipIdx.map (fun p => if p.2 < count then p.1 else 0)).sum =
        (xs.take count).sum := by
    induction xs generalizing count with
    | nil => simp
    | cons x xs ih =>
      cases count with
      | zero => simp
      | succ count =>
        simpa only [List.zipIdx_cons', List.map_cons, List.map_map,
          Function.comp_def, Prod.map, id_eq, Nat.zero_lt_succ, if_true, Nat.add_lt_add_iff_right,
          List.sum_cons, List.take_succ_cons] using congrArg (x + ·) (ih count)
  let raw := (List.finRange n).map fun k => indexBit j i.vars[k].val * 2 ^ k.val
  have hl : ((List.finRange n).map fun k =>
      if k.val < i.count.val then indexBit j i.vars[k].val * 2 ^ k.val else 0) =
      raw.zipIdx.map (fun p => if p.2 < i.count.val then p.1 else 0) := by
    apply List.ext_getElem
    · simp [raw]
    · intro k hk hk'
      simp [raw]
  rw [hl, prefix_sum, denseIndex_zipIdx]
  congr 1
  apply List.ext_getElem
  · simp [raw]
  · intro k hk hk'
    simp [raw]

theorem cast_nat_list_sum (xs : List Nat) :
    (xs.sum : F P) = (xs.map (fun x : Nat => (x : F P))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem denseIndexExpr_value {n : Nat} (j : Nat)
    (env : Environment (F P)) (i : DenseIndexInput n (F P))
    (mask bits : Vector (Expression (F P)) n)
    (hm : ∀ k : Fin n, env mask[k] = if k.val < i.count.val then 1 else 0)
    (hb : ∀ k : Fin n, env bits[k] = (indexBit j i.vars[k].val : F P)) :
    env (denseIndexExpr mask bits) =
      (OnBytes.denseIndex ((i.vars.toList.take i.count.val).map ZMod.val) 0 j : F P) := by
  rw [denseIndexExpr, cellSum_eval, ← denseIndex_prefix_sum j i, cast_nat_list_sum]
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro k _
  have hm' := hm k
  have hb' := hb k
  simp only [Fin.getElem_fin] at hm' hb'
  simp only [circuit_norm, Fin.getElem_fin]
  rw [hm', hb']
  split <;> simp [Nat.cast_mul]

theorem denseIndex_soundness (n : Nat) (hn : n ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    Soundness (Input := DenseIndexInput n) (Output := field)
      (F P) (denseIndexMain n hn j hj) (fun _ => True) (denseIndexSpec j) := by
  circuit_proof_start [denseIndexMain, prefixCircuit, bitAt]
  obtain ⟨hc, hv⟩ := h_input
  obtain ⟨hm, hb, ho⟩ := h_holds
  unfold denseIndexSpec
  rw [ho]
  apply denseIndexExpr_value j env
  · intro k
    simpa only [prefixSpec, Fin.getElem_fin, eval_vector, Vector.getElem_map] using hm k
  · intro k
    have hread := congrArg (fun v : Vector (F P) n => v[k]) hv
    simp only [Fin.getElem_fin, Vector.getElem_map] at hread
    simpa only [Fin.getElem_fin, Vector.getElem_mapIdx, circuit_norm, hread] using hb k

theorem denseIndex_completeness (n : Nat) (hn : n ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    Completeness (Input := DenseIndexInput n) (Output := field)
      (F P) (denseIndexMain n hn j hj) (fun _ => True) := by
  circuit_proof_start [denseIndexMain, prefixCircuit, bitAt]
  simp_all [Nat.add_comm]

def denseIndexCircuit (n : Nat) (hn : n ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    FormalCircuit (F P) (DenseIndexInput n) field where
  main := denseIndexMain n hn j hj
  Spec := denseIndexSpec j
  soundness := denseIndex_soundness n hn j hj
  completeness := denseIndex_completeness n hn j hj

structure DenseSliceInput (dense values : Nat) (F : Type) where
  count : F
  vars : Vector F dense
  first : F
  valueCount : F
  data : Vector (Ext F) values
deriving ProvableStruct

def denseSliceSmall {dense values : Nat} (i : DenseSliceInput dense values (F P)) : Prop :=
  (dense ≠ 0 ∧ i.count ≠ 0) → i.first.val < 2 ^ 32

def denseSliceMain (dense values : Nat) (hd : dense ≤ P) (hv : values ≤ P)
    (j : Nat) (hj : j < 2 ^ 64)
    (i : Var (DenseSliceInput dense values) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let idx ← denseIndexCircuit dense hd j hj ⟨i.count, i.vars⟩
  let empty ← Gadgets.IsZeroField.circuit i.count
  let active : Expression (F P) := if dense = 0 then 0 else 1 - empty
  let start <== active * i.first
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) start
  let coefficient ← prefixRead values hv ⟨i.valueCount, start + idx, i.data⟩
  witnessEq ⟨1 + active * (coefficient.c0 - 1),
    active * coefficient.c1, active * coefficient.c2⟩

instance denseSliceElaborated (dense values : Nat) (hd : dense ≤ P) (hv : values ≤ P)
    (j : Nat) (hj : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (DenseSliceInput dense values) Ext
      (denseSliceMain dense values hd hv j hj) := by
  elaborate_circuit

def denseSliceSpec {dense values : Nat} (j : Nat)
    (i : DenseSliceInput dense values (F P)) (o : Ext (F P)) : Prop :=
  let ds := (i.vars.toList.take i.count.val).map ZMod.val
  element o = if ds.isEmpty then OnBytes.oneE else
    ((i.data.toList.take i.valueCount.val).toArray.map element).getD
      (i.first.val + OnBytes.denseIndex ds 0 j) OnBytes.zeroE

theorem dense_vars_empty {n : Nat} (count : F P) (vars : Vector (F P) n) :
    ((vars.toList.take count.val).map ZMod.val).isEmpty = true ↔ n = 0 ∨ count = 0 := by
  simp only [List.isEmpty_iff_length_eq_zero, List.length_map, List.length_take,
    Vector.length_toList, Nat.min_eq_zero_iff, ZMod.val_eq_zero]
  tauto

theorem denseSlice_value {dense values : Nat} (hcap : dense ≤ 31) (j : Nat)
    (i : DenseSliceInput dense values (F P)) (idx start active : F P)
    (coefficient o : Ext (F P))
    (hi : denseIndexSpec j ⟨i.count, i.vars⟩ idx)
    (ha : active = if dense = 0 ∨ i.count = 0 then 0 else 1)
    (hs : start = active * i.first) (hbound : start.val < 2 ^ 32)
    (hc : prefixReadSpec ⟨i.valueCount, start + idx, i.data⟩ coefficient)
    (hout : toE o = if active = 0 then 1 else toE coefficient) :
    denseSliceSpec j i o := by
  let ds := (i.vars.toList.take i.count.val).map ZMod.val
  have hlen : ds.length ≤ dense := by simp [ds]
  have hidx32 : OnBytes.denseIndex ds 0 j < 2 ^ 32 := by
    have hidx := denseIndex_lt ds j
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat))
      (show ds.length ≤ 32 by omega)
    omega
  have hi' : idx.val = OnBytes.denseIndex ds 0 j := by
    rw [hi, ZMod.val_natCast_of_lt (lt_trans hidx32 (record_pow_lt 32 (by omega)))]
  unfold denseSliceSpec
  change enc (toE o) = _
  rw [hout]
  by_cases he : dense = 0 ∨ i.count = 0
  · have hempty := (dense_vars_empty i.count i.vars).2 he
    have ha0 : active = 0 := by rw [ha, if_pos he]
    rw [ha0, if_pos rfl, hempty]
    exact enc_one
  · have hnonempty : ds.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun h => he ((dense_vars_empty i.count i.vars).1 h))
    have hs' : start = i.first := by simp [hs, ha, he]
    have hsmall : i.first.val < 2 ^ 32 := by simpa only [hs'] using hbound
    have hread := hc
    unfold prefixReadSpec at hread
    rw [hs', small_add_val _ _ hsmall (by rw [hi']; exact hidx32), hi'] at hread
    have ha1 : active = 1 := by rw [ha, if_neg he]
    rw [ha1, if_neg one_ne_zero, hnonempty]
    exact hread

theorem denseSlice_soundness (dense values : Nat) (hcap : dense ≤ 31)
    (hd : dense ≤ P) (hv : values ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P) (denseSliceMain dense values hd hv j hj)
      (fun _ _ => True) (fun i o _ => denseSliceSpec j i o) := by
  circuit_proof_start [denseSliceMain, denseIndexCircuit, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, prefixRead, witnessEq]
  obtain ⟨hcount, hvars, hfirst, hvalueCount, hdata⟩ := h_input
  obtain ⟨hidx, hempty, hstart, hbound, hread, ho0, ho1, ho2⟩ := h_holds
  refine denseSlice_value hcap j _ _ _ _ _ _ hidx ?_ hstart hbound hread ?_
  · by_cases hn : dense = 0 <;> by_cases hc : input_count = 0 <;>
      simp [hn, hc, hempty, circuit_norm]
  · by_cases hn : dense = 0 <;> by_cases hc : input_count = 0 <;>
      apply Code.Cubic.ext <;>
      simp_all [hn, hc, toE, circuit_norm, explicit_provable_type] <;> rfl

theorem denseSlice_completeness (dense values : Nat)
    (hd : dense ≤ P) (hv : values ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P) (denseSliceMain dense values hd hv j hj)
      (fun i _ _ => denseSliceSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [denseSliceMain, denseIndexCircuit, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, prefixRead, witnessEq]
  obtain ⟨hcount, hvars, hfirst, hvalueCount, hdata⟩ := h_input
  obtain ⟨hidx, hempty, hstart, hread, hout⟩ := h_env
  by_cases hn : dense = 0 <;> by_cases hc : input_count = 0 <;>
    simp_all [hn, hc, denseSliceSmall, circuit_norm]

def denseSlice (dense values : Nat) (hcap : dense ≤ 31)
    (hd : dense ≤ P) (hv : values ≤ P) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit (F P) (DenseSliceInput dense values) Ext where
  main := denseSliceMain dense values hd hv j hj
  Assumptions _ _ := True
  Spec i o _ := denseSliceSpec j i o
  ProverAssumptions i _ _ := denseSliceSmall i
  soundness := denseSlice_soundness dense values hcap hd hv j hj
  completeness := denseSlice_completeness dense values hd hv j hj

end FlashVerify.Lane.Prox.Record
