import FlashVerify.Lane.Prox.RecordTensorEval
import FlashVerify.Lane.Prox.RecordForm

/-! Cell-valued tensor queries. The checked bit decomposition is shared by
the pair selectors and dense-variable reads. Recode the tensor so the already
proved evaluator at index 1 computes its entry at the input query. -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Erase coefficient-dependent elaboration syntax from callers' offsets.
The product allocates exactly one three-cell multiplication per factor. -/
@[circuit_norm] theorem product_length (n : Nat) (i : Var (ProductInput n) (F P)) :
    ElaboratedCircuit.localLength (productMain n) i = n * 3 := by
  rw [← ElaboratedCircuit.localLength_eq (main := productMain n) i 0]
  by_cases h : n = 0
  · simp [productMain, h, circuit_norm]
  · simp [productMain, h, Circuit.foldl.localLength_eq, circuit_norm, E3.Mul]

theorem indexBit_small_high (j d : Nat) (hj : j < 2 ^ 32) (hd : 32 ≤ d) :
    indexBit j d = 0 := by
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) hd
  simp [indexBit, Nat.div_eq_of_lt (lt_of_lt_of_le hj hpow)]

def queryPair (j k : Nat) (p : Pair (F P)) : Ext (F P) :=
  if indexBit j k = 1 then p.b else p.a

def queryRecode {pairs dense values : Nat} (j : Nat)
    (i : TensorCells pairs dense values (F P)) : TensorCells pairs dense values (F P) :=
  { i with
    factors := Vector.ofFn fun k =>
      let p := queryPair j k.val i.factors[k]
      ⟨p, p⟩
    denseVars := i.denseVars.map fun d => if indexBit j d.val = 1 then 0 else 1 }

theorem queryRecode_denseIndex (j : Nat) (ds : List Nat) (start : Nat) :
    OnBytes.denseIndex (ds.map fun d => if indexBit j d = 1 then 0 else 1) start 1 =
      OnBytes.denseIndex ds start j := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, OnBytes.denseIndex, ih]
    have h := Nat.mod_two_eq_zero_or_one (j / 2 ^ d)
    rcases h with h | h <;> simp [indexBit, h]

theorem queryRecode_entry {pairs dense values : Nat} (j : Nat)
    (i : TensorCells pairs dense values (F P)) :
    (tensorAbs (queryRecode j i)).entry 1 = (tensorAbs i).entry j := by
  have hp : OnBytes.pairsAt (tensorAbs (queryRecode j i)).pairs 1
      (tensorAbs i).scalar =
      OnBytes.pairsAt (tensorAbs i).pairs j (tensorAbs i).scalar := by
    rw [pairsAt_eq_fold, pairsAt_eq_fold]
    congr 1
    apply List.ext_getElem
    · simp [tensorAbs, queryRecode]
    · intro k hk hk'
      simp only [tensorAbs, queryRecode, List.getElem_map, List.getElem_take,
        Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_zipIdx, queryPair,
        indexBit, Nat.zero_add, beq_iff_eq, Fin.getElem_fin]
      split_ifs <;> rfl
  have hd : (tensorAbs (queryRecode j i)).denseVars =
      (tensorAbs i).denseVars.map (fun d => if indexBit j d = 1 then 0 else 1) := by
    simp only [tensorAbs, queryRecode, Vector.toList_map, List.map_take, List.map_map,
      Function.comp_def]
    apply congrArg (List.take i.denseCount.val)
    apply List.map_congr_left
    intro d _
    split_ifs <;> norm_num [ZMod.val_zero, ZMod.val_one, P, Code.pGold_eq]
  have hs : (tensorAbs (queryRecode j i)).scalar = (tensorAbs i).scalar := rfl
  have hf : (tensorAbs (queryRecode j i)).first = (tensorAbs i).first := rfl
  have hv : (tensorAbs (queryRecode j i)).values = (tensorAbs i).values := rfl
  simp only [OnBytes.Tensor.entry, hs, hf, hv, hd, List.isEmpty_map, hp,
    queryRecode_denseIndex]

def queryBitExpr (bits : Vector (Expression (F P)) 32) (k : Nat) : Expression (F P) :=
  bits.toList.getD k 0

def queryPairExpr (b : Expression (F P)) (p : Pair (Expression (F P))) :
    Ext (Expression (F P)) :=
  ⟨p.a.c0 + b * (p.b.c0 - p.a.c0),
   p.a.c1 + b * (p.b.c1 - p.a.c1),
   p.a.c2 + b * (p.b.c2 - p.a.c2)⟩

structure QueryTensorInput (pairs dense values : Nat) (F : Type) where
  index : F
  tensor : TensorCells pairs dense values F
deriving ProvableStruct

def queryPrepareMain (pairs dense values : Nat)
    (i : Var (QueryTensorInput pairs dense values) (F P)) :
    Circuit (F P) (Var (TensorCells pairs dense values) (F P)) := do
  let bits ← Gadgets.toBits 32 (record_pow_lt 32 (by omega)) i.index
  let ps ← Circuit.map (Vector.ofFn fun k : Fin pairs =>
    queryPairExpr (queryBitExpr bits k.val) i.tensor.factors[k]) witnessEq
  let ds ← Circuit.map i.tensor.denseVars fun d => do
    let b ← select 32 ⟨d, bits.map fun b => ⟨b, 0, 0⟩⟩
    return 1 - b.c0
  return { i.tensor with factors := ps.map fun p => ⟨p, p⟩, denseVars := ds }

instance queryPrepareElaborated (pairs dense values : Nat) :
    ElaboratedCircuit (F P) (QueryTensorInput pairs dense values)
      (TensorCells pairs dense values) (queryPrepareMain pairs dense values) := by
  elaborate_circuit

theorem query_bits_getD (j : F P) (hj : j.val < 2 ^ 32) (k : Nat) :
    (Utils.Bits.fieldToBits 32 j).toList.getD k 0 = (indexBit j.val k : F P) := by
  by_cases hk : k < 32
  · simpa only [List.getD_eq_getElem?_getD, Vector.getElem?_toList, hk,
      Vector.getElem?_eq_getElem, Option.getD_some, Utils.Bits.getElem_fieldToBits,
      Nat.shiftRight_eq_div_pow, indexBit] using
      (Utils.Bits.getElem_fieldToBits j k hk)
  · rw [indexBit_small_high j.val k hj (by omega)]
    simp [List.getD_eq_getElem?_getD, hk]

theorem query_pair_value (j k : Nat) (p : Pair (F P)) :
    (⟨p.a.c0 + (indexBit j k : F P) * (p.b.c0 - p.a.c0),
      p.a.c1 + (indexBit j k : F P) * (p.b.c1 - p.a.c1),
      p.a.c2 + (indexBit j k : F P) * (p.b.c2 - p.a.c2)⟩ : Ext (F P)) =
      queryPair j k p := by
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ k) with h | h <;>
    simp [indexBit, h, queryPair]

-- Soundness/completeness of the recoding are proved before composing the
-- fixed-index evaluator, so no query/evaluation equality is a caller binding.

theorem queryPairExpr_value (env : Environment (F P))
    (bits : Vector (Expression (F P)) 32) (j : F P) (hj : j.val < 2 ^ 32)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 32 j)
    (k : Nat) (p : Pair (Expression (F P))) (v : Pair (F P))
    (hp : ProvableStruct.eval env p = v) :
    ProvableStruct.eval env (queryPairExpr (queryBitExpr bits k) p) =
      queryPair j.val k v := by
  have hbit : env (queryBitExpr bits k) = (indexBit j.val k : F P) := by
    rw [queryBitExpr, ← query_bits_getD j hj k, ← hb]
    by_cases hk : k < 32
    · simp [List.getD_eq_getElem?_getD, Vector.toList_map, hk]
    · simp [List.getD_eq_getElem?_getD, Vector.toList_map, hk, circuit_norm]
  have ha := congrArg (fun p : Pair (F P) => p.a) hp
  have hbb := congrArg (fun p : Pair (F P) => p.b) hp
  dsimp only at ha hbb
  rw [pair_eval_a] at ha
  rw [pair_eval_b] at hbb
  rw [← query_pair_value]
  rw [← ha, ← hbb]
  simp only [queryPairExpr, ext_eval, Expression.eval, hbit, neg_one_mul, sub_eq_add_neg]

theorem queryBitData_eval (env : Environment (F P))
    (bits : Vector (Expression (F P)) 32) :
    eval env (bits.map fun b => (⟨b, 0, 0⟩ : Ext (Expression (F P)))) =
      (bits.map (Expression.eval env)).map fun b => (⟨b, 0, 0⟩ : Ext (F P)) := by
  simp only [eval_vector, Vector.map_map, Function.comp_def]
  congr 1
  funext b
  rw [ProvableStruct.eval_eq_eval, ext_eval]
  rfl

theorem queryBitData_select (j d : F P) (hj : j.val < 2 ^ 32) (o : Ext (F P))
    (h : selectSpec ⟨d, (Utils.Bits.fieldToBits 32 j).map fun b => ⟨b, 0, 0⟩⟩ o) :
    o.c0 = (indexBit j.val d.val : F P) := by
  rw [selectSpec, selectSum_getD (by norm_num [P, Code.pGold_eq])] at h
  have hh := congrArg Code.Cubic.c0 h
  simp only [toE] at hh
  rw [← query_bits_getD j hj d.val]
  by_cases hd : d.val < 32
  · simpa [List.getD_eq_getElem?_getD, hd] using hh
  · simpa [List.getD_eq_getElem?_getD, hd] using hh

theorem queryBit_complement (j d : Nat) :
    (1 - (indexBit j d : F P)) = if indexBit j d = 1 then 0 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ d) with h | h <;> simp [indexBit, h]

theorem ext_cells_eq (a b : Ext (F P))
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a
  cases b
  simp_all

theorem pair_cells_eq (a b : Pair (F P)) (ha : a.a = b.a) (hb : a.b = b.b) : a = b := by
  cases a
  cases b
  simp_all

theorem queryPrepare_soundness (pairs dense values : Nat) :
    GeneralFormalCircuit.Soundness (F P) (queryPrepareMain pairs dense values)
      (fun _ _ => True) (fun i o _ =>
        i.index.val < 2 ^ 32 ∧ o = queryRecode i.index.val i.tensor) := by
  circuit_proof_start [queryPrepareMain, Gadgets.toBits, select, witnessEq]
  obtain ⟨hi, hscalar, hpc, hdc, hvc, hf, hd, hfirst, hdata⟩ := h_input
  obtain ⟨hb, hp, hds⟩ := h_holds
  refine ⟨hb.1, ?_⟩
  unfold queryRecode
  congr 1
  · apply Vector.ext
    intro k hk
    have hread := getElem_eval_vector env input_var_tensor_factors k hk
    rw [hf] at hread
    have hv := queryPairExpr_value env _ input_index hb.1 hb.2 k
      input_var_tensor_factors[k] input_tensor_factors[k]
      ((ProvableStruct.eval_eq_eval _ _).symm.trans hread)
    have hh := hp ⟨k, hk⟩
    have hout : (⟨env.get (i₀ + 32 + k * 3), env.get (i₀ + 32 + k * 3 + 1),
        env.get (i₀ + 32 + k * 3 + 1 + 1)⟩ : Ext (F P)) =
        queryPair input_index.val k input_tensor_factors[k] := by
      rw [← hv]
      exact ext_cells_eq _ _ hh.1 hh.2.1 hh.2.2
    simp only [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx,
      Vector.getElem_ofFn, Fin.getElem_fin]
    apply pair_cells_eq
    · rw [ProvableStruct.eval_eq_eval, pair_eval_a, ext_eval]
      exact hout
    · rw [ProvableStruct.eval_eq_eval, pair_eval_b, ext_eval]
      exact hout
  · apply Vector.ext
    intro k hk
    have hread := congrArg (fun v : Vector (F P) dense => v[k]) hd
    simp only [Vector.getElem_map] at hread
    have hh := hds ⟨k, hk⟩
    rw [queryBitData_eval, hb.2, hread] at hh
    have hc := queryBitData_select input_index input_tensor_denseVars[k] hb.1 _ hh
    simp only [Vector.getElem_map, Vector.getElem_mapIdx, circuit_norm]
    change 1 - env.get (i₀ + 32 + pairs * 3 + k * 67 + 64) = _
    rw [show env.get (i₀ + 32 + pairs * 3 + k * 67 + 64) =
      (indexBit input_index.val input_tensor_denseVars[k].val : F P) by
        simpa only [Nat.reduceMul] using hc]
    exact queryBit_complement _ _

theorem queryPrepare_completeness (pairs dense values : Nat) :
    GeneralFormalCircuit.Completeness (F P) (queryPrepareMain pairs dense values)
      (fun i _ _ => i.index.val < 2 ^ 32) (fun _ _ _ => True) := by
  circuit_proof_start [queryPrepareMain, Gadgets.toBits, select, witnessEq]
  exact ⟨h_assumptions, h_env.2.1⟩

def queryPrepare (pairs dense values : Nat) :
    GeneralFormalCircuit (F P) (QueryTensorInput pairs dense values)
      (TensorCells pairs dense values) where
  main := queryPrepareMain pairs dense values
  Assumptions _ _ := True
  Spec i o _ := i.index.val < 2 ^ 32 ∧ o = queryRecode i.index.val i.tensor
  ProverAssumptions i _ _ := i.index.val < 2 ^ 32
  soundness := queryPrepare_soundness pairs dense values
  completeness := queryPrepare_completeness pairs dense values

def queryTensorMain (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (i : Var (QueryTensorInput pairs dense values) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let t ← queryPrepare pairs dense values i
  tensorCells pairs dense values hp hd hv hc 1 (by norm_num) t

def queryTensorLength (pairs dense values : Nat) : Nat :=
  11 * pairs + 200 * dense + 7 * values + 80

instance queryTensorElaborated (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    ElaboratedCircuit (F P) (QueryTensorInput pairs dense values) Ext
      (queryTensorMain pairs dense values hp hd hv hc) := by
  elaborate_circuit_with { localLength _ := queryTensorLength pairs dense values }
    using (by
      refine ⟨?_, fun _ _ => rfl, fun _ h => h⟩
      intro i
      simp only [queryTensorLength, circuit_norm]
      omega)

def queryTensorSmall {pairs dense values : Nat}
    (i : QueryTensorInput pairs dense values (F P)) : Prop :=
  i.index.val < 2 ^ 32 ∧ tensorCellsSmall i.tensor

theorem queryRecode_small {pairs dense values : Nat} (j : Nat)
    (i : TensorCells pairs dense values (F P)) :
    tensorCellsSmall (queryRecode j i) ↔ tensorCellsSmall i := Iff.rfl

theorem queryTensor_soundness (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Soundness (F P) (queryTensorMain pairs dense values hp hd hv hc)
      (fun _ _ => True) (fun i o _ =>
        i.index.val < 2 ^ 32 ∧ element o = (tensorAbs i.tensor).entry i.index.val) := by
  circuit_proof_start [queryTensorMain, queryPrepare, tensorCells]
  obtain ⟨hprep, hout⟩ := h_holds
  refine ⟨hprep.1, ?_⟩
  rw [hprep.2] at hout
  exact hout.trans (queryRecode_entry _ _)

theorem queryTensor_completeness (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Completeness (F P)
      (queryTensorMain pairs dense values hp hd hv hc)
      (fun i _ _ => queryTensorSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [queryTensorMain, queryPrepare, tensorCells]
  obtain ⟨hi, ht⟩ := h_assumptions
  obtain ⟨hprep, hout⟩ := h_env
  refine ⟨hi, ?_⟩
  rw [(hprep hi).2]
  exact ht

def queryTensor (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit (F P) (QueryTensorInput pairs dense values) Ext where
  main := queryTensorMain pairs dense values hp hd hv hc
  Assumptions _ _ := True
  Spec i o _ := i.index.val < 2 ^ 32 ∧
    element o = (tensorAbs i.tensor).entry i.index.val
  ProverAssumptions i _ _ := queryTensorSmall i
  soundness := queryTensor_soundness pairs dense values hp hd hv hc
  completeness := queryTensor_completeness pairs dense values hp hd hv hc

end FlashVerify.Lane.Prox.Record
