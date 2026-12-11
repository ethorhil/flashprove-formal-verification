import FlashVerify.Lane.Prox.Record

/-!
# Cell-indexed reads for PX-R

The index is a cell, not a layout argument. Each equality selector is computed
by IsZeroField. Reads beyond the vector return zero, including empty vectors.
No supplied lookup result or lookup-success hypothesis is used.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def cellSum : List (Expression (F P)) → Expression (F P)
  | [] => 0
  | x :: xs => x + cellSum xs

theorem cellSum_eval (env : Environment (F P)) :
    ∀ xs : List (Expression (F P)), env (cellSum xs) = (xs.map env).sum
  | [] => by simp [cellSum, circuit_norm]
  | x :: xs => by simp [cellSum, circuit_norm, cellSum_eval env xs]

theorem select_sum_c0 {α : Type} (f : α → Cb.Gl.E) :
    ∀ xs : List α, (xs.map f).sum.c0 = (xs.map fun x => (f x).c0).sum
  | [] => rfl
  | x :: xs => by simp [Code.Cubic.add_c0, select_sum_c0 f xs]

theorem select_sum_c1 {α : Type} (f : α → Cb.Gl.E) :
    ∀ xs : List α, (xs.map f).sum.c1 = (xs.map fun x => (f x).c1).sum
  | [] => rfl
  | x :: xs => by simp [Code.Cubic.add_c1, select_sum_c1 f xs]

theorem select_sum_c2 {α : Type} (f : α → Cb.Gl.E) :
    ∀ xs : List α, (xs.map f).sum.c2 = (xs.map fun x => (f x).c2).sum
  | [] => rfl
  | x :: xs => by simp [Code.Cubic.add_c2, select_sum_c2 f xs]

structure SelectInput (n : Nat) (F : Type) where
  index : F
  data : Vector (Ext F) n
deriving ProvableStruct

def selectKeys (n : Nat) (index : Expression (F P)) : Vector (Expression (F P)) n :=
  Vector.ofFn fun k => index - Expression.const (k.val : F P)

def weightedExpr {n : Nat} (weights : Vector (Expression (F P)) n)
    (data : Vector (Ext (Expression (F P))) n) : Ext (Expression (F P)) :=
  ⟨cellSum ((List.finRange n).map fun k => weights[k] * data[k].c0),
   cellSum ((List.finRange n).map fun k => weights[k] * data[k].c1),
   cellSum ((List.finRange n).map fun k => weights[k] * data[k].c2)⟩

def selectMain (n : Nat) (i : Var (SelectInput n) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let flags ← Circuit.map (selectKeys n i.index) Gadgets.IsZeroField.circuit
  witnessEq (weightedExpr flags i.data)

instance selectElaborated (n : Nat) :
    ElaboratedCircuit (F P) (SelectInput n) Ext (selectMain n) := by
  elaborate_circuit

def selectSum {n : Nat} (index : F P) (data : Vector (Ext (F P)) n) : Cb.Gl.E :=
  ((List.finRange n).map fun k =>
    if index = (k.val : F P) then toE data[k] else 0).sum

def selectSpec {n : Nat} (i : SelectInput n (F P)) (o : Ext (F P)) : Prop :=
  toE o = selectSum i.index i.data

theorem ext_eval (env : Environment (F P)) (x : Ext (Expression (F P))) :
    ProvableStruct.eval env x = ⟨env x.c0, env x.c1, env x.c2⟩ := by
  rcases x with ⟨a, b, c⟩
  simp only [ProvableStruct.eval, Ext.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go
  dsimp only
  simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]

theorem weightedExpr_eval {n : Nat} (env : Environment (F P))
    (weights : Vector (Expression (F P)) n)
    (data : Vector (Ext (Expression (F P))) n) :
    toE (ProvableStruct.eval env (weightedExpr weights data)) =
      ((List.finRange n).map fun k =>
        (env weights[k] : Cb.Gl.F) • toE (ProvableStruct.eval env data[k])).sum := by
  apply Code.Cubic.ext <;>
    simp only [weightedExpr, ext_eval, toE, cellSum_eval,
      select_sum_c0, select_sum_c1, select_sum_c2, List.map_map, Code.Cubic.smul_c0,
      Code.Cubic.smul_c1, Code.Cubic.smul_c2, Function.comp_def]
  all_goals rfl

theorem select_soundness (n : Nat) :
    Soundness (F P) (selectMain n) (fun _ => True) selectSpec := by
  circuit_proof_start [selectMain, Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hi, hd⟩ := h_input
  obtain ⟨hf, h0, h1, h2⟩ := h_holds
  have hread : ∀ k : Fin n,
      ProvableStruct.eval env input_var_data[k] = input_data[k] := by
    intro k
    have he := getElem_eval_vector env input_var_data k.val k.isLt
    rw [hd] at he
    simpa only [Fin.getElem_fin] using
      (ProvableStruct.eval_eq_eval env input_var_data[k.val]).symm.trans he
  have hflag : ∀ k : Fin n,
      env (var ⟨i₀ + k.val * 2 + 1⟩) =
        if input_index = (k.val : F P) then 1 else 0 := by
    intro k
    simpa only [selectKeys, Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm,
      sub_eq_zero, hi] using hf k
  let fs : Vector (Expression (F P)) n := Vector.mapIdx (fun k (_ : Expression (F P)) =>
    var ⟨i₀ + k * 2 + 1⟩) (selectKeys n input_var_index)
  have ho : toE (⟨env.get (i₀ + n * 2), env.get (i₀ + n * 2 + 1),
      env.get (i₀ + n * 2 + 1 + 1)⟩ : Ext (F P)) =
      toE (ProvableStruct.eval env (weightedExpr fs input_var_data)) := by
    apply Code.Cubic.ext
    · exact h0
    · exact h1
    · exact h2
  change toE (⟨env.get (i₀ + n * 2), env.get (i₀ + n * 2 + 1),
      env.get (i₀ + n * 2 + 1 + 1)⟩ : Ext (F P)) = selectSum input_index input_data
  rw [ho, weightedExpr_eval]
  unfold selectSum
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [fs, Fin.getElem_fin, Vector.getElem_mapIdx]
  rw [show ProvableStruct.eval env input_var_data[k.val] = input_data[k.val] by
    simpa only [Fin.getElem_fin] using hread k]
  change (env.get (i₀ + k.val * 2 + 1) : Cb.Gl.F) • toE input_data[k.val] = _
  rw [show env.get (i₀ + k.val * 2 + 1) =
    (if input_index = (k.val : F P) then 1 else 0) from hflag k]
  split <;> simp

theorem select_completeness (n : Nat) :
    Completeness (F P) (selectMain n) (fun _ => True) := by
  circuit_proof_start [selectMain, Gadgets.IsZeroField.circuit, witnessEq]
  simpa only [Nat.add_comm] using h_env.2

def select (n : Nat) : FormalCircuit (F P) (SelectInput n) Ext where
  main := selectMain n
  Spec := selectSpec
  soundness := select_soundness n
  completeness := select_completeness n

theorem sum_indicator (keys : List Nat) (hkeys : keys.Nodup)
    (index : Nat) (f : Nat → Cb.Gl.E) :
    (keys.map (fun k => if index = k then f k else 0)).sum =
      if index ∈ keys then f index else 0 := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    have hn := List.nodup_cons.mp hkeys
    rw [List.map_cons, List.sum_cons, ih hn.2]
    by_cases he : index = k
    · subst index
      simp [hn.1]
    · simp [he]

/-- A capacity bound prevents field aliases among the constant keys. No
bound on the input index is needed; absent indices give zero. -/
theorem selectSum_getD {n : Nat} (hn : n ≤ P) (index : F P)
    (data : Vector (Ext (F P)) n) :
    selectSum index data = toE (data.toList.getD index.val ⟨0, 0, 0⟩) := by
  have heq (k : Fin n) : index = (k.val : F P) ↔ index.val = k.val := by
    rw [← val_eq_iff, ZMod.val_natCast_of_lt (by omega)]
  have he : selectSum index data =
      ((List.range n).map fun k =>
        if index.val = k then toE (data.toList.getD k ⟨0, 0, 0⟩) else 0).sum := by
    unfold selectSum
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    simp [heq, List.getD_eq_getElem?_getD]
  rw [he, sum_indicator _ List.nodup_range]
  by_cases hi : index.val < n
  · simp [List.mem_range, hi]
  · simp [List.mem_range, hi, List.getD_eq_getElem?_getD, toE]
    rfl

theorem select_value {n : Nat} (hn : n ≤ P) (i : SelectInput n (F P))
    (o : Ext (F P)) (h : selectSpec i o) :
    element o = (i.data.toArray.map element).getD i.index.val OnBytes.zeroE := by
  change enc (toE o) = _
  rw [h, selectSum_getD hn]
  by_cases hi : i.index.val < n
  · simp [Array.getD, List.getD_eq_getElem?_getD, hi, element, enc]
  · simp [Array.getD, List.getD_eq_getElem?_getD, hi, element, enc, toE]
    rfl

def flagsMain (n : Nat) (index : Expression (F P)) :
    Circuit (F P) (Vector (Expression (F P)) n) :=
  Circuit.map (selectKeys n index) Gadgets.IsZeroField.circuit

instance flagsElaborated (n : Nat) :
    ElaboratedCircuit (F P) field (fields n) (flagsMain n) := by
  elaborate_circuit

def flagsSpec {n : Nat} (index : F P) (flags : Vector (F P) n) : Prop :=
  ∀ k : Fin n, flags[k] = if index = (k.val : F P) then 1 else 0

theorem flags_soundness (n : Nat) :
    Soundness (Input := field) (Output := fields n) (F P)
      (flagsMain n) (fun _ => True) flagsSpec := by
  circuit_proof_start [flagsMain, Gadgets.IsZeroField.circuit]
  intro k
  simpa only [selectKeys, Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm,
    sub_eq_zero, h_input, eval_vector, Vector.getElem_map, Vector.getElem_mapIdx] using h_holds k

theorem flags_completeness (n : Nat) :
    Completeness (Input := field) (Output := fields n) (F P)
      (flagsMain n) (fun _ => True) := by
  circuit_proof_start [flagsMain, Gadgets.IsZeroField.circuit]

def flags (n : Nat) : FormalCircuit (F P) field (fields n) where
  main := flagsMain n
  Spec := flagsSpec
  soundness := flags_soundness n
  completeness := flags_completeness n

theorem field_sum_indicator (keys : List Nat) (hkeys : keys.Nodup)
    (index : Nat) :
    (keys.map (fun k => if index = k then (1 : F P) else 0)).sum =
      if index ∈ keys then 1 else 0 := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    have hn := List.nodup_cons.mp hkeys
    rw [List.map_cons, List.sum_cons, ih hn.2]
    by_cases he : index = k
    · subst index
      simp [hn.1]
    · simp [he]

/-- A cell count is allowed to exceed capacity, exactly as List.take permits.
The computed mask is zero at and after the count, one before it. -/
def prefixMask {n : Nat} (fs : Vector (Expression (F P)) n) :
    Vector (Expression (F P)) n :=
  Vector.ofFn fun k => 1 - cellSum
    ((List.range (k.val + 1)).map fun t => fs.toList.getD t 0)

def prefixMain (n : Nat) (count : Expression (F P)) :
    Circuit (F P) (Vector (Expression (F P)) n) := do
  let fs ← flags n count
  return prefixMask fs

instance prefixElaborated (n : Nat) :
    ElaboratedCircuit (F P) field (fields n) (prefixMain n) := by
  elaborate_circuit

def prefixSpec {n : Nat} (count : F P) (mask : Vector (F P) n) : Prop :=
  ∀ k : Fin n, mask[k] = if k.val < count.val then 1 else 0

theorem prefixMask_eval {n : Nat} (hn : n ≤ P) (env : Environment (F P))
    (fs : Vector (Expression (F P)) n) (count : F P)
    (hfs : flagsSpec count (fs.map (Expression.eval env))) :
    prefixSpec count ((prefixMask fs).map (Expression.eval env)) := by
  intro k
  have heq : ∀ t ∈ List.range (k.val + 1),
      env (fs.toList.getD t 0) = if count.val = t then 1 else 0 := by
    intro t ht
    have ht' : t < n := by have := List.mem_range.mp ht; omega
    have h := hfs ⟨t, ht'⟩
    have hi : count = (t : F P) ↔ count.val = t := by
      rw [← val_eq_iff, ZMod.val_natCast_of_lt (by omega)]
    simpa [Vector.getElem_map, List.getD_eq_getElem?_getD, ht', hi] using h
  simp only [prefixMask, eval_vector, Vector.getElem_map, Vector.getElem_ofFn,
    circuit_norm, cellSum_eval, List.map_map, Function.comp_def]
  have hs : ((List.range (k.val + 1)).map
      (fun t => env (fs.toList.getD t 0))).sum =
      if count.val < k.val + 1 then (1 : F P) else 0 := by
    have he : ((List.range (k.val + 1)).map (fun t => env (fs.toList.getD t 0))) =
        (List.range (k.val + 1)).map (fun t => if count.val = t then (1 : F P) else 0) :=
      List.map_congr_left heq
    rw [he, field_sum_indicator _ List.nodup_range]
    simp only [List.mem_range]
  rw [hs]
  by_cases hc : k.val < count.val
  · simp [hc, show ¬count.val < k.val + 1 by omega]
  · simp [hc, show count.val < k.val + 1 by omega]

theorem prefix_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := field) (Output := fields n) (F P)
      (prefixMain n) (fun _ => True) prefixSpec := by
  circuit_proof_start [prefixMain, flags]
  exact prefixMask_eval hn env _ input h_holds

theorem prefix_completeness (n : Nat) :
    Completeness (Input := field) (Output := fields n) (F P)
      (prefixMain n) (fun _ => True) := by
  circuit_proof_start [prefixMain, flags]

def prefixCircuit (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) field (fields n) where
  main := prefixMain n
  Spec := prefixSpec
  soundness := prefix_soundness n hn
  completeness := prefix_completeness n

structure ClipInput (n : Nat) (F : Type) where
  count : F
  data : Vector (Ext F) n
deriving ProvableStruct

def scaleExpr (a : Expression (F P)) (x : Ext (Expression (F P))) :
    Ext (Expression (F P)) := ⟨a * x.c0, a * x.c1, a * x.c2⟩

def clipMain (n : Nat) (hn : n ≤ P) (i : Var (ClipInput n) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  let mask ← prefixCircuit n hn i.count
  Circuit.map (mask.zip i.data) fun x => witnessEq (scaleExpr x.1 x.2)

instance clipElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ClipInput n) (ProvableVector Ext n) (clipMain n hn) := by
  elaborate_circuit

def clipSpec {n : Nat} (i : ClipInput n (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ k : Fin n, toE o[k] = if k.val < i.count.val then toE i.data[k] else 0

theorem clip_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (F P) (clipMain n hn) (fun _ => True) clipSpec := by
  circuit_proof_start [clipMain, prefixCircuit, witnessEq]
  obtain ⟨hc, hd⟩ := h_input
  obtain ⟨hm, ho⟩ := h_holds
  intro k
  have hm' := hm k
  have hr : ProvableStruct.eval env input_var_data[k] = input_data[k] := by
    have he := getElem_eval_vector env input_var_data k.val k.isLt
    rw [hd] at he
    simpa only [Fin.getElem_fin] using
      (ProvableStruct.eval_eq_eval env input_var_data[k.val]).symm.trans he
  have hc0 := congrArg (fun x : Ext (F P) => x.c0) hr
  have hc1 := congrArg (fun x : Ext (F P) => x.c1) hr
  have hc2 := congrArg (fun x : Ext (F P) => x.c2) hr
  simp only [circuit_norm, explicit_provable_type] at hc0 hc1 hc2
  have hs := ho k
  by_cases hk : k.val < input_count.val <;> apply Code.Cubic.ext <;>
    simp_all [scaleExpr, toE, circuit_norm, explicit_provable_type, eval_vector]
  all_goals split_ifs <;> first | omega | rfl

theorem clip_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (F P) (clipMain n hn) (fun _ => True) := by
  circuit_proof_start [clipMain, prefixCircuit, witnessEq]
  simp_all

def clip (n : Nat) (hn : n ≤ P) :
    FormalCircuit (F P) (ClipInput n) (ProvableVector Ext n) where
  main := clipMain n hn
  Spec := clipSpec
  soundness := clip_soundness n hn
  completeness := clip_completeness n hn

theorem clip_element {n : Nat} (i : ClipInput n (F P)) (o : Vector (Ext (F P)) n)
    (h : clipSpec i o) (k : Fin n) :
    element o[k] = if k.val < i.count.val then element i.data[k] else OnBytes.zeroE := by
  change enc (toE o[k]) = _
  rw [h k]
  split <;> rfl

theorem clip_getD {n : Nat} (i : ClipInput n (F P)) (o : Vector (Ext (F P)) n)
    (h : clipSpec i o) (j : Nat) :
    (o.toArray.map element).getD j OnBytes.zeroE =
      ((i.data.toList.take i.count.val).toArray.map element).getD j OnBytes.zeroE := by
  by_cases hj : j < n
  · have he := clip_element i o h ⟨j, hj⟩
    by_cases hc : j < i.count.val
    · simpa [Array.getD, List.getElem?_take, hj, hc] using he
    · simpa [Array.getD, List.getElem?_take, hj, hc] using he
  · simp [Array.getD, List.getElem?_take, hj]

structure PrefixReadInput (n : Nat) (F : Type) where
  count : F
  index : F
  data : Vector (Ext F) n
deriving ProvableStruct

def prefixReadMain (n : Nat) (hn : n ≤ P) (i : Var (PrefixReadInput n) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let data ← clip n hn ⟨i.count, i.data⟩
  select n ⟨i.index, data⟩

instance prefixReadElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (PrefixReadInput n) Ext (prefixReadMain n hn) := by
  elaborate_circuit

def prefixReadSpec {n : Nat} (i : PrefixReadInput n (F P)) (o : Ext (F P)) : Prop :=
  element o = ((i.data.toList.take i.count.val).toArray.map element).getD
    i.index.val OnBytes.zeroE

theorem prefixRead_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (F P) (prefixReadMain n hn) (fun _ => True) prefixReadSpec := by
  circuit_proof_start [prefixReadMain, clip, select]
  obtain ⟨hc, hi, hd⟩ := h_input
  obtain ⟨hclip, hread⟩ := h_holds
  have hr := select_value hn _ _ hread
  rw [clip_getD _ _ hclip] at hr
  simpa only [prefixReadSpec, hc, hi, hd] using hr

theorem prefixRead_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (F P) (prefixReadMain n hn) (fun _ => True) := by
  circuit_proof_start [prefixReadMain, clip, select]

/-- Exact getD after the decoded variable-length take, including an oversized
count, empty capacity, and an out-of-range index. -/
def prefixRead (n : Nat) (hn : n ≤ P) :
    FormalCircuit (F P) (PrefixReadInput n) Ext where
  main := prefixReadMain n hn
  Spec := prefixReadSpec
  soundness := prefixRead_soundness n hn
  completeness := prefixRead_completeness n hn

end FlashVerify.Lane.Prox.Record
