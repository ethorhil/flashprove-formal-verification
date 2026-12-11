import FlashVerify.Lane.Prox.RecordTensorEval
import FlashVerify.Lane.Prox.RecordSum

/-! # Computing form entries from their cell prefixes -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def entryMain (j : Nat) (i : Var EntryCells (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let selected ← Gadgets.IsZeroField.circuit (i.index - Expression.const (j : F P))
  witnessEq (scaleExpr selected i.coeff)

instance entryElaborated (j : Nat) :
    ElaboratedCircuit (F P) EntryCells Ext (entryMain j) := by
  elaborate_circuit

def entrySpec (j : Nat) (i : EntryCells (F P)) (o : Ext (F P)) : Prop :=
  toE o = if i.index.val = j then toE i.coeff else 0

theorem entry_soundness (j : Nat) (hj : j < P) :
    Soundness (F P) (entryMain j) (fun _ => True) (entrySpec j) := by
  circuit_proof_start [entryMain, Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hz, h0, h1, h2⟩ := h_holds
  have hj' : input_index = (j : F P) ↔ input_index.val = j := by
    rw [← val_eq_iff, ZMod.val_natCast_of_lt hj]
  simp only [sub_eq_zero, hj'] at hz
  simp only [scaleExpr, ext_eval] at h0 h1 h2
  simp only [circuit_norm] at h0 h1 h2
  rw [hz] at h0 h1 h2
  by_cases he : input_index.val = j <;>
    apply Code.Cubic.ext <;>
    simp_all [entrySpec, scaleExpr, toE, circuit_norm, explicit_provable_type]

theorem entry_completeness (j : Nat) : Completeness (F P) (entryMain j) (fun _ => True) := by
  circuit_proof_start [entryMain, Gadgets.IsZeroField.circuit, witnessEq]
  simp_all

def entryCircuit (j : Nat) (hj : j < P) : FormalCircuit (F P) EntryCells Ext where
  main := entryMain j
  Spec := entrySpec j
  soundness := entry_soundness j hj
  completeness := entry_completeness j

theorem fold_add_values {α : Type} (xs : List α) (enabled : α → Bool)
    (value : α → Cb.Gl.E) (s : Cb.Gl.E) :
    xs.foldl (fun a x => if enabled x then a + value x else a) s =
      s + (xs.map fun x => if enabled x then value x else 0).sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split <;> simp_all [ih, add_assoc]

theorem prefix_sum_values (xs : List Cb.Gl.E) (count : Nat) :
    (xs.zipIdx.map (fun p => if p.2 < count then p.1 else 0)).sum =
      (xs.take count).sum := by
  induction xs generalizing count with
  | nil => simp
  | cons x xs ih =>
    cases count with
    | zero => simp
    | succ count =>
      simpa only [List.zipIdx_cons', List.map_cons, List.map_map, Function.comp_def,
        Prod.map, id_eq, Nat.zero_lt_succ, if_true, Nat.add_lt_add_iff_right,
        List.sum_cons, List.take_succ_cons] using congrArg (x + ·) (ih count)

def formFieldValue {tensors entries pairs dense values : Nat} (j : Nat)
    (i : FormCells tensors entries pairs dense values (F P)) : Cb.Gl.E :=
  ((i.terms.toList.take i.tensorCount.val).map fun t => decode ((tensorAbs t).entry j)).sum +
    ((i.singles.toList.take i.entryCount.val).map fun u =>
      if u.index.val = j then toE u.coeff else 0).sum

theorem formFieldValue_entry {tensors entries pairs dense values : Nat} (j : Nat)
    (i : FormCells tensors entries pairs dense values (F P)) :
    enc (formFieldValue j i) = (formAbs i).entry j := by
  rw [← form_entry_value]
  congr 1
  unfold formValue formAbs formFieldValue
  rw [List.foldl_map, List.foldl_map]
  have ht := fold_add_values (i.terms.toList.take i.tensorCount.val)
    (fun _ => true) (fun t => decode ((tensorAbs t).entry j)) 0
  simp only [if_true, zero_add] at ht
  rw [ht, fold_add_values]
  simp only [beq_iff_eq, decode, element_read]

def formSmall {tensors entries pairs dense values : Nat}
    (i : FormCells tensors entries pairs dense values (F P)) : Prop :=
  ∀ k : Fin tensors, tensorCellsSmall i.terms[k]

def formMain (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64)
    (i : Var (FormCells tensors entries pairs dense values) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let ts ← Circuit.map i.terms (tensorCells pairs dense values hp hd hv hc j hj64)
  let es ← Circuit.map i.singles (entryCircuit j hj)
  let tx ← clip tensors ht ⟨i.tensorCount, ts⟩
  let ex ← clip entries he ⟨i.entryCount, es⟩
  sum (tensors + entries) (Vector.append tx ex)

instance formElaborated (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (FormCells tensors entries pairs dense values) Ext
      (formMain tensors entries pairs dense values ht he hp hd hv hc j hj hj64) := by
  elaborate_circuit

def formSpec {tensors entries pairs dense values : Nat} (j : Nat)
    (i : FormCells tensors entries pairs dense values (F P)) (o : Ext (F P)) : Prop :=
  element o = (formAbs i).entry j

theorem prefix_vector_sum {n : Nat} (count : Nat) (values : Vector Cb.Gl.E n) :
    ((List.finRange n).map fun k => if k.val < count then values[k] else 0).sum =
      (values.toList.take count).sum := by
  rw [← prefix_sum_values]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp

theorem form_value {tensors entries pairs dense values : Nat} (j : Nat)
    (i : FormCells tensors entries pairs dense values (F P))
    (ts tx : Vector (Ext (F P)) tensors) (es ex : Vector (Ext (F P)) entries)
    (ht : ∀ k : Fin tensors, tensorCellsSpec j i.terms[k] ts[k])
    (he : ∀ k : Fin entries, entrySpec j i.singles[k] es[k])
    (hx : clipSpec ⟨i.tensorCount, ts⟩ tx) (hy : clipSpec ⟨i.entryCount, es⟩ ex)
    (o : Ext (F P)) (ho : sumSpec (tx ++ ex) o) : formSpec j i o := by
  have ht' (k : Fin tensors) : toE ts[k] = decode ((tensorAbs i.terms[k]).entry j) := by
    have h := congrArg decode (ht k)
    simpa only [decode, element_read] using h
  have htx : tx.toList.map toE = (List.finRange tensors).map fun k =>
      if k.val < i.tensorCount.val then decode ((tensorAbs i.terms[k]).entry j) else 0 := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      have hkn : k < tensors := by simpa using hk
      have hh := hx ⟨k, hkn⟩
      rw [ht' ⟨k, hkn⟩] at hh
      simpa using hh
  have hex : ex.toList.map toE = (List.finRange entries).map fun k =>
      if k.val < i.entryCount.val then
        (if i.singles[k].index.val = j then toE i.singles[k].coeff else 0) else 0 := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      have hkn : k < entries := by simpa using hk
      have hh := hy ⟨k, hkn⟩
      rw [he ⟨k, hkn⟩] at hh
      simpa using hh
  unfold formSpec
  change enc (toE o) = _
  rw [ho, Vector.toList_append, List.map_append, List.sum_append, htx, hex]
  have htSum := prefix_vector_sum i.tensorCount.val
    (i.terms.map fun t => decode ((tensorAbs t).entry j))
  have heSum := prefix_vector_sum i.entryCount.val
    (i.singles.map fun u => if u.index.val = j then toE u.coeff else 0)
  simp only [Fin.getElem_fin, Vector.getElem_map] at htSum heSum
  simp only [Fin.getElem_fin]
  rw [htSum, heSum]
  simpa only [Vector.toList_map, List.map_take, formFieldValue] using formFieldValue_entry j i

theorem form_soundness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P)
      (formMain tensors entries pairs dense values ht he hp hd hv hc j hj hj64)
      (fun _ _ => True) (fun i o _ => formSpec j i o) := by
  circuit_proof_start [formMain, tensorCells, entryCircuit, clip, sum]
  obtain ⟨htc, hec, htt, hes⟩ := h_input
  obtain ⟨hts, hentries, htx, hex, hsum⟩ := h_holds
  simp only [eval_vector] at htx hex hsum
  have hevalAppend {a b : Nat} (xs : Vector (Ext (Expression (F P))) a)
      (ys : Vector (Ext (Expression (F P))) b) :
      Vector.map (eval env) (Vector.append xs ys) =
        Vector.append (Vector.map (eval env) xs) (Vector.map (eval env) ys) :=
    Vector.map_append
  rw [hevalAppend] at hsum
  refine form_value j _ _ _ _ _ ?_ ?_ htx hex _ hsum
  · intro k
    have hread := getElem_eval_vector env input_var_terms k.val k.isLt
    rw [htt] at hread
    simpa only [Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval] using hts k
  · intro k
    have hread := getElem_eval_vector env input_var_singles k.val k.isLt
    rw [hes] at hread
    simpa only [Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval] using hentries k

theorem form_completeness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P)
      (formMain tensors entries pairs dense values ht he hp hd hv hc j hj hj64)
      (fun i _ _ => formSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [formMain, tensorCells, entryCircuit, clip, sum]
  obtain ⟨htc, hec, htt, hes⟩ := h_input
  intro k
  have hread := getElem_eval_vector env input_var_terms k.val k.isLt
  rw [htt] at hread
  simpa only [formSmall, Fin.getElem_fin, ← hread, ProvableStruct.eval_eq_eval]
    using h_assumptions k

def formCircuit (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit (F P) (FormCells tensors entries pairs dense values) Ext where
  main := formMain tensors entries pairs dense values ht he hp hd hv hc j hj hj64
  Assumptions _ _ := True
  Spec i o _ := formSpec j i o
  ProverAssumptions i _ _ := formSmall i
  soundness := form_soundness tensors entries pairs dense values ht he hp hd hv hc j hj hj64
  completeness := form_completeness tensors entries pairs dense values ht he hp hd hv hc j hj hj64

end FlashVerify.Lane.Prox.Record
