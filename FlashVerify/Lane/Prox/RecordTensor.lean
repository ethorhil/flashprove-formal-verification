import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat

/-!
# Variable-prefix tensor products

The pair count is a cell. Every selected pair is multiplied, and every pair
past the decoded prefix contributes one. This module is the product portion
of variable-geometry evaluation; the dense slice is assembled separately.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure TensorProductInput (n : Nat) (F : Type) where
  scalar : Ext F
  count : F
  factors : Vector (Pair F) n
deriving ProvableStruct

def tensorProductFactors {n : Nat} {F : Type} [Zero F] [One F]
    [Add F] [Sub F] [Mul F] (j : Nat) (mask : Vector F n)
    (ps : Vector (Pair F) n) : Vector (Ext F) n :=
  Vector.ofFn fun k =>
    let p := if j / 2 ^ k.val % 2 == 1 then ps[k].b else ps[k].a
    ⟨1 + mask[k] * (p.c0 - 1), mask[k] * p.c1, mask[k] * p.c2⟩

def tensorProductMain (n : Nat) (hn : n ≤ P) (j : Nat)
    (i : Var (TensorProductInput n) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let mask ← prefixCircuit n hn i.count
  let fs ← Circuit.map (tensorProductFactors j mask i.factors) witnessEq
  product (n + 1) ⟨i.scalar, fs.push ⟨1, 0, 0⟩⟩

instance tensorProductElaborated (n : Nat) (hn : n ≤ P) (j : Nat) :
    ElaboratedCircuit (F P) (TensorProductInput n) Ext (tensorProductMain n hn j) := by
  elaborate_circuit

def tensorProductSpec {n : Nat} (j : Nat) (i : TensorProductInput n (F P))
    (o : Ext (F P)) : Prop :=
  element o = OnBytes.pairsAt
    ((i.factors.toList.take i.count.val).map fun p => (element p.a, element p.b))
    j (element i.scalar)

theorem tensorProductFactors_value {n : Nat} (j : Nat)
    (ps : Vector (Pair (F P)) n) (count : F P) (mask : Vector (F P) n)
    (hm : prefixSpec count mask) (k : Fin n) :
    toE (tensorProductFactors j mask ps)[k] =
      if k.val < count.val then
        (if j / 2 ^ k.val % 2 == 1 then toE ps[k].b else toE ps[k].a)
      else 1 := by
  have hk := hm k
  simp only [Fin.getElem_fin] at hk
  simp only [tensorProductFactors, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [hk]
  by_cases hc : k.val < count.val <;>
    by_cases hb : j / 2 ^ k.val % 2 == 1 <;>
    simp only [hc, hb, if_true, if_false] <;>
    apply Code.Cubic.ext <;> simp [toE]

theorem prefix_product (xs : List Cb.Gl.E) (count : Nat) (s : Cb.Gl.E) :
    ((xs.zipIdx.map fun p => if p.2 < count then p.1 else 1).foldl (· * ·) s) =
      (xs.take count).foldl (· * ·) s := by
  induction xs generalizing count s with
  | nil => simp
  | cons x xs ih =>
    cases count with
    | zero =>
      simp only [List.take_zero, List.foldl_nil]
      have hone : ∀ (α : Type) (ys : List α) (a : Cb.Gl.E),
          (ys.map fun _ => (1 : Cb.Gl.E)).foldl (· * ·) a = a := by
        intro α ys a
        induction ys generalizing a with
        | nil => rfl
        | cons y ys ih => simpa using ih a
      simpa using hone (Cb.Gl.E × Nat) ((x :: xs).zipIdx) s
    | succ count =>
      simpa only [List.zipIdx_cons', List.map_cons, List.map_map,
        Function.comp_def, Prod.map, id_eq, Nat.zero_lt_succ, if_true, Nat.add_lt_add_iff_right,
        List.foldl_cons, List.take_succ_cons] using ih count (s * x)

theorem tensorProduct_value {n : Nat} (j : Nat)
    (i : TensorProductInput n (F P)) (fs : Vector (Ext (F P)) n)
    (hf : ∀ k : Fin n, toE fs[k] =
      if k.val < i.count.val then
        (if j / 2 ^ k.val % 2 == 1 then toE i.factors[k].b else toE i.factors[k].a)
      else 1)
    (o : Ext (F P)) (ho : productSpec ⟨i.scalar, fs⟩ o) :
    tensorProductSpec j i o := by
  let raw := (List.finRange n).map fun k =>
    if j / 2 ^ k.val % 2 == 1 then toE i.factors[k].b else toE i.factors[k].a
  have hfs : fs.toList.map toE =
      raw.zipIdx.map (fun p => if p.2 < i.count.val then p.1 else 1) := by
    apply List.ext_getElem
    · simp [raw]
    · intro k hk hk'
      simpa [raw] using hf ⟨k, by simpa using hk⟩
  change enc (toE o) = _
  rw [ho, hfs, prefix_product, enc_fold_mul, pairsAt_eq_fold]
  congr 1
  apply List.ext_getElem
  · simp [raw]
  · intro k hk hk'
    simp [raw, List.getElem_take, element, enc]
    split_ifs <;> rfl

set_option maxHeartbeats 500000 in
theorem tensorProduct_soundness (n : Nat) (hn : n ≤ P) (j : Nat) :
    Soundness (F P) (tensorProductMain n hn j) (fun _ => True)
      (tensorProductSpec j) := by
  circuit_proof_start [tensorProductMain, prefixCircuit, witnessEq, product]
  obtain ⟨hs, hc, hp⟩ := h_input
  obtain ⟨hm, hfs, hout⟩ := h_holds
  have hout' : productSpec _ _ := hout
  have heone : eval env (⟨1, 0, 0⟩ : Ext (Expression (F P))) =
      (⟨1, 0, 0⟩ : Ext (F P)) := by
    rw [ProvableStruct.eval_eq_eval, ext_eval]
    rfl
  simp only [productSpec, eval_vector, Vector.map_push, heone, Vector.toList_push, List.map_append, List.map_cons,
    List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
    show toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 from rfl, mul_one] at hout'
  apply tensorProduct_value j _ _ _ _ hout'
  intro k
  have hh := hfs k
  have hmask := hm k
  have he : ProvableStruct.eval env input_var_factors[k] = input_factors[k] := by
    have he := getElem_eval_vector env input_var_factors k.val k.isLt
    rw [hp] at he
    simpa only [Fin.getElem_fin] using
      (ProvableStruct.eval_eq_eval env input_var_factors[k.val]).symm.trans he
  have hea := congrArg (fun p : Pair (F P) => p.a) he
  have heb := congrArg (fun p : Pair (F P) => p.b) he
  dsimp only at hea heb
  rw [pair_eval_a] at hea
  rw [pair_eval_b] at heb
  simp only [ext_eval] at hea heb
  simp only [tensorProductFactors, Vector.getElem_ofFn, Fin.getElem_fin] at hh
  simp only [ext_eval, eval_mul, eval_add, eval_sub, Expression.eval] at hh
  by_cases hcount : k.val < input_count.val <;>
    by_cases hbit : j / 2 ^ k.val % 2 == 1 <;>
    apply Code.Cubic.ext <;>
    simp_all [hcount, hbit, tensorProductFactors, toE, circuit_norm, explicit_provable_type,
      Fin.getElem_fin]
  all_goals split_ifs <;> first | omega | rfl

theorem tensorProduct_completeness (n : Nat) (hn : n ≤ P) (j : Nat) :
    Completeness (F P) (tensorProductMain n hn j) (fun _ => True) := by
  circuit_proof_start [tensorProductMain, prefixCircuit, witnessEq, product]
  simp_all

def tensorProduct (n : Nat) (hn : n ≤ P) (j : Nat) :
    FormalCircuit (F P) (TensorProductInput n) Ext where
  main := tensorProductMain n hn j
  Spec := tensorProductSpec j
  soundness := tensorProduct_soundness n hn j
  completeness := tensorProduct_completeness n hn j

end FlashVerify.Lane.Prox.Record
