import FlashVerify.Lane.Prox.PartStateFront
import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Lane.Prox.RecordRun
import Johnson.Desc.K12.JoinGuarded

/-!
Data-level front gadgets. No input is a frontL, rowL or pubOk verdict.
The public plan and codes are fixed circuit parameters. Counts and tags come
from the front state. This module is assembled incrementally; its header
assertion does not yet claim the other eighteen frontL clauses.
-/

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def bit (b : Bool) : F P := if b then 1 else 0

theorem bit_eq_one (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

theorem cast_eq_iff (a : F P) (n : Nat) (hn : n < P) :
    a = (n : F P) ↔ a.val = n := by
  rw [← val_eq_iff, ZMod.val_natCast_of_lt hn]

structure ScalarReadInput (n : Nat) (F : Type) where
  count : F
  index : F
  data : Vector F n
deriving ProvableStruct

def scalarReadMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let o ← prefixRead n hn ⟨i.count, i.index, i.data.map baseExt⟩
  return o.c0

instance scalarReadElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) field (scalarReadMain n hn) := by
  elaborate_circuit

def scalarReadSpec {n : Nat} (i : ScalarReadInput n (F P)) (o : F P) : Prop :=
  o = (i.data.toList.take i.count.val).getD i.index.val 0

theorem baseExt_prefix_c0 {n : Nat} (data : Vector (F P) n) (count index : Nat) :
    OnBytes.Slice.toF
      ((((data.map baseExt).toList.take count).toArray.map element).getD
        index OnBytes.zeroE).c0 = (data.toList.take count).getD index 0 := by
  by_cases hi : index < n
  · by_cases hc : index < count
    · simp [Array.getD, List.getD_eq_getElem?_getD, List.getElem?_take, hi, hc,
        baseExt_element, OnBytes.ofF, OnBytes.E.mk3, OnBytes.Slice.toF_ofF]
    · simp [Array.getD, List.getD_eq_getElem?_getD, List.getElem?_take, hi, hc]
      rfl
  · simp [Array.getD, List.getD_eq_getElem?_getD, List.getElem?_take, hi]
    rfl

theorem scalarRead_value {n : Nat} (i : ScalarReadInput n (F P)) (o : Ext (F P))
    (h : prefixReadSpec ⟨i.count, i.index, i.data.map baseExt⟩ o) :
    scalarReadSpec i o.c0 := by
  have hv := congrArg (fun e : OnBytes.E => OnBytes.Slice.toF e.c0) h
  dsimp only at hv
  rw [baseExt_prefix_c0] at hv
  simpa only [scalarReadSpec, element, OnBytes.E.c0, OnBytes.E.ofTriple,
    OnBytes.E.mk3, OnBytes.Slice.ofE, OnBytes.Slice.toF_ofF, toE] using hv

theorem scalarRead_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := ScalarReadInput n) (Output := field) (F P)
      (scalarReadMain n hn) (fun _ => True) scalarReadSpec := by
  circuit_proof_start [scalarReadMain, prefixRead]
  obtain ⟨hc, hi, hd⟩ := h_input
  have h := scalarRead_value
    (⟨input_count, input_index, input_data⟩ : ScalarReadInput n (F P)) _
    (by simpa only [baseExt_eval, hd] using h_holds)
  exact h

theorem scalarRead_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := ScalarReadInput n) (Output := field) (F P)
      (scalarReadMain n hn) (fun _ => True) := by
  circuit_proof_start [scalarReadMain, prefixRead]

def scalarRead (n : Nat) (hn : n ≤ P) :
    FormalCircuit (F P) (ScalarReadInput n) field where
  main := scalarReadMain n hn
  Spec := scalarReadSpec
  soundness := scalarRead_soundness n hn
  completeness := scalarRead_completeness n hn

structure IndexInput (F : Type) where
  count : F
  index : F
deriving ProvableStruct

/-- Existence is computed from the same count/index as the data read, without
assuming index bounds or a successful lookup. -/
def presentMain (n : Nat) (hn : n ≤ P) (i : Var IndexInput (F P)) :
    Circuit (F P) (Expression (F P)) :=
  scalarRead n hn ⟨i.count, i.index, Vector.replicate n 1⟩

instance presentElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) IndexInput field (presentMain n hn) := by
  elaborate_circuit

def presentSpec (n : Nat) (i : IndexInput (F P)) (o : F P) : Prop :=
  o = if i.index.val < min i.count.val n then 1 else 0

theorem present_value (n : Nat) (i : IndexInput (F P)) (o : F P)
    (h : scalarReadSpec ⟨i.count, i.index, Vector.replicate n 1⟩ o) :
    presentSpec n i o := by
  simp only [scalarReadSpec, Vector.toList_replicate, List.take_replicate,
    List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
  by_cases hi : i.index.val < min n i.count.val
  · simpa only [if_pos hi, Option.getD_some, presentSpec, Nat.min_comm,
      if_pos hi] using h
  · simpa only [if_neg hi, Option.getD_none, presentSpec, Nat.min_comm,
      if_neg hi] using h

theorem present_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := IndexInput) (Output := field) (F P)
      (presentMain n hn) (fun _ => True) (presentSpec n) := by
  circuit_proof_start [presentMain, scalarRead]
  obtain ⟨hc, hi⟩ := h_input
  apply present_value n
  simpa [scalarReadSpec, circuit_norm, explicit_provable_type] using h_holds

theorem present_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := IndexInput) (Output := field) (F P)
      (presentMain n hn) (fun _ => True) := by
  circuit_proof_start [presentMain, scalarRead]

def present (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) IndexInput field where
  main := presentMain n hn
  Spec := presentSpec n
  soundness := present_soundness n hn
  completeness := present_completeness n hn

structure StructReadInput (M : TypeMap) (n : Nat) (F : Type) where
  count : F
  index : F
  data : Vector (M F) n

instance (M : TypeMap) [ProvableType M] (n : Nat) :
    ProvableStruct (StructReadInput M n) where
  components := [field, field, ProvableVector M n]
  toComponents x := .cons x.count (.cons x.index (.cons x.data .nil))
  fromComponents
    | .cons count (.cons index (.cons data .nil)) => ⟨count, index, data⟩

def zeroValue (M : TypeMap) [ProvableType M] : M (F P) :=
  fromElements (Vector.replicate (size M) 0)

def structReadMain (M : TypeMap) [ProvableType M] (n : Nat) (hn : n ≤ P)
    (i : Var (StructReadInput M n) (F P)) : Circuit (F P) (Var M (F P)) := do
  let components ← Circuit.map (Vector.range (size M)) fun k =>
    scalarRead n hn ⟨i.count, i.index,
      i.data.map fun x => (toElements x).toList.getD k 0⟩
  return fromElements (M := M) components

instance structReadElaborated (M : TypeMap) [ProvableType M] (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (StructReadInput M n) M (structReadMain M n hn) := by
  elaborate_circuit

def structReadSpec {M : TypeMap} [ProvableType M] {n : Nat}
    (i : StructReadInput M n (F P)) (o : M (F P)) : Prop :=
  o = (i.data.toList.take i.count.val).getD i.index.val (zeroValue M)

theorem structRead_coordinate {M : TypeMap} [ProvableType M] {n : Nat}
    (i : StructReadInput M n (F P)) (k : Nat) (hk : k < size M) :
    (toElements ((i.data.toList.take i.count.val).getD i.index.val (zeroValue M)))[k] =
      ((i.data.map fun x => (toElements x).toList.getD k 0).toList.take
        i.count.val).getD i.index.val 0 := by
  simp only [Vector.toList_map, ← List.map_take, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  have hopt (u : Option (M (F P))) :
      (toElements (M := M) (u.getD (zeroValue M)))[k] =
        (u.map fun x => (toElements (M := M) x).toList[k]?.getD 0).getD 0 := by
    cases u with
    | none => simp [zeroValue, ProvableType.toElements_fromElements]
    | some x => simp [hk]
  exact hopt _

theorem structRead_value {M : TypeMap} [ProvableType M] {n : Nat}
    (i : StructReadInput M n (F P)) (o : M (F P))
    (h : ∀ k (hk : k < size M),
      scalarReadSpec ⟨i.count, i.index,
        i.data.map fun x => (toElements x).toList.getD k 0⟩ (toElements o)[k]) :
    structReadSpec i o := by
  rw [structReadSpec, ProvableType.ext_iff]
  intro k hk
  rw [structRead_coordinate i k hk]
  exact h k hk

theorem structRead_soundness (M : TypeMap) [ProvableType M] (n : Nat) (hn : n ≤ P) :
    Soundness (Input := StructReadInput M n) (Output := M) (F P)
      (structReadMain M n hn) (fun _ => True) structReadSpec := by
  circuit_proof_start [structReadMain, scalarRead]
  obtain ⟨hc, hi, hd⟩ := h_input
  apply structRead_value
  intro k hk
  have h := h_holds ⟨k, hk⟩
  have hdata :
      (input_var_data.map fun x => (toElements x).toList.getD k 0).map (Expression.eval env) =
        input_data.map fun x => (toElements x).toList.getD k 0 := by
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_map]
    have he := getElem_eval_vector env input_var_data j hj
    rw [hd] at he
    have hv := (ProvableType.getElem_eval_toElements
      (env := env) input_var_data[j] k hk).trans
        (congrArg (fun y : M (F P) => (toElements y)[k]) he)
    have ha : (toElements input_var_data[j]).toList.getD k 0 =
        (toElements input_var_data[j])[k] := by simp [List.getD_eq_getElem?_getD, hk]
    have hb : (toElements input_data[j]).toList.getD k 0 =
        (toElements input_data[j])[k] := by simp [List.getD_eq_getElem?_getD, hk]
    rw [ha, hb]
    exact hv
  simpa only [Vector.getElem_range, Fin.getElem_fin, hdata,
    ProvableType.eval_fromElements, ProvableType.toElements_fromElements,
    eval_vector, Vector.getElem_map, Vector.getElem_mapIdx] using h

theorem structRead_completeness (M : TypeMap) [ProvableType M] (n : Nat) (hn : n ≤ P) :
    Completeness (Input := StructReadInput M n) (Output := M) (F P)
      (structReadMain M n hn) (fun _ => True) := by
  circuit_proof_start [structReadMain, scalarRead]

def structRead (M : TypeMap) [ProvableType M] (n : Nat) (hn : n ≤ P) :
    FormalCircuit (F P) (StructReadInput M n) M where
  main := structReadMain M n hn
  Spec := structReadSpec
  soundness := structRead_soundness M n hn
  completeness := structRead_completeness M n hn

structure TreeInput (nPlaces nTrees : Nat) (F : Type) where
  oracle : F
  placeCount : F
  treeCount : F
  places : Vector F nPlaces
  oneList : Vector F nTrees
  lists : Vector F nTrees
deriving ProvableStruct

structure TreeResult (F : Type) where
  present : F
  ready : F
deriving ProvableStruct

def treeIndex {places trees : Nat} (i : TreeInput places trees (F P)) : F P :=
  (i.places.toList.take i.placeCount.val).getD i.oracle.val 0

def treeOption {places trees : Nat} (i : TreeInput places trees (F P)) :
    Option (Bool × Nat) :=
  if i.oracle.val < min i.placeCount.val places ∧
      (treeIndex i).val < min i.treeCount.val trees then
    some (decide ((i.oneList.toList.take i.treeCount.val).getD (treeIndex i).val 0 = 1),
      ((i.lists.toList.take i.treeCount.val).getD (treeIndex i).val 0).val)
  else none

def treeSpec {places trees : Nat} (i : TreeInput places trees (F P))
    (o : TreeResult (F P)) : Prop :=
  o.present = bit (treeOption i).isSome ∧
    o.ready = bit (Ground.on (treeOption i) fun t => !t.1 || t.2 == 0)

def treeMain (places trees : Nat) (hp : places ≤ P) (ht : trees ≤ P)
    (i : Var (TreeInput places trees) (F P)) :
    Circuit (F P) (Var TreeResult (F P)) := do
  let pp ← present places hp ⟨i.placeCount, i.oracle⟩
  let ix ← scalarRead places hp ⟨i.placeCount, i.oracle, i.places⟩
  let tp ← present trees ht ⟨i.treeCount, ix⟩
  let ol ← scalarRead trees ht ⟨i.treeCount, ix, i.oneList⟩
  let ls ← scalarRead trees ht ⟨i.treeCount, ix, i.lists⟩
  let isOne ← Gadgets.IsZeroField.circuit (ol - 1)
  let isZero ← Gadgets.IsZeroField.circuit ls
  return ⟨pp * tp, 1 - pp * tp * isOne * (1 - isZero)⟩

instance treeElaborated (places trees : Nat) (hp : places ≤ P) (ht : trees ≤ P) :
    ElaboratedCircuit (F P) (TreeInput places trees) TreeResult
      (treeMain places trees hp ht) := by
  elaborate_circuit

theorem tree_value {places trees : Nat} (i : TreeInput places trees (F P))
    (pp ix tp ol ls isOne isZero : F P)
    (hpp : presentSpec places ⟨i.placeCount, i.oracle⟩ pp)
    (hix : scalarReadSpec ⟨i.placeCount, i.oracle, i.places⟩ ix)
    (htp : presentSpec trees ⟨i.treeCount, ix⟩ tp)
    (hol : scalarReadSpec ⟨i.treeCount, ix, i.oneList⟩ ol)
    (hls : scalarReadSpec ⟨i.treeCount, ix, i.lists⟩ ls)
    (hone : isOne = if ol = 1 then 1 else 0)
    (hzero : isZero = if ls = 0 then 1 else 0) :
    treeSpec i ⟨pp * tp, 1 - pp * tp * isOne * (1 - isZero)⟩ := by
  change ix = treeIndex i at hix
  subst ix
  simp only [presentSpec] at hpp htp
  simp only [scalarReadSpec] at hol hls
  rw [hpp, htp, hone, hzero, hol, hls]
  have hziff : ∀ x : F P, x.val = 0 ↔ x = 0 := fun x => by
    simpa using (val_eq_iff x 0)
  by_cases hp : i.oracle.val < min i.placeCount.val places
  · by_cases ht : (treeIndex i).val < min i.treeCount.val trees
    · have hb := And.intro hp ht
      simp only [hp, ht, if_true, one_mul, treeSpec, treeOption, if_pos hb,
        Option.isSome_some, Ground.on, Option.map_some, Option.getD_some]
      by_cases ho : (i.oneList.toList.take i.treeCount.val).getD (treeIndex i).val 0 = 1 <;>
        by_cases hz : (i.lists.toList.take i.treeCount.val).getD (treeIndex i).val 0 = 0 <;>
        simp only [List.getD_eq_getElem?_getD] at ho hz <;>
        simp [bit, ho, hz, hziff]
    · have hb : ¬(i.oracle.val < min i.placeCount.val places ∧
          (treeIndex i).val < min i.treeCount.val trees) := fun h => ht h.2
      simp only [hp, ht, if_true, if_false, mul_zero, zero_mul, sub_zero,
        treeSpec, treeOption, if_neg hb, Option.isSome_none, Ground.on,
        Option.map_none, Option.getD_none, bit, Bool.false_eq_true, Bool.true_eq,
        if_true, if_false, and_self, and_false, false_and]
  · have hb : ¬(i.oracle.val < min i.placeCount.val places ∧
        (treeIndex i).val < min i.treeCount.val trees) := fun h => hp h.1
    simp only [hp, if_false, zero_mul, sub_zero, treeSpec, treeOption, if_neg hb,
      Option.isSome_none, Ground.on, Option.map_none, Option.getD_none, bit,
      Bool.false_eq_true, Bool.true_eq, if_true, if_false, and_self, false_and]

theorem tree_soundness (places trees : Nat) (hp : places ≤ P) (ht : trees ≤ P) :
    Soundness (F P) (treeMain places trees hp ht) (fun _ => True) treeSpec := by
  circuit_proof_start [treeMain, present, scalarRead, Gadgets.IsZeroField.circuit]
  obtain ⟨hi, hpc, htc, hps, hols, hlss⟩ := h_input
  obtain ⟨hpp, hix, htp, hol, hls, hone, hzero⟩ := h_holds
  have hv := tree_value
    (⟨input_oracle, input_placeCount, input_treeCount, input_places,
      input_oneList, input_lists⟩ : TreeInput places trees (F P))
    _ _ _ _ _ _ _ hpp hix htp hol hls (by simpa only [sub_eq_zero] using hone) hzero
  simpa only [treeSpec, circuit_norm, explicit_provable_type] using hv

theorem tree_completeness (places trees : Nat) (hp : places ≤ P) (ht : trees ≤ P) :
    Completeness (F P) (treeMain places trees hp ht) (fun _ => True) := by
  circuit_proof_start [treeMain, present, scalarRead, Gadgets.IsZeroField.circuit]

def tree (places trees : Nat) (hp : places ≤ P) (ht : trees ≤ P) :
    FormalCircuit (F P) (TreeInput places trees) TreeResult where
  main := treeMain places trees hp ht
  Spec := treeSpec
  soundness := tree_soundness places trees hp ht
  completeness := tree_completeness places trees hp ht

def treeInputOf {w : FrontSize} {F : Type} (oracle : F) (x : FrontCells w F) :
    TreeInput w.places w.trees F :=
  ⟨oracle, x.placeCount, x.treeCount, x.places.map (·.tree),
    x.trees.map (·.oneList), x.trees.map (·.lists)⟩

/-- The two indexed reads describe the actual book reconstructed from these
cells. Neither an existing place nor an existing tree is a premise. -/
theorem treeOption_of_front {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (oracle : F P) (x : FrontCells w (F P)) :
    treeOption (treeInputOf oracle x) =
      (((frontAbs codes frame x).book.place[oracle.val]?).bind fun q =>
        ((frontAbs codes frame x).book.trees[q.1]?).map fun t => (t.oneList, t.lists)) := by
  by_cases hp : oracle.val < min x.placeCount.val w.places
  · have hpo : oracle.val < w.places := lt_of_lt_of_le hp (Nat.min_le_right ..)
    have hpc : oracle.val < x.placeCount.val := lt_of_lt_of_le hp (Nat.min_le_left ..)
    have hi : treeIndex (treeInputOf oracle x) = x.places[oracle.val].tree := by
      simp [treeIndex, treeInputOf, List.getD_eq_getElem?_getD, List.getElem?_take,
        hpo, hpc]
    simp only [treeOption]
    rw [hi]
    by_cases ht : x.places[oracle.val].tree.val < min x.treeCount.val w.trees
    · have hto : x.places[oracle.val].tree.val < w.trees :=
        lt_of_lt_of_le ht (Nat.min_le_right ..)
      have htc : x.places[oracle.val].tree.val < x.treeCount.val :=
        lt_of_lt_of_le ht (Nat.min_le_left ..)
      simp [treeInputOf, hp, ht, frontAbs, frontTreeAbs,
        List.getD_eq_getElem?_getD, List.getElem?_take, hpo, hpc, hto, htc]
    · have hn : (frontAbs codes frame x).book.trees[x.places[oracle.val].tree.val]? = none := by
        apply Array.getElem?_eq_none
        rw [frontAbs_tree_count]
        omega
      simp only [treeInputOf] at *
      simp only [hp, ht, and_false, if_false]
      have hp' : (frontAbs codes frame x).book.place[oracle.val]? =
          some (x.places[oracle.val].tree.val, x.places[oracle.val].part.val) := by
        simp [frontAbs, List.getElem?_take, hpo, hpc]
      rw [hp', Option.bind_some, hn, Option.map_none]
  · have hn : (frontAbs codes frame x).book.place[oracle.val]? = none := by
      apply Array.getElem?_eq_none
      rw [frontAbs_place_count]
      omega
    simp only [treeOption, treeInputOf, hp, false_and, if_false, hn, Option.bind_none]

theorem tree_of_spec {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (oracle : F P) (x : FrontCells w (F P)) (o : TreeResult (F P))
    (h : treeSpec (treeInputOf oracle x) o) :
    let t := frontAbs codes frame x
    o.present = bit (((t.book.place[oracle.val]?).bind fun q => t.book.trees[q.1]?).isSome) ∧
      o.ready = bit (Ground.on ((t.book.place[oracle.val]?).bind fun q => t.book.trees[q.1]?)
        fun tr => !tr.oneList || tr.lists == 0) := by
  rw [treeSpec, treeOption_of_front codes frame oracle x] at h
  cases hp : (frontAbs codes frame x).book.place[oracle.val]? with
  | none => simpa only [hp, Option.bind_none, Ground.on, Option.map_none,
      Option.getD_none] using h
  | some q =>
    cases ht : (frontAbs codes frame x).book.trees[q.1]? with
    | none => simpa only [hp, ht, Option.bind_some, Option.map_none, Ground.on,
        Option.getD_none] using h
    | some tr => simpa only [hp, ht, Option.bind_some, Option.map_some, Ground.on,
        Option.getD_some] using h

/-- Compute the actual decoded prefix length, including saturating counts.
Adding untrusted count cells directly would give the wrong front clause 17. -/
def countMain (n : Nat) (hn : n ≤ P) (count : Expression (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let mask ← prefixCircuit n hn count
  return cellSum mask.toList

instance countElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) field field (countMain n hn) := by
  elaborate_circuit

def countSpec (n : Nat) (count out : F P) : Prop :=
  out = ((min count.val n : Nat) : F P)

theorem prefix_sum (n count : Nat) :
    ((List.range n).map fun k => if k < count then (1 : F P) else 0).sum =
      ((min count n : Nat) : F P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : n < count
    · simp [h, Nat.min_eq_right (by omega : n ≤ count),
        Nat.min_eq_right (by omega : n + 1 ≤ count), Nat.cast_add, Nat.cast_one]
    · simp [h, Nat.min_eq_left (by omega : count ≤ n),
        Nat.min_eq_left (by omega : count ≤ n + 1)]

theorem prefix_sum_of_spec {n : Nat} (count : F P) (mask : Vector (F P) n)
    (h : prefixSpec count mask) : mask.toList.sum = ((min count.val n : Nat) : F P) := by
  have he : mask.toList =
      (List.range n).map fun k => if k < count.val then (1 : F P) else 0 := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simpa using h ⟨k, by simpa using hk⟩
  rw [he, prefix_sum]

theorem count_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := field) (Output := field) (F P)
      (countMain n hn) (fun _ => True) (countSpec n) := by
  circuit_proof_start [countMain, prefixCircuit]
  have hs := prefix_sum_of_spec input _ h_holds
  simpa only [countSpec, cellSum_eval, ← Vector.toList_map, eval_vector] using hs

theorem count_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := field) (Output := field) (F P)
      (countMain n hn) (fun _ => True) := by
  circuit_proof_start [countMain, prefixCircuit]

def count (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) field field where
  main := countMain n hn
  Spec := countSpec n
  soundness := count_soundness n hn
  completeness := count_completeness n hn

structure Header (F : Type) where
  roots : F
  passing : F
  oracleCount : F
  placeCount : F
deriving ProvableStruct

def headerOf {w : FrontSize} {F : Type} (x : FrontCells w F) : Header F :=
  ⟨x.roots, x.passing, x.oracleCount, x.placeCount⟩

def headerSpec (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (i : Header (F P)) : Prop :=
  i.roots.val = p.nums.free ∧ i.passing = 0 ∧
    min i.oracleCount.val oracles = min i.placeCount.val places ∧
    H2K.Pub.pubOk p codes = true ∧
    (guardedProximityTestParts.front p).planOk = true

/-- The natural public count bound is checked as a constant. There is no
free_lt assumption, even for a malformed public plan with free >= P. -/
def headerMain (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (ho : oracles < P) (hp : places < P)
    (i : Var Header (F P)) : Circuit (F P) Unit := do
  (.const (bit (decide (p.nums.free < P))) : Expression (F P)) === 1
  i.roots === .const (p.nums.free : F P)
  i.passing === 0
  let no ← count oracles ho.le i.oracleCount
  let np ← count places hp.le i.placeCount
  no === np
  (.const (bit (H2K.Pub.pubOk p codes)) : Expression (F P)) === 1
  (.const (bit (guardedProximityTestParts.front p).planOk) : Expression (F P)) === 1

instance headerElaborated (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (ho : oracles < P) (hp : places < P) :
    ElaboratedCircuit (F P) Header unit (headerMain p codes oracles places ho hp) := by
  elaborate_circuit

theorem header_soundness (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (ho : oracles < P) (hp : places < P) :
    FormalAssertion.Soundness (F P) (headerMain p codes oracles places ho hp)
      (fun _ => True) (headerSpec p codes oracles places) := by
  circuit_proof_start [headerMain, count]
  obtain ⟨hbound, hroot, hpass, hno, hnp, heq, hpub, hplan⟩ := h_holds
  have hb : p.nums.free < P := of_decide_eq_true ((bit_eq_one _).mp hbound)
  refine ⟨(cast_eq_iff _ _ hb).mp hroot, hpass, ?_,
    (bit_eq_one _).mp hpub, (bit_eq_one _).mp hplan⟩
  have hc : ((min input_oracleCount.val oracles : Nat) : F P) =
      ((min input_placeCount.val places : Nat) : F P) :=
    hno.symm.trans (heq.trans hnp)
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.min_le_right ..) ho),
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.min_le_right ..) hp)] using hv

theorem header_completeness (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (ho : oracles < P) (hp : places < P) :
    FormalAssertion.Completeness (F P) (headerMain p codes oracles places ho hp)
      (fun _ => True) (headerSpec p codes oracles places) := by
  circuit_proof_start [headerMain, count]
  obtain ⟨hr, ht, hc, hpub, hplan⟩ := h_spec
  have hb : p.nums.free < P := hr ▸ ZMod.val_lt input_roots
  refine ⟨(bit_eq_one _).mpr (decide_eq_true hb), ?_, ht, ?_,
    (bit_eq_one _).mpr hpub, (bit_eq_one _).mpr hplan⟩
  · exact (cast_eq_iff _ _ hb).mpr hr
  · exact h_env.1.trans ((congrArg (fun n : Nat => (n : F P)) hc).trans h_env.2.symm)

def header (p : P12) (codes : OnBytes.Codes) (oracles places : Nat)
    (ho : oracles < P) (hp : places < P) : FormalAssertion (F P) Header where
  main := headerMain p codes oracles places ho hp
  Spec := headerSpec p codes oracles places
  soundness := header_soundness p codes oracles places ho hp
  completeness := header_completeness p codes oracles places ho hp

/-- These are exactly the header's upstream consequences on the *same* front
state. In particular the book comparison uses decoded array lengths. -/
theorem header_of_spec {w : FrontSize} (p : P12) (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P))
    (h : headerSpec p codes w.oracles w.places (headerOf x)) :
    let t := frontAbs codes frame x
    t.roots = p.nums.free ∧ t.pass = .nothing ∧
      t.st.oracles.size = t.book.place.size ∧ H2K.Pub.pubOk p t.st.codes = true ∧
      (guardedProximityTestParts.front p).planOk = true := by
  obtain ⟨hr, ht, hc, hpub, hplan⟩ := h
  exact ⟨hr, (passingAbs_nothing_iff _ _).mpr ht,
    (frontAbs_oracle_count codes frame x).trans
      (hc.trans (frontAbs_place_count codes frame x).symm), hpub, hplan⟩

theorem header_of_circuit {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (ho : w.oracles < P) (hp : w.places < P) (frame : T12) (x : FrontCells w (F P))
    (offset : Nat) (env : Environment (F P)) (iv : Var Header (F P))
    (hi : eval env iv = headerOf x)
    (hh : ConstraintsHold.Soundness env
      ((headerMain p codes w.oracles w.places ho hp iv).operations offset)) :
    let t := frontAbs codes frame x
    t.roots = p.nums.free ∧ t.pass = .nothing ∧
      t.st.oracles.size = t.book.place.size ∧ H2K.Pub.pubOk p t.st.codes = true ∧
      (guardedProximityTestParts.front p).planOk = true :=
  header_of_spec p codes frame x
    (header_soundness p codes w.oracles w.places ho hp offset env iv
      (headerOf x) hi trivial hh).1

structure GroupHeader (F : Type) where
  inRun : F
  memberCount : F
  keptCount : F
deriving ProvableStruct

def groupHeaderOf {w : FrontSize} {F : Type} (x : FrontGroupCells w F) : GroupHeader F :=
  ⟨x.inRun, x.memberCount, x.keptCount⟩

def groupHeaderSpec (members : Nat) (i : GroupHeader (F P)) : Prop :=
  i.inRun ≠ 1 ∧ 0 < min i.memberCount.val members ∧
    i.keptCount.val = min i.memberCount.val members

def groupHeaderMain (members : Nat) (hm : members < P) (i : Var GroupHeader (F P)) :
    Circuit (F P) Unit := do
  let running ← Gadgets.IsZeroField.circuit (i.inRun - 1)
  running === 0
  let nm ← count members hm.le i.memberCount
  let empty ← Gadgets.IsZeroField.circuit nm
  empty === 0
  i.keptCount === nm

instance groupHeaderElaborated (members : Nat) (hm : members < P) :
    ElaboratedCircuit (F P) GroupHeader unit (groupHeaderMain members hm) := by
  elaborate_circuit

theorem groupHeader_soundness (members : Nat) (hm : members < P) :
    FormalAssertion.Soundness (F P) (groupHeaderMain members hm) (fun _ => True)
      (groupHeaderSpec members) := by
  circuit_proof_start [groupHeaderMain, Gadgets.IsZeroField.circuit, count]
  obtain ⟨hrun, hrun0, hcount, hempty, hempty0, hkept⟩ := h_holds
  dsimp only [countSpec] at hcount
  have hml : min input_memberCount.val members < P :=
    lt_of_le_of_lt (Nat.min_le_right ..) hm
  have hn : ((min input_memberCount.val members : Nat) : F P) ≠ 0 := by
    intro hz
    rw [hcount, hz] at hempty
    simp_all
  have hm0 : min input_memberCount.val members ≠ 0 := by
    intro hz
    simp [hz] at hn
  refine ⟨?_, Nat.pos_of_ne_zero hm0, (cast_eq_iff _ _ hml).mp (hkept.trans hcount)⟩
  intro hr
  change input_inRun = 1 at hr
  simp only [hr, sub_self, if_true] at hrun
  exact one_ne_zero (hrun.symm.trans hrun0)

theorem groupHeader_completeness (members : Nat) (hm : members < P) :
    FormalAssertion.Completeness (F P) (groupHeaderMain members hm) (fun _ => True)
      (groupHeaderSpec members) := by
  circuit_proof_start [groupHeaderMain, Gadgets.IsZeroField.circuit, count]
  change input_inRun ≠ 1 ∧ 0 < min input_memberCount.val members ∧
    input_keptCount.val = min input_memberCount.val members at h_spec
  obtain ⟨hrun, hnonempty, hkept⟩ := h_spec
  have hml : min input_memberCount.val members < P :=
    lt_of_le_of_lt (Nat.min_le_right ..) hm
  have hn : ((min input_memberCount.val members : Nat) : F P) ≠ 0 := by
    intro hz
    have hv := congrArg ZMod.val hz
    simp only [ZMod.val_natCast_of_lt hml, ZMod.val_zero] at hv
    omega
  have hk := (cast_eq_iff _ _ hml).mpr hkept
  simp_all [sub_eq_zero, countSpec]

def groupHeader (members : Nat) (hm : members < P) :
    FormalAssertion (F P) GroupHeader where
  main := groupHeaderMain members hm
  Spec := groupHeaderSpec members
  soundness := groupHeader_soundness members hm
  completeness := groupHeader_completeness members hm

theorem groupHeader_of_spec {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) (h : groupHeaderSpec w.members (groupHeaderOf x)) :
    let G := frontGroupAbs frame x
    G.inRun = false ∧ G.members.isEmpty = false ∧ G.kept.size = G.members.size := by
  change x.inRun ≠ 1 ∧ 0 < min x.memberCount.val w.members ∧
    x.keptCount.val = min x.memberCount.val w.members at h
  refine ⟨?_, ?_, ?_⟩
  · exact decide_eq_false h.1
  · simp only [Array.isEmpty, frontGroupAbs_member_count, decide_eq_false_iff_not]
    omega
  · rw [frontGroupAbs_kept_count, frontGroupAbs_member_count]
    exact h.2.2

end FlashVerify.Lane.Prox.RecordFront
