import FlashVerify.Lane.Prox.RecordShapeNat

/-! Cell-indexed reads of an arbitrary fixed-size record.  Both the prefix
count and index are cells; no record-lookup hypothesis is required. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev RecordReadInput (n : Nat) (I : TypeMap) :=
  ProvablePair field (ProvablePair field (ProvableVector I n))

section
variable {I : TypeMap} [ProvableType I]

def recordReadMain (n : Nat) (hn : n ≤ P)
    (i : Var (RecordReadInput n I) (F P)) : Circuit (F P) (Var I (F P)) := do
  let columns := Vector.ofFn fun j : Fin (size I) => i.2.2.map fun r => (toElements r)[j]
  let cells ← Circuit.map columns fun column => scalarRead n hn ⟨i.1, i.2.1, column⟩
  return (fromElements (F := Expression (F P)) cells : I (Expression (F P)))

instance recordReadElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (RecordReadInput n I) I (recordReadMain n hn) := by
  elaborate_circuit

def recordReadSpec {n : Nat} (i : RecordReadInput n I (F P)) (o : I (F P)) : Prop :=
  ∀ k : Fin (size I), (toElements o)[k] =
    ((i.2.2.map fun r => (toElements r)[k]).toList.take i.1.val).getD i.2.1.val 0

theorem recordRead_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := RecordReadInput n I) (Output := I)
      (F P) (recordReadMain n hn) (fun _ => True) recordReadSpec := by
  circuit_proof_start [recordReadMain, scalarRead]
  have hcount : Expression.eval env input_var.1 = input.1 := congrArg Prod.fst h_input
  have hindex : Expression.eval env input_var.2.1 = input.2.1 :=
    congrArg (fun x => x.2.1) h_input
  have hdata : eval env input_var.2.2 = input.2.2 := congrArg (fun x => x.2.2) h_input
  simp only [hcount, hindex] at h_holds
  intro k
  have h := h_holds k
  simp only [recordReadSpec, ProvableType.eval_fromElements,
    ProvableType.toElements_fromElements, Vector.getElem_map,
    Vector.getElem_mapRange, circuit_norm]
  have heval : eval env input_var.2.2 = input.2.2 := by
    exact congrArg (fun x => x.2.2) h_input
  have hcolumns : (input_var.2.2.map fun r => (toElements r)[k.val]).map (Expression.eval env) =
      input.2.2.map (fun r => (toElements r)[k.val]) := by
    ext j
    simp only [Vector.getElem_map]
    rw [ProvableType.getElem_eval_toElements (α := I) _ k.val k.isLt]
    have hr := getElem_eval_vector env input_var.2.2 j (by assumption)
    rw [heval] at hr
    rw [hr]
  simpa only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_mapIdx,
    circuit_norm, hcount, hindex, hcolumns] using h

theorem recordRead_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := RecordReadInput n I) (Output := I)
      (F P) (recordReadMain n hn) (fun _ => True) := by
  circuit_proof_start [recordReadMain, scalarRead]

def recordRead (n : Nat) (hn : n ≤ P) :
    FormalCircuit (F P) (RecordReadInput n I) I where
  main := recordReadMain n hn
  Spec := recordReadSpec
  soundness := recordRead_soundness n hn
  completeness := recordRead_completeness n hn

theorem recordReadSpec_get {n : Nat} (i : RecordReadInput n I (F P)) (o : I (F P))
    (h : recordReadSpec i o) (hi : i.2.1.val < i.1.val) (hn : i.2.1.val < n) :
    o = i.2.2[i.2.1.val] := by
  have hcells : toElements o = toElements i.2.2[i.2.1.val] := by
    ext k hk
    have hh := h ⟨k, hk⟩
    simpa only [Fin.getElem_fin, Vector.toList_map, List.getD_eq_getElem?_getD,
      List.getElem?_take, hi, ↓reduceIte, List.getElem?_map, Vector.getElem?_toList,
      Vector.getElem?_eq_getElem hn, Option.map_some, Option.getD_some] using hh
  simpa only [ProvableType.fromElements_toElements] using
    congrArg (fun v => (fromElements v : I (F P))) hcells

theorem prefix_ones_present {n : Nat} (count index : F P)
    (h : ((Vector.replicate n (1 : F P)).toList.take count.val).getD index.val 0 = 1) :
    index.val < count.val ∧ index.val < n := by
  by_cases hc : index.val < count.val <;> by_cases hn : index.val < n
  · exact ⟨hc, hn⟩
  all_goals simp [Vector.toList_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_take, hc, hn] at h

theorem recordReadSpec_present {n : Nat} (i : RecordReadInput n I (F P)) (o : I (F P))
    (h : recordReadSpec i o) (k : Fin (size I)) (hk : (toElements o)[k] ≠ 0) :
    i.2.1.val < i.1.val ∧ i.2.1.val < n := by
  constructor
  · by_contra hc
    apply hk
    simpa [Vector.toList_map, List.getD_eq_getElem?_getD, List.getElem?_take, hc] using h k
  · by_contra hn
    apply hk
    simpa [Vector.toList_map, List.getD_eq_getElem?_getD, List.getElem?_take,
      Vector.getElem?_toList, show n ≤ i.2.1.val by omega] using h k

def recordAtMain (n : Nat) (hn : n ≤ P)
    (i : Var (RecordReadInput n I) (F P)) : Circuit (F P) (Var I (F P)) := do
  let present ← scalarRead n hn ⟨i.1, i.2.1, Vector.replicate n 1⟩
  present === 1
  recordRead n hn i

instance recordAtElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (RecordReadInput n I) I (recordAtMain n hn) := by
  elaborate_circuit

def recordAtSpec {n : Nat} (i : RecordReadInput n I (F P)) (o : I (F P)) : Prop :=
  ∃ h : i.2.1.val < n, i.2.1.val < i.1.val ∧ o = i.2.2[i.2.1.val]

theorem recordAt_soundness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (Input := RecordReadInput n I) (Output := I)
      (F P) (recordAtMain n hn) (fun _ _ => True) (fun i o _ => recordAtSpec i o) := by
  circuit_proof_start [recordAtMain, scalarRead, recordRead]
  have hc := congrArg Prod.fst h_input
  have hi := congrArg (fun x => x.2.1) h_input
  dsimp only at hc hi
  simp only [Vector.map_replicate, circuit_norm, hc, hi] at h_holds
  obtain ⟨hp, heq, hv⟩ := h_holds
  have hb := prefix_ones_present input.1 input.2.1 (hp.symm.trans heq)
  exact ⟨hb.2, hb.1, recordReadSpec_get input _ hv hb.1 hb.2⟩

theorem recordAt_completeness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (Input := RecordReadInput n I) (Output := I)
      (F P) (recordAtMain n hn)
      (fun i _ _ => i.2.1.val < i.1.val ∧ i.2.1.val < n) (fun _ _ _ => True) := by
  circuit_proof_start [recordAtMain, scalarRead, recordRead]
  have hc := congrArg Prod.fst h_input
  have hi := congrArg (fun x => x.2.1) h_input
  dsimp only at hc hi
  simp only [Vector.map_replicate, circuit_norm, hc, hi] at h_env
  simp only [h_env]
  simp [Vector.toList_replicate, List.getD_eq_getElem?_getD, List.getElem?_take,
    h_assumptions.1, h_assumptions.2]

def recordAt (n : Nat) (hn : n ≤ P) : GeneralFormalCircuit (F P) (RecordReadInput n I) I where
  main := recordAtMain n hn
  Spec i o _ := recordAtSpec i o
  ProverAssumptions i _ _ := i.2.1.val < i.1.val ∧ i.2.1.val < n
  soundness := recordAt_soundness n hn
  completeness := recordAt_completeness n hn
end
end FlashVerify.Lane.Prox.Record
