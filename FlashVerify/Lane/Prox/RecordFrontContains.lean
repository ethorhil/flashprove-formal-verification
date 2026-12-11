import FlashVerify.Lane.Prox.RecordFront
import Clean.Gadgets.IsZero

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem mem_prefix_iff {n : Nat} (data : Vector (F P) n) (count : Nat) (x : F P) :
    x ∈ data.toList.take count ↔ ∃ k : Fin n, k.val < count ∧ data[k] = x := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem h
    have hk' : k < min count n := by simpa using hk
    have hn : k < n := by omega
    have hc : k < count := by omega
    exact ⟨⟨k, hn⟩, hc, by simpa using he⟩
  · rintro ⟨k, hk, he⟩
    have hlen : k.val < (data.toList.take count).length := by simp; omega
    have hv : (data.toList.take count)[k.val] = x := by simpa using he
    exact List.mem_of_getElem hv

def containsMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let active ← prefixCircuit n hn i.count
  let same ← Circuit.map (i.data.map fun x => x - i.index) Gadgets.IsZeroField.circuit
  let absent ← Gadgets.IsZero.circuit (M := fields n)
    (Vector.ofFn fun k : Fin n => active[k] * same[k])
  return 1 - absent

instance containsElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) field (containsMain n hn) := by
  elaborate_circuit

def containsSpec {n : Nat} (i : ScalarReadInput n (F P)) (o : F P) : Prop :=
  o = if i.index ∈ i.data.toList.take i.count.val then 1 else 0

theorem contains_value {n : Nat} (i : ScalarReadInput n (F P))
    (active same : Vector (F P) n) (absent : F P)
    (ha : prefixSpec i.count active)
    (he : ∀ k : Fin n, same[k] = if i.data[k] = i.index then 1 else 0)
    (hz : absent = if (Vector.ofFn fun k : Fin n => active[k] * same[k]) =
        (0 : Vector (F P) n) then 1 else 0) : containsSpec i (1 - absent) := by
  have hziff : (Vector.ofFn fun k : Fin n => active[k] * same[k]) =
      (0 : Vector (F P) n) ↔ i.index ∉ i.data.toList.take i.count.val := by
    constructor
    · intro hzero hmem
      obtain ⟨k, hk, hv⟩ := (mem_prefix_iff i.data i.count.val i.index).mp hmem
      have hc := congrArg (fun v : Vector (F P) n => v[k.val]) hzero
      have hka := ha k
      have hke := he k
      simp only [Fin.getElem_fin] at hka hke hv
      have h0 : (0 : Vector (F P) n)[k.val] = 0 := by simp
      simp only [Vector.getElem_ofFn, Fin.getElem_fin] at hc
      rw [hka, hke, if_pos hk, if_pos hv, one_mul, h0] at hc
      exact one_ne_zero hc
    · intro hnone
      apply Vector.ext
      intro k hk
      have h0 : (0 : Vector (F P) n)[k] = 0 := by simp
      rw [Vector.getElem_ofFn, h0, ha ⟨k, hk⟩, he ⟨k, hk⟩]
      by_cases hc : k < i.count.val
      · have hv : i.data[k] ≠ i.index := by
          intro h
          exact hnone ((mem_prefix_iff i.data i.count.val i.index).mpr ⟨⟨k, hk⟩, hc, h⟩)
        simp [hc, hv]
      · simp [hc]
  simp only [hziff] at hz
  by_cases hm : i.index ∈ i.data.toList.take i.count.val <;>
    simp_all [containsSpec]

theorem contains_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := ScalarReadInput n) (Output := field) (F P)
      (containsMain n hn) (fun _ => True) containsSpec := by
  circuit_proof_start [containsMain, prefixCircuit, Gadgets.IsZeroField.circuit,
    Gadgets.IsZero.circuit]
  obtain ⟨hc, hi, hd⟩ := h_input
  obtain ⟨ha, he, hz⟩ := h_holds
  let same : Vector (F P) n := Vector.ofFn fun k =>
    env.get (i₀ + n * 2 + k.val * 2 + 1)
  apply contains_value
    (⟨input_count, input_index, input_data⟩ : ScalarReadInput n (F P)) _ same _ ha
  · intro k
    have hv := he k
    simpa only [same, Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map,
      circuit_norm, sub_eq_zero,
      ← hd, eval_vector, Vector.getElem_map] using hv
  · simpa only [same, Gadgets.IsZero.Spec, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, Fin.getElem_fin, Vector.map_ofFn,
      Vector.getElem_ofFn, circuit_norm, Function.comp_def] using hz trivial

theorem contains_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := ScalarReadInput n) (Output := field) (F P)
      (containsMain n hn) (fun _ => True) := by
  circuit_proof_start [containsMain, prefixCircuit, Gadgets.IsZeroField.circuit,
    Gadgets.IsZero.circuit]
  trivial

def contains (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) (ScalarReadInput n) field where
  main := containsMain n hn
  Spec := containsSpec
  soundness := contains_soundness n hn
  completeness := contains_completeness n hn

end FlashVerify.Lane.Prox.RecordFront
