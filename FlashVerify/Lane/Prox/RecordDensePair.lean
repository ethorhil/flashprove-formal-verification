import FlashVerify.Lane.Prox.RecordRead
import FlashVerify.Lane.Prox.RecordQuery

/-! Check a dense-variable pair by a cell-indexed read, including presence.
An absent pair reads as zero and cannot pass the active `(1,1)` assertion. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def pairOnes : Pair (F P) := ⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩⟩

structure DensePairInput (pairs : Nat) (F : Type) where
  enabled : F
  count : F
  index : F
  factors : Vector (Pair F) pairs
deriving ProvableStruct

def densePairSpec {pairs : Nat} (i : DensePairInput pairs (F P)) : Prop :=
  i.enabled = 1 → ∃ h : i.index.val < pairs,
    i.index.val < i.count.val ∧ i.factors[i.index.val] = pairOnes

def densePairMain (pairs : Nat) (hp : pairs ≤ P)
    (i : Var (DensePairInput pairs) (F P)) : Circuit (F P) Unit := do
  let v ← recordRead pairs hp (i.count, (i.index, i.factors))
  i.enabled * (v.a.c0 - 1) === 0
  i.enabled * v.a.c1 === 0
  i.enabled * v.a.c2 === 0
  i.enabled * (v.b.c0 - 1) === 0
  i.enabled * v.b.c1 === 0
  i.enabled * v.b.c2 === 0

instance densePairElaborated (pairs : Nat) (hp : pairs ≤ P) :
    ElaboratedCircuit (F P) (DensePairInput pairs) unit (densePairMain pairs hp) := by
  elaborate_circuit

theorem pair_first_component (v : Pair (F P)) :
    (toElements v)[0]'(by decide) = v.a.c0 := by
  cases v with
  | mk a b =>
    cases a
    cases b
    simp only [explicit_provable_type, ProvableStruct.structToElements]
    unfold_projs
    simp only [ProvableStruct.componentsToElements, explicit_provable_type,
      ProvableStruct.structToElements]
    unfold_projs
    simp [ProvableStruct.componentsToElements, circuit_norm, explicit_provable_type]
    rfl

theorem densePair_value {pairs : Nat} (i : DensePairInput pairs (F P)) (v : Pair (F P))
    (hr : recordReadSpec (i.count, (i.index, i.factors)) v)
    (hz : i.enabled = 1 → v = pairOnes) : densePairSpec i := by
  intro he
  have hv := hz he
  have hne : (toElements v)[0]'(by decide) ≠ 0 := by
    rw [pair_first_component, hv]
    exact one_ne_zero
  have hb := recordReadSpec_present (i.count, (i.index, i.factors)) v hr ⟨0, by decide⟩ hne
  exact ⟨hb.2, hb.1,
    (recordReadSpec_get (i.count, (i.index, i.factors)) v hr hb.1 hb.2).symm.trans hv⟩

theorem densePair_soundness (pairs : Nat) (hp : pairs ≤ P) :
    GeneralFormalCircuit.Soundness (Input := DensePairInput pairs) (Output := unit)
      (F P) (densePairMain pairs hp) (fun _ _ => True) (fun i _ _ => densePairSpec i) := by
  circuit_proof_start [densePairMain, recordRead, eval_vector]
  obtain ⟨he, hc, hi, hf⟩ := h_input
  obtain ⟨hr, h0, h1, h2, h3, h4, h5⟩ := h_holds
  refine densePair_value (⟨input_enabled, input_count, input_index, input_factors⟩ :
    DensePairInput pairs (F P)) _ hr ?_
  intro hen
  dsimp only at hen
  simp only [hen, one_mul, sub_eq_zero] at h0 h1 h2 h3 h4 h5
  apply pair_cells_eq
  · exact ext_cells_eq _ _ h0 h1 h2
  · exact ext_cells_eq _ _ h3 h4 h5

theorem densePair_complete_value {pairs : Nat} (i : DensePairInput pairs (F P))
    (v : Pair (F P)) (hr : recordReadSpec (i.count, (i.index, i.factors)) v)
    (hb : IsBool i.enabled) (hs : densePairSpec i) :
    i.enabled * (v.a.c0 - 1) = 0 ∧ i.enabled * v.a.c1 = 0 ∧ i.enabled * v.a.c2 = 0 ∧
    i.enabled * (v.b.c0 - 1) = 0 ∧ i.enabled * v.b.c1 = 0 ∧ i.enabled * v.b.c2 = 0 := by
  rcases hb with hb | hb
  · simp [hb]
  · obtain ⟨hn, hc, hv⟩ := hs hb
    have hread := recordReadSpec_get (i.count, (i.index, i.factors)) v hr hc hn
    rw [hread, hv]
    simp [pairOnes]

theorem densePair_completeness (pairs : Nat) (hp : pairs ≤ P) :
    GeneralFormalCircuit.Completeness (Input := DensePairInput pairs) (Output := unit)
      (F P) (densePairMain pairs hp)
      (fun i _ _ => IsBool i.enabled ∧ densePairSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [densePairMain, recordRead, eval_vector]
  obtain ⟨he, hc, hi, hf⟩ := h_input
  exact densePair_complete_value (⟨input_enabled, input_count, input_index, input_factors⟩ :
    DensePairInput pairs (F P)) _ h_env h_assumptions.1 h_assumptions.2

def densePair (pairs : Nat) (hp : pairs ≤ P) :
    GeneralFormalCircuit (F P) (DensePairInput pairs) unit where
  main := densePairMain pairs hp
  Spec i _ _ := densePairSpec i
  ProverAssumptions i _ _ := IsBool i.enabled ∧ densePairSpec i
  soundness := densePair_soundness pairs hp
  completeness := densePair_completeness pairs hp
end FlashVerify.Lane.Prox.Record
