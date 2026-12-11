import FlashVerify.Lane.Prox.RecordTensorOrder
import FlashVerify.Lane.Prox.RecordGatedRange

/-! Form dimensions, tensor ordering and entry bounds over changing metadata.
Each tensor and entry is checked through a small independently proved body. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem vector_prefix_all {A : Type} {n : Nat} (xs : Vector A n) (count : Nat) (p : A → Bool) :
    (xs.toList.take count).all p = true ↔ ∀ k : Fin n, k.val < count → p xs[k] = true := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    apply h
    have hm := List.getElem_mem (l := xs.toList.take count) (n := k.val)
      (by simp; omega)
    simpa using hm
  · intro h x hx
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
    have hmin : j < min count n := by simpa using hj
    have hn : j < n := by omega
    rw [List.getElem_take, Vector.getElem_toList] at he
    rw [← he]
    exact h ⟨j, hn⟩ (by dsimp; omega)

structure FormTensorInput (p d v : Nat) (F : Type) where
  enabled : F
  bits : F
  tensor : TensorCells p d v F
deriving ProvableStruct

def formTensorMain (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) (i : Var (FormTensorInput p d v) (F P)) : Circuit (F P) Unit := do
  tensorOrder p d v hp hd hv ⟨i.enabled, i.tensor⟩
  let n ← prefixCount p (by have := record_pow_lt 32 (by omega); omega) i.tensor.pairCount
  i.enabled * (n - i.bits) === 0

instance formTensorElaborated (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) (FormTensorInput p d v) unit (formTensorMain p d v hp hd hv) := by
  elaborate_circuit

def formTensorSpec {p d v : Nat} (i : FormTensorInput p d v (F P)) : Prop :=
  i.enabled = 1 → (tensorAbs i.tensor).vars = i.bits.val ∧
    Own.tensorInOrder (tensorAbs i.tensor) = true

def formTensorHonest {p d v : Nat} (i : FormTensorInput p d v (F P)) : Prop :=
  tensorOrderHonest (⟨i.enabled, i.tensor⟩ : TensorOrderInput p d v (F P)) ∧
    (i.enabled = 1 → (tensorAbs i.tensor).vars = i.bits.val)

theorem formTensor_dimension {p d v : Nat} (hp : p < 2 ^ 32)
    (i : FormTensorInput p d v (F P)) (n : F P)
    (hn : n = ((min i.tensor.pairCount.val p : Nat) : F P))
    (hz : i.enabled * (n - i.bits) = 0) (he : i.enabled = 1) :
    (tensorAbs i.tensor).vars = i.bits.val := by
  have hP := record_pow_lt 32 (by omega)
  have hnP : min i.tensor.pairCount.val p < P := by omega
  have heq : n = i.bits := by simpa [he, sub_eq_zero] using hz
  have hv := congrArg ZMod.val heq
  rw [hn, ZMod.val_natCast_of_lt hnP] at hv
  simpa [tensorAbs, OnBytes.Tensor.vars] using hv

theorem formTensor_soundness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := FormTensorInput p d v) (Output := unit) (F P)
      (formTensorMain p d v hp hd hv) (fun _ _ => True) (fun i _ _ => formTensorSpec i) := by
  circuit_proof_start [formTensorMain, tensorOrder, prefixCount]
  obtain ⟨horder, hn, hz⟩ := h_holds
  intro he
  change input_enabled = 1 at he
  refine ⟨?_, horder he⟩
  have hP := record_pow_lt 32 (by omega)
  have hnP : min input_tensor_pairCount.val p < P := by omega
  rw [he, one_mul, sub_eq_zero, hn] at hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hnP] at hval
  simpa [tensorAbs, OnBytes.Tensor.vars] using hval

theorem formTensor_completeness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := FormTensorInput p d v) (Output := unit) (F P)
      (formTensorMain p d v hp hd hv) (fun i _ _ => formTensorHonest i) (fun _ _ _ => True) := by
  circuit_proof_start [formTensorMain, tensorOrder, prefixCount]
  refine ⟨h_assumptions.1, ?_⟩
  have hb := h_assumptions.1.1.1.1
  change IsBool input_enabled at hb
  rcases hb with hz | hone
  · simp [hz]
  · have hdims := h_assumptions.2 hone
    have hn := h_env.2
    have heq : ((min input_tensor_pairCount.val p : Nat) : F P) = input_bits := by
      apply ZMod.val_injective
      have hP := record_pow_lt 32 (by omega)
      rw [ZMod.val_natCast_of_lt (by omega)]
      simpa [tensorAbs, OnBytes.Tensor.vars] using hdims
    simp only [hn, hone, one_mul, sub_eq_zero]
    exact heq

def formTensor (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) : GeneralFormalCircuit (F P) (FormTensorInput p d v) unit where
  main := formTensorMain p d v hp hd hv
  Spec i _ _ := formTensorSpec i
  ProverAssumptions i _ _ := formTensorHonest i
  soundness := formTensor_soundness p d v hp hd hv
  completeness := formTensor_completeness p d v hp hd hv

structure FormShapeInput (t e p d v : Nat) (F : Type) where
  enabled : F
  bits : F
  form : FormCells t e p d v F
deriving ProvableStruct

def formShapeMain (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1)
    (i : Var (FormShapeInput t e p d v) (F P)) : Circuit (F P) Unit := do
  let tm ← prefixCircuit t ht i.form.tensorCount
  Circuit.forEach (i.form.terms.zip tm) fun x =>
    formTensor p d v hp hd hv ⟨i.enabled * x.2, i.bits, x.1⟩
  let em ← prefixCircuit e he i.form.entryCount
  Circuit.forEach (i.form.singles.zip em) fun x =>
    gatedRange ⟨i.enabled * x.2, x.1.index, i.bits⟩

instance formShapeElaborated (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) (FormShapeInput t e p d v) unit
      (formShapeMain t e p d v ht he hp hd hv) := by
  elaborate_circuit

theorem formShape_value {t e p d v : Nat} (i : FormShapeInput t e p d v (F P))
    (ht : ∀ k : Fin t, k.val < i.form.tensorCount.val →
      formTensorSpec (⟨i.enabled, i.bits, i.form.terms[k]⟩ : FormTensorInput p d v (F P)))
    (he : ∀ k : Fin e, k.val < i.form.entryCount.val →
      i.enabled = 1 → i.form.singles[k].index.val < 2 ^ i.bits.val) :
    i.enabled = 1 → Own.formFits (formAbs i.form) i.bits.val = true := by
  intro hen
  simp only [Own.formFits, formAbs, List.all_map, Bool.and_eq_true]
  constructor
  · apply (vector_prefix_all _ _ _).mpr
    intro k hk
    obtain ⟨hdims, horder⟩ := ht k hk hen
    change (tensorAbs i.form.terms[k]).pairs.length = i.bits.val at hdims
    change ((tensorAbs i.form.terms[k]).pairs.length == i.bits.val &&
      Own.tensorInOrder (tensorAbs i.form.terms[k])) = true
    simp only [Bool.and_eq_true]
    exact ⟨by simpa only [beq_iff_eq] using hdims, horder⟩
  · apply (vector_prefix_all _ _ _).mpr
    intro k hk
    simpa using he k hk hen

theorem formShape_soundness (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := FormShapeInput t e p d v) (Output := unit) (F P)
      (formShapeMain t e p d v ht he hp hd hv) (fun _ _ => True)
      (fun i _ _ => i.enabled = 1 → Own.formFits (formAbs i.form) i.bits.val = true) := by
  circuit_proof_start [formShapeMain, prefixCircuit, formTensor, gatedRange]
  obtain ⟨hen, hbits, htc, hec, hterms, hsingles⟩ := h_input
  obtain ⟨htm, htf, hem, hef⟩ := h_holds
  apply formShape_value
    (⟨input_enabled, input_bits, ⟨input_form_tensorCount, input_form_entryCount,
      input_form_terms, input_form_singles⟩⟩ : FormShapeInput t e p d v (F P))
  · intro k hk
    have hm := htm k
    have hf := htf k
    have hr := struct_vector_get_eval env _ _ hterms k
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm hf
    rw [hm, if_pos hk, mul_one, hr] at hf
    exact hf
  · intro k hk he'
    have hm := hem k
    have hf := hef k
    have hr := struct_vector_get_eval env _ _ hsingles k
    have hr' := congrArg EntryCells.index hr
    simp only [circuit_norm] at hr'
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm hf
    rw [hm, if_pos hk, mul_one, hr'] at hf
    exact hf.2 he'

def formShapeHonest {t e p d v : Nat} (i : FormShapeInput t e p d v (F P)) : Prop :=
  (∀ k : Fin t, formTensorHonest
    (⟨if k.val < i.form.tensorCount.val then i.enabled else 0, i.bits, i.form.terms[k]⟩ :
      FormTensorInput p d v (F P))) ∧
  (∀ k : Fin e, i.form.singles[k].index.val < 2 ^ 32 ∧
    IsBool (if k.val < i.form.entryCount.val then i.enabled else 0) ∧
    ((if k.val < i.form.entryCount.val then i.enabled else 0) = 1 →
      i.form.singles[k].index.val < 2 ^ i.bits.val))

theorem formShape_completeness (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := FormShapeInput t e p d v) (Output := unit) (F P)
      (formShapeMain t e p d v ht he hp hd hv) (fun i _ _ => formShapeHonest i) (fun _ _ _ => True) := by
  circuit_proof_start [formShapeMain, prefixCircuit, formTensor, gatedRange]
  obtain ⟨hen, hbits, htc, hec, hterms, hsingles⟩ := h_input
  obtain ⟨htm, _, hem, _⟩ := h_env
  constructor
  · intro k
    have hm := htm k
    have hr := struct_vector_get_eval env.toEnvironment _ _ hterms k
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm ⊢
    rw [hm, hr]
    have hh := h_assumptions.1 k
    split_ifs with hk <;> simpa only [hk, ↓reduceIte, mul_one, mul_zero, Fin.getElem_fin] using hh
  · intro k
    have hm := hem k
    have hr := struct_vector_get_eval env.toEnvironment _ _ hsingles k
    have hr' := congrArg EntryCells.index hr
    simp only [circuit_norm] at hr'
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm ⊢
    rw [hm, hr']
    have hh := h_assumptions.2 k
    split_ifs with hk <;> simpa only [hk, ↓reduceIte, mul_one, mul_zero, Fin.getElem_fin] using hh

def formShape (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (FormShapeInput t e p d v) unit where
  main := formShapeMain t e p d v ht he hp hd hv
  Spec i _ _ := i.enabled = 1 → Own.formFits (formAbs i.form) i.bits.val = true
  ProverAssumptions i _ _ := formShapeHonest i
  soundness := formShape_soundness t e p d v ht he hp hd hv
  completeness := formShape_completeness t e p d v ht he hp hd hv

end FlashVerify.Lane.Prox.Record
