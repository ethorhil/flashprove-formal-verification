import FlashVerify.Lane.Prox.RecordShapeLock

/-! The value-dependent part of tensor ordering. Metadata can be locked to
a fixed plan without freezing any scalar, pair or dense coefficient. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure TensorPairsInput (p d : Nat) (F : Type) where
  enabled : F
  pairCount : F
  denseCount : F
  factors : Vector (Pair F) p
  denseVars : Vector F d
deriving ProvableStruct

def tensorPairsView {p d v : Nat} {F : Type} (en : F) (t : TensorCells p d v F) :
    TensorPairsInput p d F := ⟨en, t.pairCount, t.denseCount, t.factors, t.denseVars⟩

theorem tensorPairsView_eval {p d v : Nat} (env : Environment (F P))
    (en : Expression (F P)) (t : TensorCells p d v (Expression (F P))) :
    ProvableStruct.eval env (tensorPairsView en t) =
      tensorPairsView (env en) (ProvableStruct.eval env t) := by
  cases t
  simp only [tensorPairsView, circuit_norm]

def tensorPairsSpec {p d : Nat} (i : TensorPairsInput p d (F P)) : Prop :=
  i.enabled = 1 → ∀ k : Fin d, k.val < i.denseCount.val →
    ∃ h : i.denseVars[k].val < p,
      i.denseVars[k].val < i.pairCount.val ∧ i.factors[i.denseVars[k].val] = pairOnes

def tensorPairsMain (p d : Nat) (hp : p ≤ P) (hd : d ≤ P)
    (i : Var (TensorPairsInput p d) (F P)) : Circuit (F P) Unit := do
  let mask ← prefixCircuit d hd i.denseCount
  Circuit.forEach (i.denseVars.zip mask) fun x =>
    densePair p hp ⟨i.enabled * x.2, i.pairCount, x.1, i.factors⟩

instance tensorPairsElaborated (p d : Nat) (hp : p ≤ P) (hd : d ≤ P) :
    ElaboratedCircuit (F P) (TensorPairsInput p d) unit (tensorPairsMain p d hp hd) := by
  elaborate_circuit

theorem tensorPairs_soundness (p d : Nat) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit.Soundness (Input := TensorPairsInput p d) (Output := unit) (F P)
      (tensorPairsMain p d hp hd) (fun _ _ => True) (fun i _ _ => tensorPairsSpec i) := by
  circuit_proof_start [tensorPairsMain, prefixCircuit, densePair]
  obtain ⟨hen, hpc, hdc, hf, hdv⟩ := h_input
  obtain ⟨hmask, hpairs⟩ := h_holds
  intro he k hk
  dsimp only at he hk
  have hm := hmask k
  have h := hpairs k
  have hread := congrArg (fun xs : Vector (F P) d => xs[k]) hdv
  simp only [Fin.getElem_fin, Vector.getElem_zip, eval_vector, Vector.getElem_map,
    Vector.getElem_mapRange, Vector.getElem_mapIdx, circuit_norm, if_pos hk] at hm h hread
  rw [hm, he, one_mul, hread] at h
  exact h rfl

theorem tensorPairs_completeness (p d : Nat) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit.Completeness (Input := TensorPairsInput p d) (Output := unit) (F P)
      (tensorPairsMain p d hp hd)
      (fun i _ _ => IsBool i.enabled ∧ tensorPairsSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [tensorPairsMain, prefixCircuit, densePair]
  obtain ⟨hen, hpc, hdc, hf, hdv⟩ := h_input
  intro k
  have hm := h_env.1 k
  have hread := congrArg (fun xs : Vector (F P) d => xs[k]) hdv
  simp only [Fin.getElem_fin, Vector.getElem_zip, Vector.getElem_map,
    Vector.getElem_mapRange, Vector.getElem_mapIdx, circuit_norm] at hm hread ⊢
  rw [hm, hread]
  by_cases hk : k.val < input_denseCount.val
  · simp only [if_pos hk, mul_one]
    exact ⟨h_assumptions.1, fun he => h_assumptions.2 he k hk⟩
  · simp only [if_neg hk, mul_zero]
    exact ⟨Or.inl rfl, fun he => False.elim (zero_ne_one he)⟩

def tensorPairs (p d : Nat) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit (F P) (TensorPairsInput p d) unit where
  main := tensorPairsMain p d hp hd
  Spec i _ _ := tensorPairsSpec i
  ProverAssumptions i _ _ := IsBool i.enabled ∧ tensorPairsSpec i
  soundness := tensorPairs_soundness p d hp hd
  completeness := tensorPairs_completeness p d hp hd

structure FormPairsInput (t e p d v : Nat) (F : Type) where
  enabled : F
  formData : FormCells t e p d v F
deriving ProvableStruct

def formPairsMain (t e p d v : Nat) (ht : t ≤ P) (hp : p ≤ P) (hd : d ≤ P)
    (i : Var (FormPairsInput t e p d v) (F P)) : Circuit (F P) Unit := do
  let mask ← prefixCircuit t ht i.formData.tensorCount
  Circuit.forEach (i.formData.terms.zip mask) fun x =>
    tensorPairs p d hp hd (tensorPairsView (i.enabled * x.2) x.1)

instance formPairsElaborated (t e p d v : Nat) (ht : t ≤ P) (hp : p ≤ P) (hd : d ≤ P) :
    ElaboratedCircuit (F P) (FormPairsInput t e p d v) unit
      (formPairsMain t e p d v ht hp hd) := by
  elaborate_circuit

theorem formPairs_soundness (t e p d v : Nat) (ht : t ≤ P) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit.Soundness (Input := FormPairsInput t e p d v) (Output := unit) (F P)
      (formPairsMain t e p d v ht hp hd) (fun _ _ => True)
      (fun i _ _ => i.enabled = 1 → formPairsGood i.formData) := by
  circuit_proof_start [formPairsMain, prefixCircuit, tensorPairs]
  obtain ⟨hen, htc, hec, hterms, hsingles⟩ := h_input
  obtain ⟨hmask, hpairs⟩ := h_holds
  intro he k hk
  dsimp only at he hk
  have hm := hmask k
  have h := hpairs k
  have hread : ProvableStruct.eval env input_var_formData_terms[k.val] = input_formData_terms[k.val] := by
    exact struct_vector_get_eval env input_var_formData_terms input_formData_terms hterms k
  rw [tensorPairsView_eval] at h
  simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hen] at hm h
  rw [he, hm, if_pos hk, mul_one, hread] at h
  exact h rfl

theorem formPairs_completeness (t e p d v : Nat) (ht : t ≤ P) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit.Completeness (Input := FormPairsInput t e p d v) (Output := unit) (F P)
      (formPairsMain t e p d v ht hp hd)
      (fun i _ _ => IsBool i.enabled ∧ (i.enabled = 1 → formPairsGood i.formData))
      (fun _ _ _ => True) := by
  circuit_proof_start [formPairsMain, prefixCircuit, tensorPairs]
  obtain ⟨hen, htc, hec, hterms, hsingles⟩ := h_input
  intro k
  have hm := h_env.1 k
  have hread : ProvableStruct.eval env.toEnvironment input_var_formData_terms[k.val] = input_formData_terms[k.val] := by
    exact struct_vector_get_eval env.toEnvironment input_var_formData_terms input_formData_terms hterms k
  rw [tensorPairsView_eval]
  simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hen] at hm ⊢
  rw [hm, hread]
  by_cases hk : k.val < input_formData_tensorCount.val
  · simp only [if_pos hk, mul_one]
    exact ⟨h_assumptions.1, fun he => h_assumptions.2 he k hk⟩
  · simp only [if_neg hk, mul_zero]
    exact ⟨Or.inl rfl, fun he => False.elim (zero_ne_one he)⟩

def formPairs (t e p d v : Nat) (ht : t ≤ P) (hp : p ≤ P) (hd : d ≤ P) :
    GeneralFormalCircuit (F P) (FormPairsInput t e p d v) unit where
  main := formPairsMain t e p d v ht hp hd
  Spec i _ _ := i.enabled = 1 → formPairsGood i.formData
  ProverAssumptions i _ _ := IsBool i.enabled ∧ (i.enabled = 1 → formPairsGood i.formData)
  soundness := formPairs_soundness t e p d v ht hp hd
  completeness := formPairs_completeness t e p d v ht hp hd

def rowPairsMain (w : RowSize) (ht : w.terms ≤ P) (hf : w.forms ≤ P)
    (hft : w.tensors ≤ P) (hp : w.pairs ≤ P) (hd : w.dense ≤ P)
    (i : Var (RowCells w) (F P)) : Circuit (F P) Unit := do
  let terms ← prefixCircuit w.terms ht i.termCount
  Circuit.forEach (i.terms.zip terms) fun x =>
    tensorPairs w.pairs w.dense hp hd (tensorPairsView x.2 x.1.tensor)
  let forms ← prefixCircuit w.forms hf i.formCount
  Circuit.forEach (i.forms.zip forms) fun x =>
    formPairs w.tensors w.entries w.pairs w.dense w.values hft hp hd ⟨x.2, x.1.form⟩

instance rowPairsElaborated (w : RowSize) (ht : w.terms ≤ P) (hf : w.forms ≤ P)
    (hft : w.tensors ≤ P) (hp : w.pairs ≤ P) (hd : w.dense ≤ P) :
    ElaboratedCircuit (F P) (RowCells w) unit (rowPairsMain w ht hf hft hp hd) := by
  elaborate_circuit

theorem rowPairs_soundness (w : RowSize) (ht : w.terms ≤ P) (hf : w.forms ≤ P)
    (hft : w.tensors ≤ P) (hp : w.pairs ≤ P) (hd : w.dense ≤ P) :
    GeneralFormalCircuit.Soundness (Input := RowCells w) (Output := unit) (F P)
      (rowPairsMain w ht hf hft hp hd) (fun _ _ => True) (fun i _ _ => rowPairsGood i) := by
  circuit_proof_start [rowPairsMain, prefixCircuit, tensorPairs, formPairs]
  obtain ⟨hkind, htc, hsc, hrc, hfc, hterms, hsingles, hruns, hforms⟩ := h_input
  obtain ⟨htm, htgood, hfm, hfgood⟩ := h_holds
  constructor
  · intro k hk
    dsimp only at hk
    have hm := htm k
    have hg := htgood k
    have hr : ProvableStruct.eval env input_var_terms[k.val] = input_terms[k.val] := by
      exact struct_vector_get_eval env input_var_terms input_terms hterms k
    have hr' := congrArg (fun x => x.tensor) hr
    simp only [circuit_norm] at hr'
    rw [tensorPairsView_eval] at hg
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm hg
    rw [hm, if_pos hk, hr'] at hg
    exact hg rfl
  · intro k hk
    dsimp only at hk
    have hm := hfm k
    have hg := hfgood k
    have hr : ProvableStruct.eval env input_var_forms[k.val] = input_forms[k.val] := by
      exact struct_vector_get_eval env input_var_forms input_forms hforms k
    have hr' := congrArg (fun x => x.form) hr
    simp only [circuit_norm] at hr'
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hr'] at hm hg
    rw [hm, if_pos hk] at hg
    exact hg rfl

theorem rowPairs_completeness (w : RowSize) (ht : w.terms ≤ P) (hf : w.forms ≤ P)
    (hft : w.tensors ≤ P) (hp : w.pairs ≤ P) (hd : w.dense ≤ P) :
    GeneralFormalCircuit.Completeness (Input := RowCells w) (Output := unit) (F P)
      (rowPairsMain w ht hf hft hp hd) (fun i _ _ => rowPairsGood i) (fun _ _ _ => True) := by
  circuit_proof_start [rowPairsMain, prefixCircuit, tensorPairs, formPairs]
  obtain ⟨hkind, htc, hsc, hrc, hfc, hterms, hsingles, hruns, hforms⟩ := h_input
  obtain ⟨htm, _, hfm, _⟩ := h_env
  constructor
  · intro k
    have hm := htm k
    have hr : ProvableStruct.eval env.toEnvironment input_var_terms[k.val] = input_terms[k.val] := by
      exact struct_vector_get_eval env.toEnvironment input_var_terms input_terms hterms k
    have hr' := congrArg (fun x => x.tensor) hr
    simp only [circuit_norm] at hr'
    rw [tensorPairsView_eval]
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm] at hm ⊢
    rw [hm, hr']
    by_cases hk : k.val < input_termCount.val
    · simp only [if_pos hk]
      exact ⟨Or.inr rfl, fun _ => h_assumptions.1 k hk⟩
    · simp only [if_neg hk]
      exact ⟨Or.inl rfl, fun he => False.elim (zero_ne_one he)⟩
  · intro k
    have hm := hfm k
    have hr : ProvableStruct.eval env.toEnvironment input_var_forms[k.val] = input_forms[k.val] := by
      exact struct_vector_get_eval env.toEnvironment input_var_forms input_forms hforms k
    have hr' := congrArg (fun x => x.form) hr
    simp only [circuit_norm] at hr'
    simp only [Fin.getElem_fin, Vector.getElem_zip, circuit_norm, hr'] at hm ⊢
    rw [hm]
    by_cases hk : k.val < input_formCount.val
    · simp only [if_pos hk]
      exact ⟨Or.inr rfl, fun _ => h_assumptions.2 k hk⟩
    · simp only [if_neg hk]
      exact ⟨Or.inl rfl, fun he => False.elim (zero_ne_one he)⟩

def rowPairs (w : RowSize) (ht : w.terms ≤ P) (hf : w.forms ≤ P)
    (hft : w.tensors ≤ P) (hp : w.pairs ≤ P) (hd : w.dense ≤ P) :
    GeneralFormalCircuit (F P) (RowCells w) unit where
  main := rowPairsMain w ht hf hft hp hd
  Spec i _ _ := rowPairsGood i
  ProverAssumptions i _ _ := rowPairsGood i
  soundness := rowPairs_soundness w ht hf hft hp hd
  completeness := rowPairs_completeness w ht hf hft hp hd

end FlashVerify.Lane.Prox.Record
