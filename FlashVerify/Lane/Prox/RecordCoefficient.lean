import FlashVerify.Lane.Prox.RecordQuery
import FlashVerify.Lane.Prox.RecordContributions
import FlashVerify.Lane.Prox.RecordQueryState

/-! The complete four-family row coefficient. All routing and prefix tests
are computed; the coefficient is not supplied as an evaluation binding. -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem singleSpec_value (i : SingleStep (F P)) (o : Ext (F P))
    (h : singleSpec i o) :
    toE o = toE i.acc +
      (if i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
          i.term.index = i.index then toE i.term.coeff else 0) := by
  unfold singleSpec singleAbs at h
  simp only [Bool.and_eq_true, beq_iff_eq, val_eq_iff] at h
  by_cases hm : i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
      i.term.index = i.index
  · rw [if_pos ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩] at h
    change enc (toE o) = OnBytes.addE (enc (toE i.acc)) (enc (toE i.term.coeff)) at h
    rw [← enc_add] at h
    simpa only [hm, if_true] using enc_inj h
  · rw [if_neg (fun hh => hm ⟨hh.1.1, hh.1.2, hh.2⟩)] at h
    simpa only [hm, if_false, add_zero] using enc_inj h

structure RouteInput (F : Type) where
  oracle : F
  part : F
  sourceOracle : F
  sourcePart : F
  coeff : Ext F
deriving ProvableStruct

def routeMain (i : Var RouteInput (F P)) : Circuit (F P) (Var Ext (F P)) :=
  single ⟨i.oracle, i.part, 0, ⟨i.sourceOracle, i.sourcePart, 0, i.coeff⟩, ⟨0, 0, 0⟩⟩

instance routeElaborated : ElaboratedCircuit (F P) RouteInput Ext routeMain := by
  elaborate_circuit

def routeSpec (i : RouteInput (F P)) (o : Ext (F P)) : Prop :=
  toE o = if i.sourceOracle.val = i.oracle.val ∧ part i.sourcePart = part i.part
    then toE i.coeff else 0

theorem route_soundness : Soundness (F P) routeMain (fun _ => True) routeSpec := by
  circuit_proof_start [routeMain, single]
  have h := singleSpec_value _ _ h_holds
  change _ = (0 : Cb.Gl.E) + _ at h
  simpa only [routeSpec, val_eq_iff, and_true, zero_add] using h

theorem route_completeness : Completeness (F P) routeMain (fun _ => True) := by
  circuit_proof_start [routeMain, single]

def route : FormalCircuit (F P) RouteInput Ext where
  main := routeMain
  Spec := routeSpec
  soundness := route_soundness
  completeness := route_completeness

structure QueryFormInput (tensors entries pairs dense values : Nat) (F : Type) where
  index : F
  form : FormCells tensors entries pairs dense values F
deriving ProvableStruct

def queryFormMain (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (i : Var (QueryFormInput tensors entries pairs dense values) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let ts ← Circuit.map i.form.terms fun t =>
    queryTensor pairs dense values hp hd hv hc ⟨i.index, t⟩
  let es ← Circuit.map i.form.singles fun e =>
    single ⟨0, 0, i.index, ⟨0, 0, e.index, e.coeff⟩, ⟨0, 0, 0⟩⟩
  let tx ← clip tensors ht ⟨i.form.tensorCount, ts⟩
  let ex ← clip entries he ⟨i.form.entryCount, es⟩
  sum (tensors + entries) (Vector.append tx ex)

def queryFormLength (tensors entries pairs dense values : Nat) : Nat :=
  tensors * queryTensorLength pairs dense values + entries * 15 +
    tensors * 5 + entries * 5 + 3

instance queryFormElaborated (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    ElaboratedCircuit (F P) (QueryFormInput tensors entries pairs dense values) Ext
      (queryFormMain tensors entries pairs dense values ht he hp hd hv hc) := by
  elaborate_circuit_with { localLength _ := queryFormLength tensors entries pairs dense values }
    using (by
      refine ⟨?_, fun _ _ => rfl, fun _ h => h⟩
      intro i
      simp only [queryFormLength, circuit_norm]
      omega)

def queryFormSmall {tensors entries pairs dense values : Nat}
    (i : QueryFormInput tensors entries pairs dense values (F P)) : Prop :=
  i.index.val < 2 ^ 32 ∧ formSmall i.form

theorem queryForm_soundness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Soundness (F P)
      (queryFormMain tensors entries pairs dense values ht he hp hd hv hc)
      (fun _ _ => True) (fun i o _ => element o = (formAbs i.form).entry i.index.val) := by
  circuit_proof_start [queryFormMain, queryTensor, single, clip, sum]
  obtain ⟨hi, htc, hec, htt, hes⟩ := h_input
  obtain ⟨hts, hentries, htx, hex, hsum⟩ := h_holds
  simp only [eval_vector] at htx hex hsum
  have hevalAppend {a b : Nat} (xs : Vector (Ext (Expression (F P))) a)
      (ys : Vector (Ext (Expression (F P))) b) :
      Vector.map (eval env) (Vector.append xs ys) =
        Vector.append (Vector.map (eval env) xs) (Vector.map (eval env) ys) :=
    Vector.map_append
  rw [hevalAppend] at hsum
  refine form_value input_index.val _ _ _ _ _ ?_ ?_ htx hex _ hsum
  · intro k
    have hread := getElem_eval_vector env input_var_form_terms k.val k.isLt
    rw [htt] at hread
    simpa only [Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval]
      using (hts k).2
  · intro k
    have hread := getElem_eval_vector env input_var_form_singles k.val k.isLt
    rw [hes] at hread
    have h := singleSpec_value _ _ (hentries k)
    change _ = (0 : Cb.Gl.E) + _ at h
    rw [zero_add] at h
    simpa only [entrySpec, Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval,
      toE, true_and, val_eq_iff, zero_add] using h

theorem queryForm_completeness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Completeness (F P)
      (queryFormMain tensors entries pairs dense values ht he hp hd hv hc)
      (fun i _ _ => queryFormSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [queryFormMain, queryTensor, single, clip, sum]
  obtain ⟨hi, htc, hec, htt, hes⟩ := h_input
  intro k
  have hread := getElem_eval_vector env input_var_form_terms k.val k.isLt
  rw [htt] at hread
  have h := h_assumptions.2 k
  simpa only [queryTensorSmall, formSmall, Fin.getElem_fin, ← hread,
    ProvableStruct.eval_eq_eval] using And.intro h_assumptions.1 h

def queryForm (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit (F P) (QueryFormInput tensors entries pairs dense values) Ext where
  main := queryFormMain tensors entries pairs dense values ht he hp hd hv hc
  Assumptions _ _ := True
  Spec i o _ := element o = (formAbs i.form).entry i.index.val
  ProverAssumptions i _ _ := queryFormSmall i
  soundness := queryForm_soundness tensors entries pairs dense values ht he hp hd hv hc
  completeness := queryForm_completeness tensors entries pairs dense values ht he hp hd hv hc

def termValue (t : OnBytes.Term) (o : Nat) (p : OnBytes.Part) (j : Nat) : Cb.Gl.E :=
  if t.oracle = o ∧ t.part = p then decode (t.v.entry j) else 0

def singleValue (u : OnBytes.Single) (o : Nat) (p : OnBytes.Part) (j : Nat) : Cb.Gl.E :=
  if u.oracle = o ∧ u.part = p ∧ u.index = j then decode u.coeff else 0

def mainFormValue (f : OnBytes.MainForm) (o : Nat) (p : OnBytes.Part) (j : Nat) : Cb.Gl.E :=
  if f.oracle = o ∧ p = .main then decode (f.c.entry j) else 0

theorem rowValue_sums (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    rowValue r o p j =
      (r.terms.toList.map fun t => termValue t o p j).sum +
      (r.units.toList.map fun u => singleValue u o p j).sum +
      (r.runs.toList.map fun w => decode (runValue w o p j)).sum +
      (r.forms.toList.map fun f => mainFormValue f o p j).sum := by
  unfold rowValue
  simp only [← Array.foldl_toList]
  rw [fold_add_values, fold_add_values, fold_add_values, fold_add_values]
  simp only [zero_add, termValue, singleValue, mainFormValue, runValue,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, apply_ite,
    show decode OnBytes.zeroE = 0 from rfl]

structure QueryTermInput (pairs dense values : Nat) (F : Type) where
  oracle : F
  part : F
  index : F
  term : TermCells pairs dense values F
deriving ProvableStruct

def queryTermMain (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (i : Var (QueryTermInput pairs dense values) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let v ← queryTensor pairs dense values hp hd hv hc ⟨i.index, i.term.tensor⟩
  route ⟨i.oracle, i.part, i.term.oracle, i.term.part, v⟩

instance queryTermElaborated (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    ElaboratedCircuit (F P) (QueryTermInput pairs dense values) Ext
      (queryTermMain pairs dense values hp hd hv hc) := by
  elaborate_circuit_with { localLength _ := queryTensorLength pairs dense values + 15 }
    using (by
      refine ⟨?_, fun _ _ => rfl, fun _ h => h⟩
      intro i
      simp only [circuit_norm])

theorem queryTerm_soundness (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Soundness (F P) (queryTermMain pairs dense values hp hd hv hc)
      (fun _ _ => True) (fun i o _ =>
        toE o = termValue (termAbs i.term) i.oracle.val (part i.part) i.index.val) := by
  circuit_proof_start [queryTermMain, queryTensor, route]
  obtain ⟨ht, hr⟩ := h_holds
  have he := congrArg decode ht.2
  simp only [decode, element_read] at he
  simp only [termValue, termAbs, routeSpec] at hr ⊢
  rw [he] at hr
  simpa only [Nat.add_assoc] using hr

theorem queryTerm_completeness (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Completeness (F P) (queryTermMain pairs dense values hp hd hv hc)
      (fun i _ _ => queryTensorSmall ⟨i.index, i.term.tensor⟩) (fun _ _ _ => True) := by
  circuit_proof_start [queryTermMain, queryTensor, route]
  exact h_assumptions

def queryTerm (pairs dense values : Nat)
    (hp : pairs ≤ P) (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit (F P) (QueryTermInput pairs dense values) Ext where
  main := queryTermMain pairs dense values hp hd hv hc
  Assumptions _ _ := True
  Spec i o _ := toE o = termValue (termAbs i.term) i.oracle.val (part i.part) i.index.val
  ProverAssumptions i _ _ := queryTensorSmall ⟨i.index, i.term.tensor⟩
  soundness := queryTerm_soundness pairs dense values hp hd hv hc
  completeness := queryTerm_completeness pairs dense values hp hd hv hc

structure QueryMainFormInput (tensors entries pairs dense values : Nat) (F : Type) where
  oracle : F
  part : F
  index : F
  form : MainFormCells tensors entries pairs dense values F
deriving ProvableStruct

def queryMainFormMain (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31)
    (i : Var (QueryMainFormInput tensors entries pairs dense values) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let v ← queryForm tensors entries pairs dense values ht he hp hd hv hc ⟨i.index, i.form.form⟩
  route ⟨i.oracle, i.part, i.form.oracle, 0, v⟩

instance queryMainFormElaborated (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    ElaboratedCircuit (F P) (QueryMainFormInput tensors entries pairs dense values) Ext
      (queryMainFormMain tensors entries pairs dense values ht he hp hd hv hc) := by
  elaborate_circuit_with { localLength _ := queryFormLength tensors entries pairs dense values + 15 }
    using (by
      refine ⟨?_, fun _ _ => rfl, fun _ h => h⟩
      intro i
      simp only [circuit_norm])

theorem queryMainForm_soundness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Soundness (F P)
      (queryMainFormMain tensors entries pairs dense values ht he hp hd hv hc)
      (fun _ _ => True) (fun i o _ => toE o =
        mainFormValue (mainFormAbs i.form) i.oracle.val (part i.part) i.index.val) := by
  circuit_proof_start [queryMainFormMain, queryForm, route]
  obtain ⟨hf, hr⟩ := h_holds
  have he := congrArg decode hf
  simp only [decode, element_read] at he
  have hpart : part (0 : F P) = OnBytes.Part.main := by simp [part]
  simp only [mainFormValue, mainFormAbs, routeSpec, hpart,
    eq_comm (a := OnBytes.Part.main)] at hr ⊢
  rw [he] at hr
  simpa only [Nat.add_assoc] using hr

theorem queryMainForm_completeness (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit.Completeness (F P)
      (queryMainFormMain tensors entries pairs dense values ht he hp hd hv hc)
      (fun i _ _ => queryFormSmall ⟨i.index, i.form.form⟩) (fun _ _ _ => True) := by
  circuit_proof_start [queryMainFormMain, queryForm, route]
  exact h_assumptions

def queryMainForm (tensors entries pairs dense values : Nat)
    (ht : tensors ≤ P) (he : entries ≤ P) (hp : pairs ≤ P)
    (hd : dense ≤ P) (hv : values ≤ P) (hc : dense ≤ 31) :
    GeneralFormalCircuit (F P) (QueryMainFormInput tensors entries pairs dense values) Ext where
  main := queryMainFormMain tensors entries pairs dense values ht he hp hd hv hc
  Assumptions _ _ := True
  Spec i o _ := toE o =
    mainFormValue (mainFormAbs i.form) i.oracle.val (part i.part) i.index.val
  ProverAssumptions i _ _ := queryFormSmall ⟨i.index, i.form.form⟩
  soundness := queryMainForm_soundness tensors entries pairs dense values ht he hp hd hv hc
  completeness := queryMainForm_completeness tensors entries pairs dense values ht he hp hd hv hc

abbrev QueryRowInput (w : RowSize) := RowQueryInput (RowCells w)

/-- Capacity conditions only; runtime bounds are circuit constraints. -/
structure RowCapacity (w : RowSize) : Prop where
  terms : w.terms ≤ P
  singles : w.singles ≤ P
  runs : w.runs ≤ P
  forms : w.forms ≤ P
  tensors : w.tensors ≤ P
  entries : w.entries ≤ P
  pairs : w.pairs ≤ P
  dense : w.dense ≤ P
  values : w.values ≤ P
  own : w.own ≤ P
  stretch : w.stretch ≤ P
  denseBits : w.dense ≤ 31

def rowCoefficientMain (w : RowSize) (hw : RowCapacity w)
    (i : Var (QueryRowInput w) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let ts ← Circuit.map i.row.terms fun t =>
    queryTerm w.pairs w.dense w.values hw.pairs hw.dense hw.values hw.denseBits
      ⟨i.oracle, i.part, i.index, t⟩
  let us ← Circuit.map i.row.singles fun u =>
    single ⟨i.oracle, i.part, i.index, u, ⟨0, 0, 0⟩⟩
  let rs ← Circuit.map i.row.runs fun r =>
    runContribution w.own w.stretch hw.own hw.stretch ⟨i.oracle, i.part, i.index, r⟩
  let fs ← Circuit.map i.row.forms fun f =>
    queryMainForm w.tensors w.entries w.pairs w.dense w.values hw.tensors hw.entries
      hw.pairs hw.dense hw.values hw.denseBits ⟨i.oracle, i.part, i.index, f⟩
  let tc ← clip w.terms hw.terms ⟨i.row.termCount, ts⟩
  let uc ← clip w.singles hw.singles ⟨i.row.singleCount, us⟩
  let rc ← clip w.runs hw.runs ⟨i.row.runCount, rs⟩
  let fc ← clip w.forms hw.forms ⟨i.row.formCount, fs⟩
  sum (w.terms + w.singles + w.runs + w.forms)
    (Vector.append (Vector.append (Vector.append tc uc) rc) fc)

def rowCoefficientLength (w : RowSize) : Nat :=
  w.terms * (queryTensorLength w.pairs w.dense w.values + 15) + w.singles * 15 +
    w.runs * (363 + (97 + (32 + (w.own * 2 + w.own * 3 + (w.own * 2 + 3) +
      (w.stretch * 2 + w.stretch * 3 + (w.stretch * 2 + 3) + 5))) + 12)) +
    w.forms * (queryFormLength w.tensors w.entries w.pairs w.dense w.values + 15) +
    (w.terms * 2 + w.terms * 3) + (w.singles * 2 + w.singles * 3) +
    (w.runs * 2 + w.runs * 3) + (w.forms * 2 + w.forms * 3) + 3

instance rowCoefficientElaborated (w : RowSize) (hw : RowCapacity w) :
    ElaboratedCircuit (F P) (QueryRowInput w) Ext (rowCoefficientMain w hw) := by
  elaborate_circuit_with {
    localLength _ := rowCoefficientLength w
    output _ offset :=
      ⟨var ⟨offset + (rowCoefficientLength w - 3)⟩,
       var ⟨offset + (rowCoefficientLength w - 3) + 1⟩,
       var ⟨offset + (rowCoefficientLength w - 3) + 1 + 1⟩⟩ }
    using (by
      refine ⟨?_, ?_, fun _ h => h⟩
      · intro i
        simp only [rowCoefficientLength, circuit_norm, Nat.add_assoc]
      · intro i offset
        simp only [rowCoefficientLength, circuit_norm, Nat.add_sub_cancel, Nat.add_assoc]
        refine ⟨?_, ?_, ?_⟩
        all_goals
          apply congrArg (fun n : Nat => (var ⟨n⟩ : Expression (F P)))
          omega)

theorem prefix_family_sum {α : Type} {n : Nat} (xs : Vector α n) (count : F P)
    (value : α → Cb.Gl.E) (computed clipped : Vector (Ext (F P)) n)
    (hc : ∀ k : Fin n, toE computed[k] = value xs[k])
    (hx : clipSpec ⟨count, computed⟩ clipped) :
    (clipped.toList.map toE).sum = ((xs.toList.take count.val).map value).sum := by
  have hv : clipped.toList.map toE = (List.finRange n).map fun k =>
      if k.val < count.val then value xs[k] else 0 := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      have hkn : k < n := by simpa using hk
      have hh := hx ⟨k, hkn⟩
      rw [hc ⟨k, hkn⟩] at hh
      simpa using hh
  rw [hv]
  have h := prefix_vector_sum count.val (xs.map value)
  simpa only [Fin.getElem_fin, Vector.getElem_map, Vector.toList_map, List.map_take] using h

theorem rowCoefficient_value (w : RowSize) (i : QueryRowInput w (F P))
    (ts tc : Vector (Ext (F P)) w.terms) (us uc : Vector (Ext (F P)) w.singles)
    (rs rc : Vector (Ext (F P)) w.runs) (fs fc : Vector (Ext (F P)) w.forms)
    (ht : ∀ k : Fin w.terms, toE ts[k] =
      termValue (termAbs i.row.terms[k]) i.oracle.val (part i.part) i.index.val)
    (hu : ∀ k : Fin w.singles, toE us[k] =
      singleValue (singleAbs i.row.singles[k]) i.oracle.val (part i.part) i.index.val)
    (hr : ∀ k : Fin w.runs, toE rs[k] =
      decode (runValue (runAbs i.row.runs[k]) i.oracle.val (part i.part) i.index.val))
    (hf : ∀ k : Fin w.forms, toE fs[k] =
      mainFormValue (mainFormAbs i.row.forms[k]) i.oracle.val (part i.part) i.index.val)
    (htc : clipSpec ⟨i.row.termCount, ts⟩ tc)
    (huc : clipSpec ⟨i.row.singleCount, us⟩ uc)
    (hrc : clipSpec ⟨i.row.runCount, rs⟩ rc)
    (hfc : clipSpec ⟨i.row.formCount, fs⟩ fc)
    (o : Ext (F P)) (ho : sumSpec (((tc ++ uc) ++ rc) ++ fc) o) :
    toE o = rowValue (rowAbs i.row) i.oracle.val (part i.part) i.index.val := by
  rw [ho]
  simp only [Vector.toList_append, List.map_append, List.sum_append]
  rw [prefix_family_sum i.row.terms _ (fun t => termValue (termAbs t)
      i.oracle.val (part i.part) i.index.val) _ _ ht htc,
    prefix_family_sum i.row.singles _ (fun u => singleValue (singleAbs u)
      i.oracle.val (part i.part) i.index.val) _ _ hu huc,
    prefix_family_sum i.row.runs _ (fun r => decode (runValue (runAbs r)
      i.oracle.val (part i.part) i.index.val)) _ _ hr hrc,
    prefix_family_sum i.row.forms _ (fun f => mainFormValue (mainFormAbs f)
      i.oracle.val (part i.part) i.index.val) _ _ hf hfc,
    rowValue_sums]
  simp only [rowAbs, List.toList_toArray, Array.toList_map, List.map_map,
    Function.comp_def]

def rowCoefficientSmall {w : RowSize} (i : QueryRowInput w (F P)) : Prop :=
  (∀ k : Fin w.terms, queryTensorSmall ⟨i.index, i.row.terms[k].tensor⟩) ∧
  (∀ k : Fin w.runs, runContributionSmall ⟨i.oracle, i.part, i.index, i.row.runs[k]⟩) ∧
  (∀ k : Fin w.forms, queryFormSmall ⟨i.index, i.row.forms[k].form⟩)

theorem rowCoefficient_soundness (w : RowSize) (hw : RowCapacity w) :
    GeneralFormalCircuit.Soundness (F P) (rowCoefficientMain w hw)
      (fun _ _ => True) (fun i o _ =>
        toE o = rowValue (rowAbs i.row) i.oracle.val (part i.part) i.index.val) := by
  circuit_proof_start [rowCoefficientMain, queryTerm, single, runContribution,
    queryMainForm, clip, sum]
  obtain ⟨horacle, hpart, hindex, hkind, htcnt, hucnt, hrcnt, hfcnt,
    hterms, hunits, hruns, hforms⟩ := h_input
  obtain ⟨hts, hus, hrs, hfs, htc, huc, hrc, hfc, hsum⟩ := h_holds
  simp only [eval_vector] at htc huc hrc hfc hsum
  have hevalAppend {a b : Nat} (xs : Vector (Ext (Expression (F P))) a)
      (ys : Vector (Ext (Expression (F P))) b) :
      Vector.map (eval env) (Vector.append xs ys) =
        Vector.append (Vector.map (eval env) xs) (Vector.map (eval env) ys) :=
    Vector.map_append
  simp only [hevalAppend] at hsum
  let row : RowCells w (F P) := ⟨input_row_kind, input_row_termCount, input_row_singleCount,
    input_row_runCount, input_row_formCount, input_row_terms, input_row_singles,
    input_row_runs, input_row_forms⟩
  simp only [rowCoefficientLength, Nat.add_sub_cancel, Nat.add_assoc] at htc huc hrc hfc hsum ⊢
  refine rowCoefficient_value w ⟨input_oracle, input_part, input_index, row⟩
    _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ htc huc hrc hfc _ hsum
  · intro k
    have hread := getElem_eval_vector env input_var_row_terms k.val k.isLt
    rw [hterms] at hread
    simpa only [row, Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval,
      Nat.add_assoc] using hts k
  · intro k
    have hread := getElem_eval_vector env input_var_row_singles k.val k.isLt
    rw [hunits] at hread
    have h := singleSpec_value _ _ (hus k)
    change _ = (0 : Cb.Gl.E) + _ at h
    rw [zero_add] at h
    simpa only [row, singleValue, singleAbs, Fin.getElem_fin, ← hread, eval_vector,
      Vector.getElem_map, Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval,
      ext_eval, Expression.eval, toE, val_eq_iff, zero_add, decode, element_read,
      Nat.add_assoc] using h
  · intro k
    have hread := getElem_eval_vector env input_var_row_runs k.val k.isLt
    rw [hruns] at hread
    have h := congrArg decode (hrs k)
    simp only [decode, element_read] at h
    simpa only [row, Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval,
      Nat.add_assoc] using h
  · intro k
    have hread := getElem_eval_vector env input_var_row_forms k.val k.isLt
    rw [hforms] at hread
    simpa only [row, Fin.getElem_fin, ← hread, eval_vector, Vector.getElem_map,
      Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, ext_eval, Expression.eval,
      Nat.add_assoc] using hfs k

theorem rowCoefficient_completeness (w : RowSize) (hw : RowCapacity w) :
    GeneralFormalCircuit.Completeness (F P) (rowCoefficientMain w hw)
      (fun i _ _ => rowCoefficientSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [rowCoefficientMain, queryTerm, single, runContribution,
    queryMainForm, clip, sum]
  obtain ⟨horacle, hpart, hindex, hkind, htcnt, hucnt, hrcnt, hfcnt,
    hterms, hunits, hruns, hforms⟩ := h_input
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hread := getElem_eval_vector env input_var_row_terms k.val k.isLt
    rw [hterms] at hread
    simpa only [rowCoefficientSmall, Fin.getElem_fin, ← hread,
      ProvableStruct.eval_eq_eval] using h_assumptions.1 k
  · intro k
    have hread := getElem_eval_vector env input_var_row_runs k.val k.isLt
    rw [hruns] at hread
    simpa only [rowCoefficientSmall, Fin.getElem_fin, ← hread,
      ProvableStruct.eval_eq_eval] using h_assumptions.2.1 k
  · intro k
    have hread := getElem_eval_vector env input_var_row_forms k.val k.isLt
    rw [hforms] at hread
    simpa only [rowCoefficientSmall, Fin.getElem_fin, ← hread,
      ProvableStruct.eval_eq_eval] using h_assumptions.2.2 k

def rowCoefficient (w : RowSize) (hw : RowCapacity w) :
    GeneralFormalCircuit (F P) (QueryRowInput w) Ext where
  main := rowCoefficientMain w hw
  Assumptions _ _ := True
  Spec i o _ := toE o = rowValue (rowAbs i.row) i.oracle.val (part i.part) i.index.val
  ProverAssumptions i _ _ := rowCoefficientSmall i
  soundness := rowCoefficient_soundness w hw
  completeness := rowCoefficient_completeness w hw

end FlashVerify.Lane.Prox.Record
