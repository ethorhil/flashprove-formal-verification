import FlashVerify.Lane.Prox.RecordTermShape
import FlashVerify.Lane.Prox.RecordRunFormShape
import FlashVerify.Lane.Prox.RecordGatedScan

namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure RowShapeCapacity (r : RowSize) : Prop where
  pairs : r.pairs < 2 ^ 32
  dense : r.dense ≤ 31
  values : r.values < 2 ^ 32 - 1
  own : r.own < 2 ^ 32
  stretch : r.stretch < 2 ^ 32 - 1

abbrev RowShapeState (w : RowContextSize) := ProvablePair (RowContextCells w) (RowGroupCells w.members)
abbrev GroupRowInput (w : RowContextSize) (r : RowSize) := ProvablePair (RowShapeState w) (RowCells r)

def rowTagsMain (i : Var (ProvablePair field field) (F P)) : Circuit (F P) Unit := do
  let running ← Gadgets.IsZeroField.circuit (i.1 - 1)
  running === 0
  let sample ← Gadgets.IsZeroField.circuit (i.2 - 1)
  sample === 0

instance rowTagsElaborated :
    ElaboratedCircuit (F P) (ProvablePair field field) unit rowTagsMain := by elaborate_circuit

theorem rowTags_soundness :
    GeneralFormalCircuit.Soundness (Input := ProvablePair field field) (Output := unit) (F P)
      rowTagsMain (fun _ _ => True) (fun i _ _ => i.1 ≠ 1 ∧ i.2 ≠ 1) := by
  circuit_proof_start [rowTagsMain, Gadgets.IsZeroField.circuit]
  have hi1 := congrArg Prod.fst h_input
  have hi2 := congrArg Prod.snd h_input
  dsimp only at hi1 hi2
  try simp only [hi1, hi2] at h_holds
  obtain ⟨ha, haz, hb, hbz⟩ := h_holds
  simp only [sub_eq_zero] at ha hb
  constructor
  · intro h; simp [h, haz] at ha
  · intro h; simp [h, hbz] at hb

theorem rowTags_completeness :
    GeneralFormalCircuit.Completeness (Input := ProvablePair field field) (Output := unit) (F P)
      rowTagsMain (fun i _ _ => i.1 ≠ 1 ∧ i.2 ≠ 1) (fun _ _ _ => True) := by
  circuit_proof_start [rowTagsMain, Gadgets.IsZeroField.circuit]
  have hi1 := congrArg Prod.fst h_input
  have hi2 := congrArg Prod.snd h_input
  dsimp only at hi1 hi2
  try simp only [hi1, hi2] at h_env
  simp only [sub_eq_zero] at h_env
  exact ⟨by simpa [h_assumptions.1] using h_env.1, by simpa [h_assumptions.2] using h_env.2⟩

def rowTags : GeneralFormalCircuit (F P) (ProvablePair field field) unit where
  main := rowTagsMain
  Spec i _ _ := i.1 ≠ 1 ∧ i.2 ≠ 1
  ProverAssumptions i _ _ := i.1 ≠ 1 ∧ i.2 ≠ 1
  soundness := rowTags_soundness
  completeness := rowTags_completeness

def rowTagsView {w : RowContextSize} {r : RowSize} {F : Type} (i : GroupRowInput w r F) : F × F :=
  (i.1.2.inRun, i.2.kind)

theorem rowTagsView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GroupRowInput w r (Expression (F P))) :
    eval env (rowTagsView i) = rowTagsView (eval env i) := by
  rcases i with ⟨⟨c, g⟩, row⟩
  cases g
  cases row
  simp only [rowTagsView, circuit_norm]

def packTerm {w : RowContextSize} {r : RowSize} {F : Type}
    (en : F) (s : RowShapeState w F) (t : TermCells r.pairs r.dense r.values F) :
    TermShapeInput w r.pairs r.dense r.values F := ⟨en, s.1, s.2, t⟩
def packSingle {w : RowContextSize} {F : Type}
    (en : F) (s : RowShapeState w F) (t : SingleCells F) : SingleShapeInput w F := ⟨en, s.1, s.2, t⟩
def packRun {w : RowContextSize} {r : RowSize} {F : Type}
    (en : F) (s : RowShapeState w F) (t : RunCells r.own r.stretch F) :
    RunShapeInput w r.own r.stretch F := ⟨en, s.1, s.2, t⟩
def packMainForm {w : RowContextSize} {r : RowSize} {F : Type}
    (en : F) (s : RowShapeState w F) (t : MainFormCells r.tensors r.entries r.pairs r.dense r.values F) :
    MainFormShapeInput w r.tensors r.entries r.pairs r.dense r.values F := ⟨en, s.1, s.2, t⟩

theorem packTerm_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (en : Expression (F P)) (s : RowShapeState w (Expression (F P)))
    (t : TermCells r.pairs r.dense r.values (Expression (F P))) :
    eval env (packTerm (r := r) en s t) = packTerm (r := r) (env en) (eval env s) (eval env t) := by
  cases s
  simp only [packTerm, circuit_norm]
theorem packSingle_eval {w : RowContextSize} (env : Environment (F P))
    (en : Expression (F P)) (s : RowShapeState w (Expression (F P))) (t : SingleCells (Expression (F P))) :
    eval env (packSingle en s t) = packSingle (env en) (eval env s) (eval env t) := by
  cases s
  simp only [packSingle, circuit_norm]
theorem packRun_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (en : Expression (F P)) (s : RowShapeState w (Expression (F P)))
    (t : RunCells r.own r.stretch (Expression (F P))) :
    eval env (packRun (r := r) en s t) = packRun (r := r) (env en) (eval env s) (eval env t) := by
  cases s
  simp only [packRun, circuit_norm]
theorem packMainForm_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (en : Expression (F P)) (s : RowShapeState w (Expression (F P)))
    (t : MainFormCells r.tensors r.entries r.pairs r.dense r.values (Expression (F P))) :
    eval env (packMainForm (r := r) en s t) = packMainForm (r := r) (env en) (eval env s) (eval env t) := by
  cases s
  simp only [packMainForm, circuit_norm]

def rowTermView {w : RowContextSize} {r : RowSize} {F : Type} (i : GroupRowInput w r F) :
    GatedScanInput r.terms (RowShapeState w) (TermCells r.pairs r.dense r.values) F :=
  ⟨i.2.termCount, i.1, i.2.terms⟩
def rowSingleView {w : RowContextSize} {r : RowSize} {F : Type} (i : GroupRowInput w r F) :
    GatedScanInput r.singles (RowShapeState w) SingleCells F := ⟨i.2.singleCount, i.1, i.2.singles⟩
def rowRunView {w : RowContextSize} {r : RowSize} {F : Type} (i : GroupRowInput w r F) :
    GatedScanInput r.runs (RowShapeState w) (RunCells r.own r.stretch) F := ⟨i.2.runCount, i.1, i.2.runs⟩
def rowMainFormView {w : RowContextSize} {r : RowSize} {F : Type} (i : GroupRowInput w r F) :
    GatedScanInput r.forms (RowShapeState w)
      (MainFormCells r.tensors r.entries r.pairs r.dense r.values) F := ⟨i.2.formCount, i.1, i.2.forms⟩

theorem rowTermView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GroupRowInput w r (Expression (F P))) : eval env (rowTermView i) = rowTermView (eval env i) := by
  rcases i with ⟨⟨c, g⟩, row⟩; cases row
  simp only [rowTermView, circuit_norm, gatedScanInput_eval]
theorem rowSingleView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GroupRowInput w r (Expression (F P))) : eval env (rowSingleView i) = rowSingleView (eval env i) := by
  rcases i with ⟨⟨c, g⟩, row⟩; cases row
  simp only [rowSingleView, circuit_norm, gatedScanInput_eval]
theorem rowRunView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GroupRowInput w r (Expression (F P))) : eval env (rowRunView i) = rowRunView (eval env i) := by
  rcases i with ⟨⟨c, g⟩, row⟩; cases row
  simp only [rowRunView, circuit_norm, gatedScanInput_eval]
theorem rowMainFormView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GroupRowInput w r (Expression (F P))) : eval env (rowMainFormView i) = rowMainFormView (eval env i) := by
  rcases i with ⟨⟨c, g⟩, row⟩; cases row
  simp only [rowMainFormView, circuit_norm, gatedScanInput_eval]

structure RowShapeConfig (w : RowContextSize) (r : RowSize) : Prop where
  baseCodes : w.baseCodes ≤ P
  maskCodes : w.maskCodes ≤ P
  oracles : w.oracles ≤ P
  members : w.members ≤ P
  row : RowCapacity r
  shape : RowShapeCapacity r

@[implicit_reducible] def termShapeConstant (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    Circuit.ConstantLength (fun i : Var (TermShapeInput w r.pairs r.dense r.values) (F P) =>
      termShape w r.pairs r.dense r.values q.baseCodes q.maskCodes q.oracles q.members
        q.shape.pairs q.shape.dense q.shape.values i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [termShape, circuit_norm]

@[implicit_reducible] def singleShapeConstant (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    Circuit.ConstantLength (fun i : Var (SingleShapeInput w) (F P) =>
      singleShape w q.baseCodes q.maskCodes q.oracles q.members i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [singleShape, circuit_norm]

@[implicit_reducible] def runShapeConstant (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    Circuit.ConstantLength (fun i : Var (RunShapeInput w r.own r.stretch) (F P) =>
      runShape w r.own r.stretch q.baseCodes q.maskCodes q.oracles q.members q.shape.own q.shape.stretch i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [runShape, runShapeChecked, withResult, runShapeA, runShapeB, discard, project, runBounds,
    placeFits, circuit_norm]

@[implicit_reducible] def mainFormShapeConstant (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    Circuit.ConstantLength (fun i : Var
      (MainFormShapeInput w r.tensors r.entries r.pairs r.dense r.values) (F P) =>
      mainFormShape w r.tensors r.entries r.pairs r.dense r.values q.baseCodes q.maskCodes
        q.oracles q.members q.row.tensors q.row.entries q.shape.pairs q.shape.dense q.shape.values i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [mainFormShape, mainFormShapeChecked, withResult, mainFormShapeA, mainFormShapeB,
    project, placeFits, formShape, circuit_norm]

def rowTermChecks (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit := by
  let C := termShape w r.pairs r.dense r.values q.baseCodes q.maskCodes q.oracles q.members
    q.shape.pairs q.shape.dense q.shape.values
  letI := termShapeConstant w r q
  let scan := gatedScan C (packTerm (w := w) (r := r)) (packTerm (w := w) (r := r))
    packTerm_eval (fun _ _ => trivial) r.terms q.row.terms
  exact project scan rowTermView rowTermView rowTermView_eval (fun _ _ => trivial)

def rowSingleChecks (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit := by
  let C := singleShape w q.baseCodes q.maskCodes q.oracles q.members
  letI := singleShapeConstant w r q
  let scan := gatedScan C (packSingle (w := w)) (packSingle (w := w))
    packSingle_eval (fun _ _ => trivial) r.singles q.row.singles
  exact project scan rowSingleView rowSingleView rowSingleView_eval (fun _ _ => trivial)

def rowRunChecks (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit := by
  let C := runShape w r.own r.stretch q.baseCodes q.maskCodes q.oracles q.members q.shape.own q.shape.stretch
  letI := runShapeConstant w r q
  let scan := gatedScan C (packRun (w := w) (r := r)) (packRun (w := w) (r := r))
    packRun_eval (fun _ _ => trivial) r.runs q.row.runs
  exact project scan rowRunView rowRunView rowRunView_eval (fun _ _ => trivial)

def rowMainFormChecks (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit := by
  let C := mainFormShape w r.tensors r.entries r.pairs r.dense r.values q.baseCodes q.maskCodes
    q.oracles q.members q.row.tensors q.row.entries q.shape.pairs q.shape.dense q.shape.values
  letI := mainFormShapeConstant w r q
  let scan := gatedScan C (packMainForm (w := w) (r := r)) (packMainForm (w := w) (r := r))
    packMainForm_eval (fun _ _ => trivial) r.forms q.row.forms
  exact project scan rowMainFormView rowMainFormView rowMainFormView_eval (fun _ _ => trivial)

def rowShapeChecked (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit :=
  both (project rowTags rowTagsView rowTagsView rowTagsView_eval (fun _ _ => trivial))
    (both (rowTermChecks w r q)
      (both (rowSingleChecks w r q)
        (both (rowRunChecks w r q) (rowMainFormChecks w r q) (fun _ _ => trivial) (fun _ _ => trivial))
        (fun _ _ => trivial) (fun _ _ => trivial))
      (fun _ _ => trivial) (fun _ _ => trivial))
    (fun _ _ => trivial) (fun _ _ => trivial)

def rowShapeSpec {w : RowContextSize} {r : RowSize} (i : GroupRowInput w r (F P)) : Prop :=
  (rowGroupAbs i.1.2).inRun = false ∧ ((rowAbs i.2).kind != .sample) = true ∧
  ((rowAbs i.2).terms.all fun t => Own.tensorInOrder t.v &&
    Own.placeFits (rowStatementAbs i.1.1) (rowGroupAbs i.1.2) t.oracle t.part t.v.vars 0) = true ∧
  ((rowAbs i.2).units.all fun u => Own.placeFits (rowStatementAbs i.1.1) (rowGroupAbs i.1.2)
    u.oracle u.part ((rowStatementAbs i.1.1).tableBits u.oracle u.part) u.index) = true ∧
  ((rowAbs i.2).runs.all fun a => Own.coeffsInside a.coeffs && decide (0 < a.coeffs.size) &&
    decide (1 ≤ a.step) && Own.placeFits (rowStatementAbs i.1.1) (rowGroupAbs i.1.2)
      a.oracle a.part ((rowStatementAbs i.1.1).tableBits a.oracle a.part)
      (a.first + a.step * (a.coeffs.size - 1))) = true ∧
  ((rowAbs i.2).forms.all fun f => Own.placeFits (rowStatementAbs i.1.1) (rowGroupAbs i.1.2)
    f.oracle .main ((rowStatementAbs i.1.1).tableBits f.oracle .main) 0 &&
    Own.formFits f.c ((rowStatementAbs i.1.1).tableBits f.oracle .main)) = true

theorem rowShape_of_spec (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (i : GroupRowInput w r (F P)) (data : ProverData (F P))
    (h : (rowShapeChecked w r q).Spec i () data) : rowShapeSpec i := by
  obtain ⟨htags, ht, hs, hr, hf⟩ := h
  change i.1.2.inRun ≠ 1 ∧ i.2.kind ≠ 1 at htags
  change ∀ k : Fin r.terms, k.val < i.2.termCount.val →
    termShapeSpec (packTerm (r := r) 1 i.1 i.2.terms[k]) at ht
  change ∀ k : Fin r.singles, k.val < i.2.singleCount.val →
    singleShapeSpec (packSingle 1 i.1 i.2.singles[k]) at hs
  change ∀ k : Fin r.runs, k.val < i.2.runCount.val →
    runShapeSpec (packRun (r := r) 1 i.1 i.2.runs[k]) at hr
  change ∀ k : Fin r.forms, k.val < i.2.formCount.val →
    mainFormShapeSpec (packMainForm (r := r) 1 i.1 i.2.forms[k]) at hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rowGroupAbs, htags.1]
  · by_cases hgen : i.2.kind = 2
    · have h21 : (2 : F P) ≠ 1 := by simpa only [hgen] using htags.2
      simp [rowAbs, htags.2, hgen, h21]
    · simp [rowAbs, htags.2, hgen]
  · simp only [rowAbs, ← Array.all_toList, Array.toList_map, List.toList_toArray, List.all_map]
    apply (vector_prefix_all _ _ _).mpr
    intro k hk
    simpa only [termAbs] using ht k hk rfl
  · simp only [rowAbs, ← Array.all_toList, Array.toList_map, List.toList_toArray, List.all_map]
    apply (vector_prefix_all _ _ _).mpr
    intro k hk
    simpa only [singleAbs] using hs k hk rfl
  · simp only [rowAbs, ← Array.all_toList, Array.toList_map, List.toList_toArray, List.all_map]
    apply (vector_prefix_all _ _ _).mpr
    intro k hk
    simpa only [runAbs] using hr k hk rfl
  · simp only [rowAbs, ← Array.all_toList, Array.toList_map, List.toList_toArray, List.all_map]
    apply (vector_prefix_all _ _ _).mpr
    intro k hk
    simpa only [mainFormAbs] using hf k hk rfl

def rowShape (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) :
    GeneralFormalCircuit (F P) (GroupRowInput w r) unit where
  main := (rowShapeChecked w r q).main
  elaborated := (rowShapeChecked w r q).elaborated
  channelsWithRequirements := (rowShapeChecked w r q).channelsWithRequirements
  requirementsChannelsLawful := (rowShapeChecked w r q).requirementsChannelsLawful
  Spec i _ _ := rowShapeSpec i
  ProverAssumptions := (rowShapeChecked w r q).ProverAssumptions
  soundness := by
    intro offset env vars input hi ha hh
    have h := (rowShapeChecked w r q).soundness offset env vars input hi trivial hh
    exact ⟨rowShape_of_spec w r q input env.data h.1, h.2⟩
  completeness := (rowShapeChecked w r q).completeness

end FlashVerify.Lane.Prox.Record
