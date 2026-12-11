import FlashVerify.Lane.Prox.RecordRowPad
import FlashVerify.Lane.Prox.RecordDensePair
import FlashVerify.Lane.Prox.RecordLock

/-! A specialization of the row-shape checker to a fixed metadata layout.
Only metadata is fixed: scalar, pair factors, dense values, single and run
coefficients remain input cells. Dense-variable pairs are checked separately.
The layout is checked by constraints, never by a soundness hypothesis. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def zeroCells {F : Type} [Zero F] : Ext F := ⟨0, 0, 0⟩
def onePairCells {F : Type} [Zero F] [One F] : Pair F := ⟨⟨1, 0, 0⟩, ⟨1, 0, 0⟩⟩

def tensorShapeCells {p d v : Nat} {F : Type} [Zero F] [One F]
    (t : TensorCells p d v F) : TensorCells p d v F :=
  { t with
    scalar := zeroCells
    factors := Vector.replicate p onePairCells
    data := Vector.replicate v zeroCells }

def entryShapeCells {F : Type} [Zero F] (i : EntryCells F) : EntryCells F :=
  { i with coeff := zeroCells }

def formShapeCells {t e p d v : Nat} {F : Type} [Zero F] [One F]
    (f : FormCells t e p d v F) : FormCells t e p d v F :=
  { f with terms := f.terms.map tensorShapeCells, singles := f.singles.map entryShapeCells }

def termShapeCells {p d v : Nat} {F : Type} [Zero F] [One F]
    (t : TermCells p d v F) : TermCells p d v F := { t with tensor := tensorShapeCells t.tensor }

def singleShapeCells {F : Type} [Zero F] (s : SingleCells F) : SingleCells F :=
  { s with coeff := zeroCells }

def runShapeCells {o s : Nat} {F : Type} [Zero F]
    (r : RunCells o s F) : RunCells o s F :=
  { r with ownData := Vector.replicate o zeroCells, stretchData := Vector.replicate s 0 }

def mainFormShapeCells {t e p d v : Nat} {F : Type} [Zero F] [One F]
    (f : MainFormCells t e p d v F) : MainFormCells t e p d v F :=
  { f with form := formShapeCells f.form }

def rowShapeCells {w : RowSize} {F : Type} [Zero F] [One F]
    (r : RowCells w F) : RowCells w F :=
  { r with
    terms := r.terms.map termShapeCells
    singles := r.singles.map singleShapeCells
    runs := r.runs.map runShapeCells, forms := r.forms.map mainFormShapeCells }

def shapeInput {w : RowContextSize} {r : RowSize} {F : Type} [Zero F] [One F]
    (i : RowInput w r F) : RowInput w r F := (i.1, rowShapeCells i.2)

theorem zeroCells_eval (env : Environment (F P)) :
    ProvableStruct.eval env (zeroCells : Ext (Expression (F P))) = (zeroCells : Ext (F P)) := by
  rw [ext_eval]
  rfl

theorem onePairCells_eval (env : Environment (F P)) :
    ProvableStruct.eval env (onePairCells : Pair (Expression (F P))) = (onePairCells : Pair (F P)) := by
  apply pair_cells_eq
  · simp [onePairCells, pair_eval_a, zeroCells, ext_eval, circuit_norm]
  · simp [onePairCells, pair_eval_b, zeroCells, ext_eval, circuit_norm]

theorem tensorShapeCells_eval {p d v : Nat} (env : Environment (F P))
    (t : TensorCells p d v (Expression (F P))) :
    ProvableStruct.eval env (tensorShapeCells t) = tensorShapeCells (ProvableStruct.eval env t) := by
  cases t
  simp only [tensorShapeCells, circuit_norm, eval_vector, Vector.map_replicate,
    zeroCells_eval, onePairCells_eval]

theorem entryShapeCells_eval (env : Environment (F P)) (i : EntryCells (Expression (F P))) :
    ProvableStruct.eval env (entryShapeCells i) = entryShapeCells (ProvableStruct.eval env i) := by
  cases i
  simp only [entryShapeCells, circuit_norm, zeroCells_eval]

theorem formShapeCells_eval {t e p d v : Nat} (env : Environment (F P))
    (f : FormCells t e p d v (Expression (F P))) :
    ProvableStruct.eval env (formShapeCells f) = formShapeCells (ProvableStruct.eval env f) := by
  cases f
  simp only [formShapeCells, circuit_norm, eval_vector, Vector.map_map,
    Function.comp_def, tensorShapeCells_eval, entryShapeCells_eval]

theorem termShapeCells_eval {p d v : Nat} (env : Environment (F P))
    (t : TermCells p d v (Expression (F P))) :
    ProvableStruct.eval env (termShapeCells t) = termShapeCells (ProvableStruct.eval env t) := by
  cases t
  simp only [termShapeCells, circuit_norm, tensorShapeCells_eval]

theorem singleShapeCells_eval (env : Environment (F P)) (i : SingleCells (Expression (F P))) :
    ProvableStruct.eval env (singleShapeCells i) = singleShapeCells (ProvableStruct.eval env i) := by
  cases i
  simp only [singleShapeCells, circuit_norm, zeroCells_eval]

theorem runShapeCells_eval {o s : Nat} (env : Environment (F P))
    (r : RunCells o s (Expression (F P))) :
    ProvableStruct.eval env (runShapeCells r) = runShapeCells (ProvableStruct.eval env r) := by
  cases r
  simp only [runShapeCells, circuit_norm, eval_vector, Vector.map_replicate, zeroCells_eval]

theorem mainFormShapeCells_eval {t e p d v : Nat} (env : Environment (F P))
    (f : MainFormCells t e p d v (Expression (F P))) :
    ProvableStruct.eval env (mainFormShapeCells f) = mainFormShapeCells (ProvableStruct.eval env f) := by
  cases f
  simp only [mainFormShapeCells, circuit_norm, formShapeCells_eval]

theorem rowShapeCells_eval {w : RowSize} (env : Environment (F P))
    (r : RowCells w (Expression (F P))) :
    ProvableStruct.eval env (rowShapeCells r) = rowShapeCells (ProvableStruct.eval env r) := by
  cases r
  simp only [rowShapeCells, circuit_norm, eval_vector, Vector.map_map,
    Function.comp_def, termShapeCells_eval, singleShapeCells_eval,
    runShapeCells_eval, mainFormShapeCells_eval]

theorem rowInput_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : RowInput w r (Expression (F P))) :
    eval env i = (ProvableStruct.eval env i.1, ProvableStruct.eval env i.2) := by
  exact struct_pair_eval env i.1 i.2

theorem shapeInput_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : RowInput w r (Expression (F P))) :
    eval env (shapeInput i) = shapeInput (eval env i) := by
  change eval env ((i.1, rowShapeCells i.2) : RowInput w r (Expression (F P))) =
    ((eval env i).1, rowShapeCells (eval env i).2)
  rw [rowInput_eval env (i.1, rowShapeCells i.2), rowInput_eval env i]
  exact congrArg (fun row => (ProvableStruct.eval env i.1, row)) (rowShapeCells_eval env i.2)

def tensorPairsGood {p d v : Nat} (t : TensorCells p d v (F P)) : Prop :=
  ∀ k : Fin d, k.val < t.denseCount.val → ∃ h : t.denseVars[k].val < p,
    t.denseVars[k].val < t.pairCount.val ∧ t.factors[t.denseVars[k].val] = pairOnes

def formPairsGood {t e p d v : Nat} (f : FormCells t e p d v (F P)) : Prop :=
  ∀ k : Fin t, k.val < f.tensorCount.val → tensorPairsGood f.terms[k]

def rowPairsGood {w : RowSize} (r : RowCells w (F P)) : Prop :=
  (∀ k : Fin w.terms, k.val < r.termCount.val → tensorPairsGood r.terms[k].tensor) ∧
  (∀ k : Fin w.forms, k.val < r.formCount.val → formPairsGood r.forms[k].form)

theorem list_all_congr_mem {A : Type} (l : List A) (p q : A → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem tensorShapeCells_vars {p d v : Nat} (t : TensorCells p d v (F P)) :
    (tensorAbs (tensorShapeCells t)).vars = (tensorAbs t).vars := by
  simp [OnBytes.Tensor.vars, tensorAbs, tensorShapeCells]

theorem tensorPair_prefix {p d v : Nat} (t : TensorCells p d v (F P))
    (hg : tensorPairsGood t) :
    (tensorAbs t).denseVars.all (fun k =>
      (tensorAbs t).pairs[k]? == some (OnBytes.oneE, OnBytes.oneE)) = true := by
  rw [List.all_eq_true]
  intro k hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
  have hj' : j < d := by
    have : j < min t.denseCount.val d := by simpa using hj
    omega
  have hjc : j < t.denseCount.val := by
    have : j < min t.denseCount.val d := by simpa using hj
    omega
  rw [List.getElem_take, Vector.getElem_toList] at hxj
  subst x
  obtain ⟨hn, hc, hp⟩ := hg ⟨j, hj'⟩ hjc
  simp only [Fin.getElem_fin] at hn hc hp
  simp only [tensorAbs, List.getElem?_map, List.getElem?_take, hc, ↓reduceIte,
    Vector.getElem?_toList, Vector.getElem?_eq_getElem hn, Option.map_some, hp]
  rfl

theorem tensorShapeCells_order {p d v : Nat} (t : TensorCells p d v (F P))
    (hg : tensorPairsGood t) :
    Own.tensorInOrder (tensorAbs t) = Own.tensorInOrder (tensorAbs (tensorShapeCells t)) := by
  have ha := tensorPair_prefix t hg
  have hb : tensorPairsGood (tensorShapeCells t) := by
    intro k hk
    obtain ⟨hn, hc, _⟩ := hg k hk
    exact ⟨hn, hc, by simp [tensorShapeCells, onePairCells, pairOnes]⟩
  have hb' := tensorPair_prefix (tensorShapeCells t) hb
  simp only [Own.tensorInOrder, ha, hb', Bool.and_true]
  simp [tensorAbs, tensorShapeCells]

theorem formShapeCells_fits {t e p d v : Nat} (f : FormCells t e p d v (F P))
    (hg : formPairsGood f) (vars : Nat) :
    Own.formFits (formAbs f) vars = Own.formFits (formAbs (formShapeCells f)) vars := by
  unfold Own.formFits formAbs formShapeCells
  simp only [← List.map_take, Vector.toList_map, List.map_map, List.all_map,
    Function.comp_def, entryShapeCells]
  congr 1
  apply list_all_congr_mem
  intro x hx
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
  have hmin : j < min f.tensorCount.val t := by simpa using hj
  have hcap : j < t := by omega
  have hcnt : j < f.tensorCount.val := by omega
  rw [List.getElem_take, Vector.getElem_toList] at hxj
  subst x
  have hpairs : tensorPairsGood f.terms[j] := by
    simpa only [Fin.getElem_fin] using hg ⟨j, hcap⟩ hcnt
  have hvars : (tensorAbs (tensorShapeCells f.terms[j])).pairs.length =
      (tensorAbs f.terms[j]).pairs.length := tensorShapeCells_vars _
  rw [hvars, ← tensorShapeCells_order _ hpairs]

theorem runShapeCells_size {o s : Nat} (r : RunCells o s (F P)) :
    (runAbs (runShapeCells r)).coeffs.size = (runAbs r).coeffs.size := by
  by_cases h : r.isStretch = 1 <;>
    simp [runAbs, runShapeCells, OnBytes.Coeffs.size, h]

theorem runShapeCells_inside {o s : Nat} (r : RunCells o s (F P)) :
    Own.coeffsInside (runAbs (runShapeCells r)).coeffs = Own.coeffsInside (runAbs r).coeffs := by
  by_cases h : r.isStretch = 1 <;>
    simp [runAbs, runShapeCells, Own.coeffsInside, h]

/-- Exactly the seven shape clauses; the eighth is always checked by rowMember. -/
def rowShapeTest (S : OnBytes.Statement) (g : Nat) (r : OnBytes.Row) : Bool :=
  Ground.ok ((Ground.rowL S g r).take 7)

theorem rowShapeTest_iff (S : OnBytes.Statement) (g : Nat) (r : OnBytes.Row) :
    rowShapeTest S g r = true ↔
    ∃ G : OnBytes.Group, S.groups[g]? = some G ∧ G.inRun = false ∧
      (r.kind != .sample) = true ∧
      (r.terms.all fun t => Own.tensorInOrder t.v && Own.placeFits S G t.oracle t.part t.v.vars 0) = true ∧
      (r.units.all fun u => Own.placeFits S G u.oracle u.part (S.tableBits u.oracle u.part) u.index) = true ∧
      (r.runs.all fun w => Own.coeffsInside w.coeffs && decide (0 < w.coeffs.size) &&
        decide (1 ≤ w.step) && Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
          (w.first + w.step * (w.coeffs.size - 1))) = true ∧
      (r.forms.all fun f => Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 &&
        Own.formFits f.c (S.tableBits f.oracle .main)) = true := by
  cases h : S.groups[g]? with
  | none => simp [rowShapeTest, Ground.ok, Ground.rowL, Ground.has, h]
  | some G => simp [rowShapeTest, Ground.ok, Ground.rowL, Ground.has, h]

theorem rowShapeCells_test {w : RowSize} (S : OnBytes.Statement) (g : Nat)
    (r : RowCells w (F P)) (hg : rowPairsGood r) :
    rowShapeTest S g (rowAbs r) = rowShapeTest S g (rowAbs (rowShapeCells r)) := by
  cases hgroup : S.groups[g]? with
  | none => simp [rowShapeTest, Ground.ok, Ground.rowL, Ground.has, hgroup]
  | some G =>
    have ht : (rowAbs r).terms.all (fun t => Own.tensorInOrder t.v &&
        Own.placeFits S G t.oracle t.part t.v.vars 0) =
        (rowAbs (rowShapeCells r)).terms.all (fun t => Own.tensorInOrder t.v &&
        Own.placeFits S G t.oracle t.part t.v.vars 0) := by
      simp only [rowAbs, rowShapeCells, ← Array.all_toList, Array.toList_map,
        List.toList_toArray, Vector.toList_map, ← List.map_take, List.map_map,
        List.all_map, Function.comp_def]
      apply list_all_congr_mem
      intro x hx
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
      have hm : j < min r.termCount.val w.terms := by simpa using hj
      have hc : j < w.terms := by omega
      rw [List.getElem_take, Vector.getElem_toList] at hxj
      subst x
      simp only [termAbs, termShapeCells, tensorShapeCells_vars]
      have hcnt : j < r.termCount.val := by omega
      have hpairs : tensorPairsGood r.terms[j].tensor := by
        simpa only [Fin.getElem_fin] using hg.1 ⟨j, hc⟩ hcnt
      rw [tensorShapeCells_order _ hpairs]
    have hu : (rowAbs r).units.all (fun u => Own.placeFits S G u.oracle u.part
        (S.tableBits u.oracle u.part) u.index) =
        (rowAbs (rowShapeCells r)).units.all (fun u => Own.placeFits S G u.oracle u.part
        (S.tableBits u.oracle u.part) u.index) := by
      simp only [rowAbs, rowShapeCells, ← Array.all_toList, Array.toList_map,
        List.toList_toArray, Vector.toList_map, ← List.map_take, List.map_map,
        List.all_map, Function.comp_def, singleAbs, singleShapeCells]
    have hr : (rowAbs r).runs.all (fun w => Own.coeffsInside w.coeffs &&
        decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
        Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
          (w.first + w.step * (w.coeffs.size - 1))) =
        (rowAbs (rowShapeCells r)).runs.all (fun w => Own.coeffsInside w.coeffs &&
        decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
        Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
          (w.first + w.step * (w.coeffs.size - 1))) := by
      simp only [rowAbs, rowShapeCells, ← Array.all_toList, Array.toList_map,
        List.toList_toArray, Vector.toList_map, ← List.map_take, List.map_map,
        List.all_map, Function.comp_def]
      all_goals
        apply list_all_congr_mem
        intro x _
        rw [runShapeCells_size, runShapeCells_inside]
        rfl
    have hf : (rowAbs r).forms.all (fun f => Own.placeFits S G f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) =
        (rowAbs (rowShapeCells r)).forms.all (fun f => Own.placeFits S G f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) := by
      simp only [rowAbs, rowShapeCells, ← Array.all_toList, Array.toList_map,
        List.toList_toArray, Vector.toList_map, ← List.map_take, List.map_map,
        List.all_map, Function.comp_def]
      apply list_all_congr_mem
      intro x hx
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
      have hm : j < min r.formCount.val w.forms := by simpa using hj
      have hc : j < w.forms := by omega
      rw [List.getElem_take, Vector.getElem_toList] at hxj
      subst x
      simp only [mainFormAbs, mainFormShapeCells]
      have hcnt : j < r.formCount.val := by omega
      have hpairs : formPairsGood r.forms[j].form := by
        simpa only [Fin.getElem_fin] using hg.2 ⟨j, hc⟩ hcnt
      rw [formShapeCells_fits _ hpairs]
    simp only [rowShapeTest, Ground.ok, Ground.rowL, Ground.has, hgroup,
      List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil,
      Option.map_some, Option.getD_some, ht, hu, hr, hf] <;> rfl

end FlashVerify.Lane.Prox.Record
