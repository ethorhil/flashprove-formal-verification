import FlashVerify.Lane.Prox.K12StageClaim

/-!
# K12-T2 item 3: Ψ of a product tensor is a recipe tensor at the mixed point (`psi_product`)

A K12 stage's moves of `c` are folds, `insertChoice`s and scales (`K12StageClaim.foldStep`,
`insertStep`, `scaleStep`). A `Move` names one of them; `Move.rt` is the same move on Batch's recipe
tensors (`FormRecipe.RT`: a scalar and one pair per variable).

* `psi_recipe`: pushing a recipe tensor's values through the moves is the moved recipe's values.
* `psi_product`: Ψ of the rows `Form.ofTensor v` (a product tensor, no written-out factor; e.g. a
  generator row `Tensor.product f s`) is `(recipe ms (readT v)).val`: folds give the drawn
  coordinates (`fixK`), inserts give 0/1 selector pairs (`choiceK`), scales the scalar.
* `recipe_folds`, `psi_settle`: a run of folds at the end is `K12Settle.settleTensor`, which
  `settleTensor_eq` makes one `fixLow (foldGamma as) (foldScale as)`: the shape of
  `K12Settle.TensorSpec` (the `K12Settle.tensor` gadget).
  So the gadget's output is Ψ once its recipe input is the moved recipe before the trailing folds
  and its `gamma`/`times` are the folds' (`TensorSpec` unfolds to that; wiring, kind (a)).

The vars guards (`Fits`) are shape facts (kind (c), Prox K12-6S).
-/

namespace FlashVerify.Lane.Prox.K12PsiProduct

open OnBytes
open FlashVerify.Lane.Prox.K12StageClaim
open FlashVerify.Lane.Prox.K12Settle (readE FoldValue Fold settleTensor settleTensor_eq foldGamma
  foldScale)
open FlashVerify.Lane.Batch.FormRecipe (RT readT readsT_read lowSum_eq readT_product ofProduct)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- One move of the claim form, by name. -/
inductive Move where
  | fold (g : List E) (t : E)
  | insert (pos count value : Nat)
  | scale (x : E)

/-- The move as a `Step` on forms. -/
def Move.step : Move → Step
  | .fold g t => foldStep g t
  | .insert pos count value => insertStep pos count value
  | .scale x => scaleStep x

/-- The move on recipe tensors. -/
def Move.rt : Move → RT Cb.Gl.E → RT Cb.Gl.E
  | .fold g t, r => r.fixLow (g.map readE) (readE t)
  | .insert pos count value, r => r.insertChoice pos count value
  | .scale x, r => r.scale (readE x)

/-- The vars guard of a move on a recipe tensor (shape). -/
def Move.Fits : Move → RT Cb.Gl.E → Prop
  | .fold g _, r => g.length ≤ r.vars
  | .insert pos _ _, r => pos ≤ r.vars
  | .scale _, _ => True

/-- The moves, applied to a recipe tensor in order. -/
def recipe : List Move → RT Cb.Gl.E → RT Cb.Gl.E
  | [], r => r
  | m :: ms, r => recipe ms (m.rt r)

/-- Vars guards along the moves. -/
def Fits : List Move → RT Cb.Gl.E → Prop
  | [], _ => True
  | m :: ms, r => m.Fits r ∧ Fits ms (m.rt r)

theorem move_val (m : Move) (r : RT Cb.Gl.E) (h : m.Fits r) :
    m.step.val r.val = (m.rt r).val := by
  cases m with
  | fold g t =>
    funext j
    change FoldValue g t r.val j = _
    simp only [FoldValue, Move.rt]
    rw [RT.val_fixLow r _ _ (by simpa [Move.Fits] using h), lowSum_eq]
  | insert pos count value =>
    funext J
    simp only [Move.step, insertStep, Move.rt]
    rw [RT.val_insertChoice r pos count value J h]
  | scale x =>
    funext J
    simp only [Move.step, scaleStep, Move.rt]
    rw [RT.val_scale]

/-- **Recipe values through the moves.** -/
theorem psi_recipe (ms : List Move) (r : RT Cb.Gl.E) (h : Fits ms r) :
    valAll (ms.map Move.step) r.val = (recipe ms r).val := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, valAll, recipe]
    rw [move_val m r h.1, ih _ h.2]

theorem read_ofTensor (v : Tensor) (hv : v.denseVars = []) :
    read (Form.ofTensor v) = (readT Model.Reading.gl v).val := by
  funext j
  simp only [K12StageClaim.read, readE]
  rw [Form.entry_val Model.Reading.gl (Form.ofTensor v) j]
  simp only [Form.ofTensor, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact (readsT_read Model.Reading.gl v hv j).symm

/-- **`psi_product`**: Ψ of rows that are one product tensor (no written-out factor) is the moved
recipe tensor's values. -/
theorem psi_product (ms : List Move) (v : Tensor) (hv : v.denseVars = [])
    (h : Fits ms (readT Model.Reading.gl v)) :
    psi (ms.map Move.step) (read (Form.ofTensor v)) =
      (recipe ms (readT Model.Reading.gl v)).val := by
  unfold psi
  rw [read_ofTensor v hv, psi_recipe ms _ h]

/-- The generator-row case (`Tensor.product f s`). -/
theorem psi_generator (ms : List Move) (f : List F) (s : E)
    (h : Fits ms (ofProduct Model.Reading.gl f (readE s))) :
    psi (ms.map Move.step) (read (Form.ofTensor (Tensor.product f s))) =
      (recipe ms (ofProduct Model.Reading.gl f (readE s))).val := by
  have e := readT_product Model.Reading.gl f s
  rw [psi_product ms _ rfl (by rw [e]; exact h), e]

/-- Folds as moves. -/
def folds (as : List Fold) : List Move := as.map fun a => .fold a.gamma a.times

/-- A run of folds is `K12Settle.settleTensor`. -/
theorem recipe_folds (as : List Fold) (r : RT Cb.Gl.E) :
    recipe (folds as) r = settleTensor as r := by
  induction as generalizing r with
  | nil => rfl
  | cons a as ih => exact ih _

theorem recipe_append (ms ns : List Move) (r : RT Cb.Gl.E) :
    recipe (ms ++ ns) r = recipe ns (recipe ms r) := by
  induction ms generalizing r with
  | nil => rfl
  | cons m ms ih => exact ih _

theorem fits_append (ms ns : List Move) (r : RT Cb.Gl.E) (h1 : Fits ms r)
    (h2 : Fits ns (recipe ms r)) : Fits (ms ++ ns) r := by
  induction ms generalizing r with
  | nil => exact h2
  | cons m ms ih => exact ⟨h1.1, ih _ h1.2 h2⟩

/-- **Ψ at the mixed point**: moves `pre` (inserts/scales/folds), then trailing folds `as`; Ψ is
one `fixLow` of the moved recipe at all trailing coordinates, the `K12Settle.tensor` shape. -/
theorem psi_settle (pre : List Move) (as : List Fold) (v : Tensor) (hv : v.denseVars = [])
    (h : Fits (pre ++ folds as) (readT Model.Reading.gl v)) :
    psi ((pre ++ folds as).map Move.step) (read (Form.ofTensor v)) =
      ((recipe pre (readT Model.Reading.gl v)).fixLow (foldGamma as) (foldScale as)).val := by
  rw [psi_product _ v hv h, recipe_append, recipe_folds, settleTensor_eq]

end FlashVerify.Lane.Prox.K12PsiProduct
