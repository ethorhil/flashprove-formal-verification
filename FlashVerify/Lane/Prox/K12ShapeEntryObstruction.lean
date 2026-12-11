import Johnson.Desc.First.Shape.Rows
import Johnson.Desc.Ground.Shape.Marks
import Johnson.Desc.K14.Text
import Johnson.Desc.Ok.PlanWritten.SizedLit

/-! The stored proof-batch entry has a value-dependent tensor count.

This is a counterexample to a seed-independent EXACT RowMk recipe for the
actual recGamma producer at the stored source index. It does not assert two
accepted full proof files, nor refute zero-cell Boolean checks by a coarser
dimension/order invariant. No live row is used to define a public recipe.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape.EntryObstruction
open OnBytes OnBytes.Params VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open VerifiableInference.PlanWritten (proofSizedFull)

def source : IndexShape := proofSizedFull.batch.shape.fold.index

def sourceCut (coordinate : E) : Option (List Tensor) :=
  tensorBelow (Tensor.eq (List.replicate source.cubeBits coordinate))
    0 source.cubeBits source.code.ell

theorem source_dimensions : source.cubeBits = 29 ∧ source.code.ell = 402653184 := by
  decide +kernel

theorem zero_cut_count : (sourceCut zeroE).map List.length = some 1 := by
  decide +kernel

theorem one_cut_count : (sourceCut oneE).map List.length = some 0 := by
  decide +kernel

/-- The actual full-size folded-row layout; all coefficients chosen here
affect values alone. The two seeds have the same length and nonzero factor. -/
def producer (coordinate : E) : Option Row :=
  let S := proofSizedFull.batch.shape.fold
  let u : FoldedRow := ⟨0, vectorLay proofSizedFull.codes S.u S.rowsHigh⟩
  _root_.Desc.K14.recGamma source
    ⟨List.replicate source.cubeBits coordinate, oneE⟩ 0
    (Array.replicate source.rows zeroE)
    (Array.replicate (source.rows * source.answers) zeroE) u

theorem zero_producer_count : (producer zeroE).map (fun r => r.terms.size) = some 1 := by
  decide +kernel

theorem one_producer_count : (producer oneE).map (fun r => r.terms.size) = some 0 := by
  decide +kernel

theorem zero_producer_plain :
    (producer zeroE).map Ground.Sh.rowPlainB = some true := by decide +kernel

theorem one_producer_plain :
    (producer oneE).map Ground.Sh.rowPlainB = some true := by decide +kernel

/-- Even plain maker rows at this stored plan do not have a single exact
coefficient-free shape independent of the key's seed coordinates. -/
theorem no_seed_independent_row_recipe :
    ¬ ∃ recipe : RowMk, ∀ coordinate row,
      producer coordinate = some row → rowMk row = recipe := by
  rintro ⟨recipe, hrecipe⟩
  obtain ⟨r0, h0, hc0⟩ := Option.map_eq_some_iff.mp zero_producer_count
  obtain ⟨r1, h1, hc1⟩ := Option.map_eq_some_iff.mp one_producer_count
  have h := congrArg (fun r : RowMk => r.terms.length)
    ((hrecipe zeroE r0 h0).trans (hrecipe oneE r1 h1).symm)
  simp only [rowMk, List.length_map, Array.length_toList] at h
  omega

/-- The stored target code/layout of the folded-row test, with one member
and no unrelated stores. This is a maker counterexample, not a reached-state
or full accepted-run claim. -/
def batchStatement : Statement :=
  { codes := proofSizedFull.codes
    oracles := #[{ shape := proofSizedFull.batch.shape.fold.u }]
    groups := #[{ code := proofSizedFull.batch.shape.fold.u.code
                  maskCode := proofSizedFull.batch.shape.sharedMaskCode
                  members := #[0], kept := #[false] }] }

def batched (coordinate : E) : Option GroupRow := do
  let row ← producer coordinate
  let L ← batchStatement.layout 0
  Own.batch batchStatement 0 ⟨L, #[row]⟩ oneE

theorem zero_batch_count : (batched zeroE).map (fun r => r.c.tensors.length) = some 1 := by
  decide +kernel

theorem one_batch_count : (batched oneE).map (fun r => r.c.tensors.length) = some 0 := by
  decide +kernel

/-- The discrepancy reaches c through upstream's actual batch maker;
neither its coefficient-free projection nor fixing low variables deletes
the distinction between one retained tensor and no tensor. -/
theorem no_seed_independent_c_recipe :
    ¬ ∃ recipe : FormSh, ∀ coordinate row,
      batched coordinate = some row → formSh row.c = recipe := by
  rintro ⟨recipe, hrecipe⟩
  obtain ⟨r0, h0, hc0⟩ := Option.map_eq_some_iff.mp zero_batch_count
  obtain ⟨r1, h1, hc1⟩ := Option.map_eq_some_iff.mp one_batch_count
  have h := congrArg (fun f : FormSh => f.tensors.length)
    ((hrecipe zeroE r0 h0).trans (hrecipe oneE r1 h1).symm)
  simp only [formSh, List.length_map] at h
  omega

theorem zero_batch_fits : (batched zeroE).map (fun r => Own.formFits r.c 29) = some true := by
  decide +kernel

theorem one_batch_fits : (batched oneE).map (fun r => Own.formFits r.c 29) = some true := by
  decide +kernel

/-- Seven is the first folded-row stage's planned fold count. -/
theorem first_fold_count :
    (proofSizedFull.batch.folded.stages[0]?).map (fun s => s.g.k) = some 7 := by
  decide +kernel

theorem zero_closed_count :
    (batched zeroE).map (fun r => (r.c.fixLow (List.replicate 7 zeroE)).tensors.length) =
      some 1 := by decide +kernel

theorem one_closed_count :
    (batched oneE).map (fun r => (r.c.fixLow (List.replicate 7 zeroE)).tensors.length) =
      some 0 := by decide +kernel

theorem no_seed_independent_closed_recipe :
    ¬ ∃ recipe : FormSh, ∀ coordinate row,
      batched coordinate = some row →
        formSh (row.c.fixLow (List.replicate 7 zeroE)) = recipe := by
  rintro ⟨recipe, hrecipe⟩
  obtain ⟨r0, h0, hc0⟩ := Option.map_eq_some_iff.mp zero_closed_count
  obtain ⟨r1, h1, hc1⟩ := Option.map_eq_some_iff.mp one_closed_count
  have h := congrArg (fun f : FormSh => f.tensors.length)
    ((hrecipe zeroE r0 h0).trans (hrecipe oneE r1 h1).symm)
  simp only [formSh, List.length_map] at h
  omega

end FlashVerify.Lane.Prox.K12Shape.EntryObstruction
