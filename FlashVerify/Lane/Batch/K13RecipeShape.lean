import FlashVerify.Lane.Batch.K13Step

/-!
# Shapes directly from the logged recipes

`weightsOnRows` always makes tensors with exactly `kRow` variables, regardless
of their field values. Consequently a successful recipe needs only its mask
oracle and column-point length bound to the plan to pass `rowOnTable`; no
independent tensor-dimension witness is needed. The log reader still owes the
recipe's successful interpretation and these two bindings.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13RecipeShape

open OnBytes OnBytes.Params
open VerifiableInference.Desc
open FlashVerify.Lane.Batch.K13Pile

theorem blockBits_le (k start stop : Nat) : ∀ fuel d,
    d ≤ k → blockBits k start stop fuel d ≤ k
  | 0, d, h => h
  | fuel + 1, d, h => by
    unfold blockBits
    split
    next hc =>
      apply blockBits_le k start stop fuel (d + 1)
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      omega
    next => exact h

theorem block_vars (k first start d : Nat) (values : Array E) (hd : d ≤ k) :
    (if d == 0 then
      ({ scalar := values.getD (start - first) zeroE } : Tensor).insertChoice 0 k start
    else ((({} : Tensor).pushDense d).insertChoice d (k - d) (start / 2 ^ d)).setValues
      values (start - first)).vars = k := by
  by_cases hz : d = 0
  · subst d
    show (Tensor.insertChoice _ 0 k start).pairs.length = k
    unfold Tensor.insertChoice
    simp [choicePairs_length]
  · rw [if_neg (by simpa using hz)]
    show ((Tensor.insertChoice (Tensor.pushDense {} d) d (k - d)
      (start / 2 ^ d)).setValues _ _).pairs.length = k
    unfold Tensor.setValues Tensor.insertChoice Tensor.pushDense
    simp [choicePairs_length]
    omega

theorem stretch_vars (k first : Nat) (values : Array E) : ∀ fuel start,
    ∀ t ∈ stretchBlocks k first values fuel start, t.vars = k
  | 0, _, _, ht => absurd ht List.not_mem_nil
  | fuel + 1, start, t, ht => by
    rw [stretchBlocks] at ht
    split at ht
    next => exact absurd ht List.not_mem_nil
    next =>
      rcases List.mem_cons.1 ht with rfl | ht
      · exact block_vars k first start _ values
          (blockBits_le k start (first + values.size) k 0 (Nat.zero_le k))
      · exact stretch_vars k first values fuel _ t ht

theorem weights_vars (S : LinShape) (first : Nat) (values : Array E) (g : List Tensor)
    (h : Own.weightsOnRows S first values = some g) : ∀ t ∈ g, t.vars = S.kRow := by
  unfold Own.weightsOnRows at h
  split at h
  next =>
    split at h
    next =>
      dsimp only at h
      split at h
      next => cases h; exact stretch_vars _ _ _ _ _
      next => cases h
    next => cases h
  next => cases h

/-- Successful interpretation exposes just the two structural fields and the
proved tensor dimensions, with no assumptions about the scalar values. -/
theorem recipe_parts {lay : Model.WsLay} {S : LinShape} {q : Recipe} {r : TensorRow}
    (h : recipeRow lay S q = .ok r) :
    r.masks = [(⟨q.im, q.c⟩, q.beta)] ∧ r.psi = q.rm.toList.reverse ∧
      ∀ t ∈ r.g, t.vars = S.kRow := by
  unfold recipeRow at h
  obtain ⟨p, _, h⟩ := (K13Rows.bind_ok_iff _ _ _).1 h
  obtain ⟨first, last⟩ := p
  obtain ⟨gamma, _, h⟩ := (K13Rows.bind_ok_iff _ _ _).1 h
  cases hw : Own.weightsOnRows S first (gamma.extract first last) with
  | none => simp [hw] at h
  | some g =>
    simp only [hw] at h
    cases h
    exact ⟨rfl, rfl, weights_vars S first _ g hw⟩

theorem recipe_onTable {lay : Model.WsLay} {S : LinShape} {q : Recipe} {r : TensorRow}
    (h : recipeRow lay S q = .ok r) (im : Nat) (hi : q.im = im)
    (hp : q.rm.size = S.kCol) : K13.Own.rowOnTable S im (interpRow lay S q) = true := by
  rw [interpRow_of h]
  obtain ⟨hm, hpsi, hg⟩ := recipe_parts h
  simp only [K13.Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, hg⟩
  · intro m hmem
    rw [hm] at hmem
    obtain rfl := List.mem_singleton.1 hmem
    exact hi
  · rw [hpsi, List.length_reverse, Array.length_toList, hp]

/-- Reuse the proved shape circuit with one oracle cell, no dimension cells,
and one point-length cell. Dimensions follow from `weights_vars`. -/
abbrev RecipeShapeCells := K13Step.ShapeIn 1 0

theorem recipeShape_size : ProvableType.size RecipeShapeCells = 2 :=
  K13Step.shape_size 1 0

def RecipeShapeRep (x : RecipeShapeCells (F FlashVerify.E3.P)) (q : Recipe) : Prop :=
  x.maskIds[0].val = q.im ∧ x.psiLen.val = q.rm.size

theorem recipe_onTable_of_shape {lay : Model.WsLay} {S : LinShape} {q : Recipe} {r : TensorRow}
    (h : recipeRow lay S q = .ok r) (im : Nat) (hi : im < 2 ^ 63) (hk : S.kCol < 2 ^ 63)
    (x : RecipeShapeCells (F FlashVerify.E3.P))
    (hx : K13Step.ShapeSpec 1 0 im S.kRow S.kCol x) (hr : RecipeShapeRep x q) :
    K13.Own.rowOnTable S im (interpRow lay S q) = true := by
  apply recipe_onTable h im
  · exact hr.1.symm.trans (K13Front.natCast_val_eq hi (hx.1 ⟨0, by decide⟩))
  · exact hr.2.symm.trans (K13Front.natCast_val_eq hk hx.2.2)

/-- The pile's single read now needs successful recipes, their oracle numbers,
and their point lengths; it needs no `ShapeRep` tensor-dimension premises. -/
theorem logged_onTable {C : Type} {m : Nat} (lay : Model.WsLay) (S : LinShape)
    (ls : FlashVerify.Contract.Ledger.LogStateForR First.S C m)
    (cs : ls.Cells (F FlashVerify.E3.P)) (cc : ClaimCut (F FlashVerify.E3.P)) (s : First.S)
    (hrel : (pileState lay S ls).rel.Rel
      ((cs, cc) : ProvablePair ls.Cells ClaimCut (F FlashVerify.E3.P)) s)
    {w : List (F FlashVerify.E3.P)} {n : Nat} (hread : cc.Holds w n)
    (hrecipes : ∀ qs, recipeC.decL n w = some (qs, []) → ∀ q ∈ qs,
      ∃ r, recipeRow lay S q = .ok r ∧ q.im = s.out.indexMasks ∧ q.rm.size = S.kCol) :
    s.out.pending.all (K13.Own.rowOnTable S s.out.indexMasks) = true ∨
      FlashVerify.Contract.HashCollision := by
  rcases pileRead_state lay S ls cs cc s hrel hread with ⟨qs, hd, hp⟩ | hc
  · left
    rw [hp, List.all_map, List.all_eq_true]
    intro q hq
    obtain ⟨r, hr, hi, hl⟩ := hrecipes qs hd q hq
    exact recipe_onTable hr _ hi hl
  · exact Or.inr hc

end FlashVerify.Lane.Batch.K13RecipeShape

