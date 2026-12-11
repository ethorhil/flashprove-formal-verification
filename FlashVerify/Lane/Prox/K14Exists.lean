import Johnson.Desc.K14.Text
import OnBytes.Slice.ProgCodes

/-!
# Totality of the structured cuts and column fold used by K14 and K15

These existence facts follow from the executable definitions and array bounds.
No assumption about the prover or row admission is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K14Exists

open OnBytes OnBytes.Params

/-- A tensor with no dense variables can be cut within its available variables. -/
theorem tensorBelow_some (t : Tensor) (hd : t.denseVars = []) (start bits cut : Nat)
    (hv : start + bits ≤ t.vars) (hc : cut ≤ 2 ^ bits) :
    ∃ ts, tensorBelow t start bits cut = some ts := by
  unfold tensorBelow
  simp only [hd]
  split
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact absurd h (Nat.not_lt.2 hv)
    · exact absurd h (Nat.not_lt.2 hc)
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · simp only [List.filter_nil, List.length_nil, beq_self_eq_true, if_true]
          exact ⟨_, rfl⟩

/-- Every array access in the column fold is present under the stated bounds. -/
theorem fold_maddS_some (c : Array F) (w : Array E) (rs : List Nat) (a : E)
    (h : ∀ r ∈ rs, r < c.size ∧ r < w.size) :
    ∃ b, rs.foldlM (fun s r => do pure (maddS s (← c[r]?) (← w[r]?))) a = some b := by
  induction rs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons r rs ih =>
    obtain ⟨hc, hw⟩ := h r List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (maddS a c[r] w[r]) fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨b, ?_⟩
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq]
    exact ⟨_, ⟨c[r], Array.getElem?_eq_getElem hc, w[r], Array.getElem?_eq_getElem hw, rfl⟩, hb⟩

/-- A generator has enough factors to index any length within its dimension. -/
theorem generator_product_vars (c : Code) (x n : Nat) (s : E)
    (hn : n ≤ 2 ^ c.logDim) :
    (Tensor.product ((generatorAt c x).f.take (ceilLog2 n)) s).vars = ceilLog2 n := by
  simp only [Tensor.product, Tensor.vars, List.length_map, List.length_take,
    Slice.generatorAt_f, Slice.length_squaresOf]
  exact Nat.min_eq_left (Slice.ceilLog2_le _ _ hn)

/-- The generator row exists whenever the column contains all weighted symbols. -/
theorem locX_some (S : FoldeqShape) (x : Nat) (w : Array E) (c : Array F) (u : FoldedRow)
    (hc : w.size ≤ c.size) : ∃ row, Desc.K14.locX S x w c u = some row := by
  obtain ⟨A, hA⟩ := tensorBelow_some
    (Tensor.product ((generatorAt S.index.code x).f.take S.index.code.logEll)
      (ofF (generatorAt S.index.code x).messageScale)) rfl 0 S.index.code.logEll S.index.code.ell
    (by
      simp only [Code.logEll, Nat.zero_add]
      exact (generator_product_vars S.index.code x S.index.code.ell
        (ofF (generatorAt S.index.code x).messageScale) (Slice.ell_le_logDim _)).ge)
    (Slice.le_two_pow_ceilLog2 _)
  obtain ⟨sum, hs⟩ := fold_maddS_some c w (List.range w.size) zeroE (by
    intro r hr
    exact ⟨Nat.lt_of_lt_of_le (List.mem_range.mp hr) hc, List.mem_range.mp hr⟩)
  simp only [Option.bind_eq_bind, Option.pure_def] at hs
  by_cases hr : (S.index.code.r == 0) = true
  · simp [Desc.K14.locX, hA, hr, hs]
  · obtain ⟨tail, ht⟩ := tensorBelow_some
      (Tensor.product ((generatorAt S.index.code x).f.take S.index.code.logR)
        (ofF (generatorAt S.index.code x).tailScale)) rfl 0 S.index.code.logR S.index.code.r
      (by
        simp only [Code.logR, Nat.zero_add]
        exact (generator_product_vars S.index.code x S.index.code.r
          (ofF (generatorAt S.index.code x).tailScale) (Slice.r_le_logDim _)).ge)
      (Slice.le_two_pow_ceilLog2 _)
    simp [Desc.K14.locX, hA, hr, ht, hs]

end FlashVerify.Lane.Prox.K14Exists
