import FlashVerify.Tables.TableAt

/-!
# The head claim's dense term, level by level

The head's token factor `AV[v] = wx·Σ_{covered t, win t = v} eH[t] − sR·ew0[v]` (`Head.lean:70–77`)
meets the column eq table L(v) = eqW mx X v, so the verifier needs, besides the fibre sum of
`TokenRead`, the dense sum Σ_{v<V} ew0[v]·L(v), with `ew0[v] = eqTab(zj)[pos v]` and `pos` the
columns of segment HD0 (`HeadForms.lean:56`, `Calls.lean:88`).

`dense_step`: if the column map sends each pair (2w, 2w+1) below 2⌊V/2⌋ to an aligned pair
(2c, 2c+1), the sum is one boundary term (when V is odd) plus eq1(z₀, X₀) times the same sum one level
down (half the points, the column map halved, both points without their lowest coordinate). So the
sum costs O(bits) E3 products per level, O(bits²) in all, instead of V.

`Aligned col V L` says that this holds for L levels. `dense_eq_rec` unrolls it: the sum is the
explicit recursion `denseRec`. Not proved here: that the layout's `columnsOf` (pieces of decreasing
power-of-two size, each at an aligned offset, `Calls.lean:61–91`) is aligned for every level.
-/

namespace FlashVerify.Tables.Dense
open OnBytes.Slice FlashVerify.Tables

/-- Σ_{v < V} eqW m z (col v) · eqW mx X v. -/
noncomputable def dense (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V : ℕ) : Cb.Gl.E :=
  ∑ v ∈ Finset.range V, eqW m z (col v) * eqW mx X v

/-- A point without its lowest coordinate. -/
def tl (z : ℕ → Cb.Gl.E) : ℕ → Cb.Gl.E := fun j => z (j + 1)

/-- The column map one level down. -/
def half (col : ℕ → ℕ) : ℕ → ℕ := fun w => col (2 * w) / 2

/-- Each pair (2w, 2w+1), w < W, goes to an aligned pair of columns. -/
def Paired (col : ℕ → ℕ) (W : ℕ) : Prop :=
  ∀ w, w < W → col (2 * w) % 2 = 0 ∧ col (2 * w + 1) = col (2 * w) + 1

theorem sum_range_two_mul (f : ℕ → Cb.Gl.E) : ∀ W : ℕ,
    ∑ v ∈ Finset.range (2 * W), f v = ∑ w ∈ Finset.range W, (f (2 * w) + f (2 * w + 1))
  | 0 => by simp
  | W + 1 => by
    rw [show 2 * (W + 1) = 2 * W + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f W, Finset.sum_range_succ, add_assoc]

/-- The two members of an aligned pair: eq1(z₀, X₀) times the weights one level down. -/
theorem pair_sum (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (c w : ℕ) :
    eqW (m + 1) z (2 * c) * eqW (mx + 1) X (2 * w) +
      eqW (m + 1) z (2 * c + 1) * eqW (mx + 1) X (2 * w + 1) =
    Alg.eq1 (z 0) (X 0) * (eqW m (tl z) c * eqW mx (tl X) w) := by
  rw [eqW_succ_low m z, eqW_succ_low mx X, eqW_succ_low m z, eqW_succ_low mx X]
  have h1 : (2 * c) % 2 = 0 := by omega
  have h2 : (2 * w) % 2 = 0 := by omega
  have h3 : (2 * c + 1) % 2 = 1 := by omega
  have h4 : (2 * w + 1) % 2 = 1 := by omega
  have h5 : (2 * c) / 2 = c := by omega
  have h6 : (2 * w) / 2 = w := by omega
  have h7 : (2 * c + 1) / 2 = c := by omega
  have h8 : (2 * w + 1) / 2 = w := by omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  unfold tl
  simp only [Alg.eq1, ↓reduceIte, show ¬ ((0 : ℕ) = 1) from by omega]
  ring

/-- **One level**: the sum is a boundary term (V odd) plus eq1(z₀, X₀) times the sum one level
down. -/
theorem dense_step (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V : ℕ)
    (hp : Paired col (V / 2)) :
    dense (m + 1) (mx + 1) z X col V =
      (if V % 2 = 1 then eqW (m + 1) z (col (V - 1)) * eqW (mx + 1) X (V - 1) else 0) +
        Alg.eq1 (z 0) (X 0) * dense m mx (tl z) (tl X) (half col) (V / 2) := by
  have hV : V = 2 * (V / 2) + V % 2 := by omega
  have hsplit : dense (m + 1) (mx + 1) z X col V =
      dense (m + 1) (mx + 1) z X col (2 * (V / 2)) +
        (if V % 2 = 1 then eqW (m + 1) z (col (V - 1)) * eqW (mx + 1) X (V - 1) else 0) := by
    unfold dense
    rcases Nat.mod_two_eq_zero_or_one V with h | h
    · have e : 2 * (V / 2) = V := by omega
      rw [if_neg (by omega), add_zero, e]
    · rw [if_pos h, show V = 2 * (V / 2) + 1 by omega, Finset.sum_range_succ,
        show 2 * (V / 2) + 1 - 1 = 2 * (V / 2) by omega, show (2 * (V / 2) + 1) / 2 = V / 2 by omega]
  rw [hsplit, add_comm]
  congr 1
  unfold dense
  rw [sum_range_two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨he, ho⟩ := hp w (Finset.mem_range.mp hw)
  have hc : col (2 * w) = 2 * half col w := by unfold half; omega
  rw [ho, hc, pair_sum]

/-- The recursion, written out: L levels, then the rest of the sum as it is. -/
noncomputable def denseRec : ℕ → ℕ → ℕ → (ℕ → Cb.Gl.E) → (ℕ → Cb.Gl.E) → (ℕ → ℕ) → ℕ → Cb.Gl.E
  | 0, m, mx, z, X, col, V => dense m mx z X col V
  | L + 1, m, mx, z, X, col, V =>
    (if V % 2 = 1 then eqW m z (col (V - 1)) * eqW mx X (V - 1) else 0) +
      Alg.eq1 (z 0) (X 0) * denseRec L (m - 1) (mx - 1) (tl z) (tl X) (half col) (V / 2)

/-- The column map is aligned for L levels. -/
def Aligned : ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, _, _ => True
  | L + 1, col, V => Paired col (V / 2) ∧ Aligned L (half col) (V / 2)

/-- **The dense sum by levels**: for a column map aligned for L levels and points with at least L
coordinates, the sum is `denseRec`. After L = mx levels (V ≤ 2^mx) the rest is the empty sum. -/
theorem dense_eq_rec : ∀ (L m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V : ℕ),
    L ≤ m → L ≤ mx → Aligned L col V → dense m mx z X col V = denseRec L m mx z X col V
  | 0, m, mx, z, X, col, V, _, _, _ => rfl
  | L + 1, m, mx, z, X, col, V, hm, hmx, ⟨hp, ha⟩ => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨mx', rfl⟩ : ∃ mx', mx = mx' + 1 := ⟨mx - 1, by omega⟩
    rw [dense_step m' mx' z X col V hp, denseRec, dense_eq_rec L m' mx' _ _ _ _ (by omega)
      (by omega) ha]
    rfl

/-- After all of V's bits the rest is empty. -/
theorem dense_zero (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) : dense m mx z X col 0 = 0 := by
  simp [dense]

/-! ## Alignment in block form

`Aligned` in the layout's terms: at each level k < L, each aligned block of 2^(k+1) entries below
2^(k+1)⌊V/2^(k+1)⌋ starts at a column that is a multiple of 2^(k+1), and its second half starts
2^k columns later. -/

/-- The column map after k levels. -/
theorem half_iter (col : ℕ → ℕ) : ∀ (k x : ℕ), (half^[k] col) x = col (2 ^ k * x) / 2 ^ k
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ, Function.comp, half_iter (half col) k x, half,
      Nat.div_div_eq_div_mul, pow_succ, mul_comm (2 ^ k) 2, mul_assoc]

/-- The layout's condition at level k: blocks of 2^(k+1) entries. -/
def BlockAt (col : ℕ → ℕ) (V k : ℕ) : Prop :=
  ∀ w, w < V / 2 ^ (k + 1) → col (2 ^ (k + 1) * w) % 2 ^ (k + 1) = 0 ∧
    col (2 ^ (k + 1) * w + 2 ^ k) = col (2 ^ (k + 1) * w) + 2 ^ k

theorem paired_of_block (col : ℕ → ℕ) (V k : ℕ) (h : BlockAt col V k) :
    Paired (half^[k] col) (V / 2 ^ k / 2) := by
  intro w hw
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at hw
  obtain ⟨h0, h1⟩ := h w hw
  have e0 : 2 ^ k * (2 * w) = 2 ^ (k + 1) * w := by rw [pow_succ]; ring
  have e1 : 2 ^ k * (2 * w + 1) = 2 ^ (k + 1) * w + 2 ^ k := by rw [pow_succ]; ring
  rw [half_iter, half_iter, e0, e1, h1, Nat.add_div_right _ (by positivity)]
  refine ⟨?_, rfl⟩
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, h0, Nat.zero_div]

theorem aligned_of_paired : ∀ (L : ℕ) (col : ℕ → ℕ) (V : ℕ),
    (∀ k, k < L → Paired (half^[k] col) (V / 2 ^ k / 2)) → Aligned L col V
  | 0, _, _, _ => trivial
  | L + 1, col, V, h => by
    refine ⟨by simpa using h 0 (by omega), aligned_of_paired L (half col) (V / 2) fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rw [Function.iterate_succ, Function.comp] at this
    rwa [show V / 2 / 2 ^ k = V / 2 ^ (k + 1) by rw [Nat.div_div_eq_div_mul, ← pow_succ']]

/-- **Block form suffices**: a column map with aligned blocks at every level k < L is `Aligned`. -/
theorem aligned_of_blocks (L : ℕ) (col : ℕ → ℕ) (V : ℕ) (h : ∀ k, k < L → BlockAt col V k) :
    Aligned L col V :=
  aligned_of_paired L col V fun k hk => paired_of_block col V k (h k hk)

end FlashVerify.Tables.Dense
