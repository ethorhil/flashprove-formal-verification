import FlashVerify.Tables.HeadAlign
import FlashVerify.Field.DotConst

/-!
# A circuit for the head's dense term

`Dense.denseRec L m mx z X col V` (HeadDense.lean) unrolled: Σ_{k<L} [V_k odd] · A_k · B_k · C_k with
V_k = V / 2^k, A_k = Π_{i<k} eq1(z_i, X_i), B_k = eqW over z without its first k coordinates at the
public column `col_k (V_k − 1)`, C_k = eqW over X without its first k coordinates at V_k − 1
(`denseRec_unroll`). Once V / 2^L = 0 nothing is left (`Dense.dense_zero`).

* `ProdV n`: Π of n elements of E (a fold of `Mul`).
* `TermK`: A_k · B_k · C_k for one level, every factor a linear expression in the cells (the bits of
  the public indices are constants), so all products are `Mul`s of degree 2.
* `DenseCirc L m mx col V`: the eq1 products z_i·X_i, `TermK` for k < L, and the sum with the
  constant words [V_k odd]. Spec: the output is `denseRec L m mx z X col V` when V < 2^L.
-/

namespace FlashVerify.Tables.DenseC
open FlashVerify.E3 FlashVerify.Tables.Dense

/-! ## A product of n elements -/

def prodMain (n : ℕ) (v : Var (ProvableVector Ext n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl v oneV fun r x => E3.Mul ⟨r, x⟩

instance prodElaborated (n : ℕ) : ElaboratedCircuit (F P) (ProvableVector Ext n) Ext (prodMain n) := by
  elaborate_circuit

/-- Entry j of a vector of E, read in E (0 past the end). -/
def entE {n : ℕ} (v : Vector (Ext (F P)) n) (j : ℕ) : Cb.Gl.E := E3.toE (v.toList.getD j ⟨0, 0, 0⟩)

def prodSpec (n : ℕ) (v : Vector (Ext (F P)) n) (o : Ext (F P)) : Prop :=
  E3.toE o = ∏ j ∈ Finset.range n, entE v j

theorem prod_soundness (n : ℕ) [NeZero n] :
    Soundness (F P) (prodMain n) (fun _ => True) (prodSpec n) := by
  circuit_proof_start [prodMain, E3.Mul, mulSpec]
  obtain ⟨h0, hs⟩ := h_holds
  have h1 : E3.toE (ProvableStruct.eval env oneV) = 1 := by
    apply Code.Cubic.ext <;> simp [E3.toE, oneV, circuit_norm, explicit_provable_type]
  have hv : ∀ j (hj : j < n), E3.toE (ProvableStruct.eval env input_var[j]) = entE input j := by
    intro j hj
    rw [← h_input, ← ProvableStruct.eval_eq_eval, getElem_eval_vector _ _ _ hj]
    simp [entE, List.getD_eq_getElem?_getD, hj]
  let st (i : ℕ) : Cb.Gl.E :=
    E3.toE ⟨env.get (i₀ + i * 3), env.get (i₀ + i * 3 + 1), env.get (i₀ + i * 3 + 1 + 1)⟩
  have hind : ∀ i (hi : i < n), st i = ∏ j ∈ Finset.range (i + 1), entE input j := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [h1, one_mul, hv 0 hi] at h0
      rw [Finset.prod_range_one]
      simpa [st] using h0
    | succ i ih =>
      intro hi
      have h := hs i hi
      rw [hv (i + 1) hi] at h
      rw [Finset.prod_range_succ, ← ih (by omega)]
      exact h
  have hfin := hind (n - 1) (by have := NeZero.pos n; omega)
  rw [show n - 1 + 1 = n by have := NeZero.pos n; omega] at hfin
  simp only [prodSpec]
  rw [if_pos (NeZero.pos n)]
  have hout : E3.toE (ProvableStruct.eval env (⟨var ⟨i₀ + (n - 1) * 3⟩, var ⟨i₀ + (n - 1) * 3 + 1⟩,
      var ⟨i₀ + (n - 1) * 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (n - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, hfin]

theorem prod_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (prodMain n) (fun _ => True) := by
  circuit_proof_start [prodMain, E3.Mul]

/-- **A product of n elements of E**: n `Mul`s, 3n cells. -/
def ProdV (n : ℕ) [NeZero n] : FormalCircuit (F P) (ProvableVector Ext n) Ext where
  main := prodMain n
  Spec := prodSpec n
  soundness := prod_soundness n
  completeness := prod_completeness n

/-! ## `denseRec` unrolled -/

/-- A point without its first k coordinates. -/
def tlk (k : ℕ) (z : ℕ → Cb.Gl.E) : ℕ → Cb.Gl.E := fun j => z (j + k)

/-- Π_{i<k} eq1(z_i, X_i). -/
noncomputable def pre (z X : ℕ → Cb.Gl.E) (k : ℕ) : Cb.Gl.E :=
  ∏ i ∈ Finset.range k, Alg.eq1 (z i) (X i)

/-- The boundary term of level k. -/
noncomputable def termAt (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V k : ℕ) : Cb.Gl.E :=
  if (V / 2 ^ k) % 2 = 1 then
    OnBytes.Slice.eqW (m - k) (tlk k z) ((half^[k] col) (V / 2 ^ k - 1)) *
      OnBytes.Slice.eqW (mx - k) (tlk k X) (V / 2 ^ k - 1)
  else 0

theorem tlk_zero (z : ℕ → Cb.Gl.E) : tlk 0 z = z := by funext j; rfl
theorem tlk_succ (k : ℕ) (z : ℕ → Cb.Gl.E) : tlk (k + 1) z = tlk k (tl z) := by
  funext j; simp only [tlk, tl]; congr 1

theorem pre_succ (z X : ℕ → Cb.Gl.E) (k : ℕ) :
    pre z X (k + 1) = Alg.eq1 (z 0) (X 0) * pre (tl z) (tl X) k := by
  unfold pre; rw [Finset.prod_range_succ']; rw [mul_comm]; rfl

theorem termAt_succ (m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V k : ℕ) :
    termAt m mx z X col V (k + 1) = termAt (m - 1) (mx - 1) (tl z) (tl X) (half col) (V / 2) k := by
  unfold termAt
  rw [Function.iterate_succ, Function.comp, tlk_succ, tlk_succ,
    show V / 2 ^ (k + 1) = V / 2 / 2 ^ k by rw [Nat.div_div_eq_div_mul, pow_succ'],
    show m - (k + 1) = m - 1 - k by omega, show mx - (k + 1) = mx - 1 - k by omega]

/-- **`denseRec` unrolled**: Σ_{k<L} A_k · term_k, plus A_L times the rest. -/
theorem denseRec_unroll : ∀ (L m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V : ℕ),
    denseRec L m mx z X col V =
      ∑ k ∈ Finset.range L, pre z X k * termAt m mx z X col V k +
        pre z X L * dense (m - L) (mx - L) (tlk L z) (tlk L X) (half^[L] col) (V / 2 ^ L)
  | 0, m, mx, z, X, col, V => by simp [denseRec, pre, tlk_zero]
  | L + 1, m, mx, z, X, col, V => by
    rw [denseRec, denseRec_unroll L, Finset.sum_range_succ', pre_succ]
    have h0 : termAt m mx z X col V 0 =
        if V % 2 = 1 then OnBytes.Slice.eqW m z (col (V - 1)) * OnBytes.Slice.eqW mx X (V - 1)
        else 0 := by simp [termAt, tlk_zero]
    have hp0 : pre z X 0 = 1 := by simp [pre]
    rw [h0, hp0, one_mul]
    simp only [pre_succ, termAt_succ, mul_add, Finset.mul_sum, mul_assoc]
    rw [tlk_succ, tlk_succ, Function.iterate_succ, Function.comp,
      show V / 2 ^ (L + 1) = V / 2 / 2 ^ L by rw [Nat.div_div_eq_div_mul, pow_succ'],
      show m - (L + 1) = m - 1 - L by omega, show mx - (L + 1) = mx - 1 - L by omega]
    ring

/-- With V < 2^L nothing is left. -/
theorem denseRec_eq_sum (L m mx : ℕ) (z X : ℕ → Cb.Gl.E) (col : ℕ → ℕ) (V : ℕ) (hV : V < 2 ^ L) :
    denseRec L m mx z X col V = ∑ k ∈ Finset.range L, pre z X k * termAt m mx z X col V k := by
  rw [denseRec_unroll, Nat.div_eq_of_lt hV, dense_zero, mul_zero, add_zero]

/-! ## Products with a prefix of trivial factors -/

theorem prod_ite_lt (g : ℕ → Cb.Gl.E) (k : ℕ) : ∀ L, k ≤ L →
    ∏ i ∈ Finset.range L, (if i < k then g i else 1) = ∏ i ∈ Finset.range k, g i
  | 0, h => by simp [show k = 0 by omega]
  | L + 1, h => by
    by_cases e : k = L + 1
    · subst e
      exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
    · rw [Finset.prod_range_succ, if_neg (by omega), mul_one, prod_ite_lt g k L (by omega)]

/-- The factors of eqW at a public index c over the coordinates from k on. -/
theorem prod_shift_bits (z : ℕ → Cb.Gl.E) (m k c : ℕ) (hk : k ≤ m) :
    ∏ j ∈ Finset.range m, (if j < k then 1 else if c.testBit (j - k) then z j else 1 - z j) =
      OnBytes.Slice.eqW (m - k) (tlk k z) c := by
  obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
  rw [Finset.prod_range_add, Finset.prod_eq_one (fun j hj => if_pos (Finset.mem_range.mp hj)),
    one_mul, OnBytes.Slice.eqW_def, show k + r - k = r by omega, Finset.prod_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [if_neg (by omega), show k + t.val - k = t.val by omega, tlk, add_comm t.val k]

/-! ## One level: A_k · B_k · C_k -/

structure TIn (m mx L : ℕ) (F : Type) where
  z : Vector (Ext F) m
  X : Vector (Ext F) mx
  E : Vector (Ext F) L
deriving ProvableStruct

/-- 1 − x, coordinate-wise. -/
def oneSub (x : Var Ext (F P)) : Var Ext (F P) := subV oneV x

/-- The factors of A_k: eq1(z_j, X_j) = 2E_j + 1 − z_j − X_j for j < k, else 1. -/
def facA (m mx L k : ℕ) (hLm : L ≤ m) (hLx : L ≤ mx) (i : Var (TIn m mx L) (F P)) :
    Vector (Var Ext (F P)) L :=
  Vector.ofFn fun j => if j.val < k then
    eqFactor i.E[j] (i.z[j.val]'(Nat.lt_of_lt_of_le j.isLt hLm))
      (i.X[j.val]'(Nat.lt_of_lt_of_le j.isLt hLx)) else oneV

/-- The factors of eqW at the public index c over the coordinates from k on, else 1. -/
def facB (n k c : ℕ) (z : Vector (Var Ext (F P)) n) : Vector (Var Ext (F P)) n :=
  Vector.ofFn fun j => if j.val < k then oneV else if c.testBit (j.val - k) then z[j] else oneSub z[j]

def termMain (m mx L k c d : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m) (hLx : L ≤ mx)
    (i : Var (TIn m mx L) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let A ← ProdV L (facA m mx L k hLm hLx i)
  let B ← ProdV m (facB m k c i.z)
  let C ← ProdV mx (facB mx k d i.X)
  let AB ← E3.Mul ⟨A, B⟩
  E3.Mul ⟨AB, C⟩

instance termElaborated (m mx L k c d : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) : ElaboratedCircuit (F P) (TIn m mx L) Ext (termMain m mx L k c d hLm hLx) := by
  elaborate_circuit

def termSpec (m mx L k c d : ℕ) (i : TIn m mx L (F P)) (o : Ext (F P)) : Prop :=
  E3.toE o = (∏ j ∈ Finset.range k, (entE i.E j + entE i.E j + 1 - entE i.z j - entE i.X j)) *
    OnBytes.Slice.eqW (m - k) (tlk k (entE i.z)) c * OnBytes.Slice.eqW (mx - k) (tlk k (entE i.X)) d

theorem entE_eval_ofFn {n : ℕ} (env : Environment (F P)) (f : Fin n → Var Ext (F P)) (j : ℕ)
    (hj : j < n) : entE (eval env (Vector.ofFn f : Var (ProvableVector Ext n) (F P))) j =
      E3.toE (ProvableStruct.eval env (f ⟨j, hj⟩)) := by
  rw [entE, List.getD_eq_getElem _ _ (by simpa using hj), Vector.getElem_toList,
    ← getElem_eval_vector _ _ _ hj, Vector.getElem_ofFn, ProvableStruct.eval_eq_eval]

theorem toE_oneV (env : Environment (F P)) : E3.toE (ProvableStruct.eval env oneV) = 1 := by
  apply Code.Cubic.ext <;> simp [E3.toE, oneV, circuit_norm, explicit_provable_type]

theorem toE_oneSub (env : Environment (F P)) (x : Var Ext (F P)) :
    E3.toE (ProvableStruct.eval env (oneSub x)) = 1 - E3.toE (ProvableStruct.eval env x) := by
  apply Code.Cubic.ext <;> simp [E3.toE, oneSub, subV, oneV, circuit_norm, explicit_provable_type]

theorem toE_eqFactor (env : Environment (F P)) (t a b : Var Ext (F P)) :
    E3.toE (ProvableStruct.eval env (eqFactor t a b)) =
      E3.toE (ProvableStruct.eval env t) + E3.toE (ProvableStruct.eval env t) + 1 -
        E3.toE (ProvableStruct.eval env a) - E3.toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [E3.toE, eqFactor, circuit_norm, explicit_provable_type] <;> ring

/-- Entry j of an input vector, read in E. -/
theorem entE_input {n : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Ext n) (F P))
    (w : Vector (Ext (F P)) n) (h : eval env v = w) (j : ℕ) (hj : j < n) :
    E3.toE (ProvableStruct.eval env v[j]) = entE w j := by
  rw [← h, ← ProvableStruct.eval_eq_eval, getElem_eval_vector _ _ _ hj]
  simp [entE, List.getD_eq_getElem?_getD, hj]

theorem prod_facB (env : Environment (F P)) (n k c : ℕ) (hk : k ≤ n) (z : Var (ProvableVector Ext n) (F P))
    (w : Vector (Ext (F P)) n) (h : eval env z = w) :
    ∏ j ∈ Finset.range n, entE (eval env (facB n k c z)) j =
      OnBytes.Slice.eqW (n - k) (tlk k (entE w)) c := by
  rw [← prod_shift_bits (entE w) n k c hk]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [facB, entE_eval_ofFn env _ j hj']
  dsimp only
  by_cases h1 : j < k
  · rw [if_pos h1, if_pos h1, toE_oneV]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : c.testBit (j - k) = true
    · rw [if_pos h2, if_pos h2]; exact entE_input env z w h j hj'
    · rw [if_neg h2, if_neg h2, toE_oneSub]; exact congrArg (1 - ·) (entE_input env z w h j hj')

theorem prod_facA (env : Environment (F P)) (m mx L k : ℕ) (hLm : L ≤ m) (hLx : L ≤ mx) (hk : k ≤ L)
    (i : Var (TIn m mx L) (F P)) (zw : Vector (Ext (F P)) m) (Xw : Vector (Ext (F P)) mx)
    (Ew : Vector (Ext (F P)) L) (hz : eval env i.z = zw) (hX : eval env i.X = Xw)
    (hE : eval env i.E = Ew) :
    ∏ j ∈ Finset.range L, entE (eval env (facA m mx L k hLm hLx i)) j =
      ∏ j ∈ Finset.range k, (entE Ew j + entE Ew j + 1 - entE zw j - entE Xw j) := by
  rw [← prod_ite_lt _ k L hk]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [facA, entE_eval_ofFn env _ j hj']
  dsimp only
  by_cases h1 : j < k
  · have eE : E3.toE (ProvableStruct.eval env i.E[(⟨j, hj'⟩ : Fin L)]) = entE Ew j :=
      entE_input env _ Ew hE j hj'
    rw [if_pos h1, if_pos h1, toE_eqFactor, eE,
      entE_input env _ zw hz j (by omega), entE_input env _ Xw hX j (by omega)]
  · rw [if_neg h1, if_neg h1, toE_oneV]

theorem term_soundness (m mx L k c d : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) (hk : k ≤ L) :
    Soundness (F P) (termMain m mx L k c d hLm hLx) (fun _ => True) (termSpec m mx L k c d) := by
  circuit_proof_start [termMain, ProdV, prodSpec, E3.Mul, mulSpec]
  obtain ⟨hz, hX, hE⟩ := h_input
  obtain ⟨hA, hB, hC, hAB, hO⟩ := h_holds
  simp only [if_pos (NeZero.pos L), if_pos (NeZero.pos m), if_pos (NeZero.pos mx)] at hA hB hC hAB hO
  rw [prod_facA env m mx L k hLm hLx hk _ input_z input_X input_E hz hX hE] at hA
  rw [prod_facB env m k c (by omega) _ input_z hz] at hB
  rw [prod_facB env mx k d (by omega) _ input_X hX] at hC
  rw [hA, hB] at hAB
  rw [hAB, hC] at hO
  unfold termSpec
  rw [← hO]

theorem term_completeness (m mx L k c d : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) : Completeness (F P) (termMain m mx L k c d hLm hLx) (fun _ => True) := by
  circuit_proof_start [termMain, ProdV, E3.Mul]

/-- **One level of the dense term**: A_k · B_k · C_k, with the eq1 products E_j = z_j · X_j given.
(L + m + mx + 2) `Mul`s. -/
def TermK (m mx L k c d : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m) (hLx : L ≤ mx)
    (hk : k ≤ L) : FormalCircuit (F P) (TIn m mx L) Ext where
  main := termMain m mx L k c d hLm hLx
  Spec := termSpec m mx L k c d
  soundness := term_soundness m mx L k c d hLm hLx hk
  completeness := term_completeness m mx L k c d hLm hLx

/-! ## The dense term -/

structure DIn (m mx : ℕ) (F : Type) where
  z : Vector (Ext F) m
  X : Vector (Ext F) mx
deriving ProvableStruct

/-- The public column of level k's boundary term, and its entry. -/
def cK (col : ℕ → ℕ) (V k : ℕ) : ℕ := (half^[k] col) (V / 2 ^ k - 1)
def dK (V k : ℕ) : ℕ := V / 2 ^ k - 1
/-- 1 if level k has a boundary term (V_k odd), else 0. -/
def oddW (V L : ℕ) : Fin L → F P := fun k => if (V / 2 ^ k.val) % 2 = 1 then 1 else 0

def pairs (m mx L : ℕ) (hLm : L ≤ m) (hLx : L ≤ mx) (i : Var (DIn m mx) (F P)) :
    Vector (Var Pair (F P)) L :=
  Vector.ofFn fun j => ⟨i.z[j.val]'(Nat.lt_of_lt_of_le j.isLt hLm),
    i.X[j.val]'(Nat.lt_of_lt_of_le j.isLt hLx)⟩

def denseMain (L m mx : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m) (hLx : L ≤ mx)
    (col : ℕ → ℕ) (V : ℕ) (i : Var (DIn m mx) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let E ← Circuit.map (pairs m mx L hLm hLx i) fun p => E3.Mul p
  let T ← Circuit.map (Vector.range L) fun k =>
    TermK m mx L (min k L) (cK col V k) (dK V k) hLm hLx (Nat.min_le_right _ _) ⟨i.z, i.X, E⟩
  DotConst L (oddW V L) T

instance denseElaborated (L m mx : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) (col : ℕ → ℕ) (V : ℕ) :
    ElaboratedCircuit (F P) (DIn m mx) Ext (denseMain L m mx hLm hLx col V) := by
  elaborate_circuit

def denseSpec (L m mx : ℕ) (col : ℕ → ℕ) (V : ℕ) (i : DIn m mx (F P)) (o : Ext (F P)) : Prop :=
  E3.toE o = denseRec L m mx (entE i.z) (entE i.X) col V

theorem eval_pair_a (env : Environment (F P)) (a b : Var Ext (F P)) :
    (ProvableStruct.eval env (⟨a, b⟩ : Var Pair (F P))).a = ProvableStruct.eval env a := by
  simp [circuit_norm, explicit_provable_type]

theorem eval_pair_b (env : Environment (F P)) (a b : Var Ext (F P)) :
    (ProvableStruct.eval env (⟨a, b⟩ : Var Pair (F P))).b = ProvableStruct.eval env b := by
  simp [circuit_norm, explicit_provable_type]

theorem dense_soundness (L m mx : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) (col : ℕ → ℕ) (V : ℕ) (hV : V < 2 ^ L) :
    Soundness (F P) (denseMain L m mx hLm hLx col V) (fun _ => True) (denseSpec L m mx col V) := by
  circuit_proof_start [denseMain, E3.Mul, mulSpec, TermK, termSpec, DotConst, dotSpec]
  obtain ⟨hz, hX⟩ := h_input
  obtain ⟨hE, hT, hD⟩ := h_holds
  have hpa : ∀ x (hx : x < L), E3.toE (ProvableStruct.eval env
      (pairs m mx L hLm hLx ⟨input_var_z, input_var_X⟩)[x]).a = entE input_z x := by
    intro x hx
    simp only [pairs, Vector.getElem_ofFn]
    rw [eval_pair_a]
    exact entE_input env _ input_z hz x (by omega)
  have hpb : ∀ x (hx : x < L), E3.toE (ProvableStruct.eval env
      (pairs m mx L hLm hLx ⟨input_var_z, input_var_X⟩)[x]).b = entE input_X x := by
    intro x hx
    simp only [pairs, Vector.getElem_ofFn]
    rw [eval_pair_b]
    exact entE_input env _ input_X hX x (by omega)
  have hEv : ∀ x (hx : x < L), entE (eval env (Vector.mapIdx
      (fun i _ => (⟨var ⟨i₀ + i * 3⟩, var ⟨i₀ + i * 3 + 1⟩, var ⟨i₀ + i * 3 + 1 + 1⟩⟩ : Var Ext (F P)))
      (pairs m mx L hLm hLx ⟨input_var_z, input_var_X⟩))) x = entE input_z x * entE input_X x := by
    intro x hx
    rw [entE, List.getD_eq_getElem _ _ (by simpa using hx), Vector.getElem_toList,
      ← getElem_eval_vector _ _ _ hx, Vector.getElem_mapIdx]
    have := hE ⟨x, hx⟩
    rw [hpa x hx, hpb x hx] at this
    rw [← this]
    simp [circuit_norm, explicit_provable_type]
  unfold denseSpec
  rw [hD, denseRec_eq_sum _ _ _ _ _ _ _ hV, ← Fin.sum_univ_def, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hT k
  rw [Vector.getElem_range] at hk
  simp only [Nat.min_eq_left (le_of_lt k.isLt)] at hk
  rw [Finset.prod_congr rfl (g := fun x => Alg.eq1 (entE input_z x) (entE input_X x))] at hk
  swap
  · intro x hx
    have hx' : x < L := by have := Finset.mem_range.mp hx; omega
    rw [entE, List.getD_eq_getElem _ _ (by simpa using hx'), Vector.getElem_toList,
      ← getElem_eval_vector _ _ _ hx', Vector.getElem_mapIdx]
    have := hE ⟨x, hx'⟩
    rw [hpa x hx', hpb x hx'] at this
    simp only [circuit_norm, explicit_provable_type] at this ⊢
    rw [this, Alg.eq1]
    ring
  rw [← getElem_eval_vector _ _ _ k.isLt, Vector.getElem_mapIdx]
  have hc : E3.toE (eval env (⟨var ⟨i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 +
      m * 3 + mx * 3 + 3⟩, var ⟨i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 + m * 3 +
      mx * 3 + 3 + 1⟩, var ⟨i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 + m * 3 +
      mx * 3 + 3 + 1 + 1⟩⟩ : Var Ext (F P))) =
      E3.toE ⟨env.get (i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 + m * 3 + mx * 3 + 3),
        env.get (i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 + m * 3 + mx * 3 + 3 + 1),
        env.get (i₀ + L * 3 + k.val * (L * 3 + (m * 3 + (mx * 3 + 6))) + L * 3 + m * 3 + mx * 3 + 3 + 1 +
          1)⟩ := by
    simp [circuit_norm, explicit_provable_type]
  rw [hc, hk]
  unfold oddW termAt pre cK dK
  by_cases ho : V / 2 ^ k.val % 2 = 1
  · rw [if_pos ho, if_pos ho, one_smul]; ring
  · rw [if_neg ho, if_neg ho, zero_smul, mul_zero]

theorem dense_completeness (L m mx : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m)
    (hLx : L ≤ mx) (col : ℕ → ℕ) (V : ℕ) :
    Completeness (F P) (denseMain L m mx hLm hLx col V) (fun _ => True) := by
  circuit_proof_start [denseMain, E3.Mul, TermK, DotConst]

/-- **The head's dense term as a circuit**: for public V < 2^L and a public column map `col`, the
output is `Dense.denseRec L m mx z X col V`; with `Align.head_dense` that is the dense sum
Σ_{v<V} ew[v] · eqW mx X v of the head claim. L (L + m + mx + 3) `Mul`s + 3 cells, about
18 · 56 ≈ 1,000 products at L = mx = 18, m = 17. -/
def DenseCirc (L m mx : ℕ) [NeZero m] [NeZero mx] [NeZero L] (hLm : L ≤ m) (hLx : L ≤ mx)
    (col : ℕ → ℕ) (V : ℕ) (hV : V < 2 ^ L) : FormalCircuit (F P) (DIn m mx) Ext where
  main := denseMain L m mx hLm hLx col V
  Spec := denseSpec L m mx col V
  soundness := dense_soundness L m mx hLm hLx col V hV
  completeness := dense_completeness L m mx hLm hLx col V

/-! ## Against the head claim -/

/-- **The circuit computes the head claim's dense sum.** For a segment g of a call that `place` lays
(length below 2^41), public V ≤ its length with V < 2^L, the column map `pos` of g, and the circuit's
point `z` reading as the call's column point `zA` reversed (lJ coordinates): the output is
Σ_{v<V} ew[v] · eqW mx X v, with `ew[v] = eqTab(zA)[pos v]` the body of `ewOf`
(`OnBytes/Model/HeadForms.lean:56`). -/
theorem dense_head {name kind : String} {asks : List OnBytes.Model.SegAsk} {fl : ℕ}
    {g : OnBytes.Model.Seg} (hg : g ∈ (OnBytes.Model.place name kind asks fl).segs)
    (hn : g.n < 2 ^ (OnBytes.Model.topBit + 1)) (L mx V : ℕ) (hV : V ≤ g.n)
    (zA : Array OnBytes.E) (hz : zA.size = (OnBytes.Model.place name kind asks fl).lJ)
    (i : DIn (OnBytes.Model.place name kind asks fl).lJ mx (F P)) (o : Ext (F P))
    (h : denseSpec L (OnBytes.Model.place name kind asks fl).lJ mx (fun v => g.pos.getD v 0) V i o)
    (hzc : ∀ j, j < (OnBytes.Model.place name kind asks fl).lJ →
      entE i.z j = OnBytes.Slice.readL zA.toList.reverse j)
    (hL : L ≤ (OnBytes.Model.place name kind asks fl).lJ) (hLx : L ≤ mx) :
    E3.toE o = ∑ v ∈ Finset.range V,
      OnBytes.Slice.readV (g.pos.map fun p => (OnBytes.Model.eqTab zA).getD p OnBytes.zeroE) v *
        OnBytes.Slice.eqW mx (entE i.X) v := by
  rw [Align.head_dense hg hn V hV zA hz mx (entE i.X) 0 (by omega) (by omega)]
  unfold denseSpec at h
  obtain ⟨s, hgn, hpos⟩ := Align.place_seg hg
  have hal := Align.aligned_columnsOf _ s (by rw [← hgn]; exact hn) V (by rw [← hgn]; exact hV) L
  rw [← hpos] at hal
  rw [h, ← dense_eq_rec L _ mx _ _ _ V hL hLx hal, denseRec, hz]
  unfold dense
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eqW_congr _ _ _ hzc]

end FlashVerify.Tables.DenseC
