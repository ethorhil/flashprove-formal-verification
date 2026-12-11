import FlashVerify.Lane.Batch.K10Step

/-!
# BX-2: the sparse maskSum circuit (the sparse in-chunk batch step)

BX-1 (`OwnBatch`) lays a `MaskStep D` (one `E3.MAdd` per mask entry, `3 D` cells) on every batched
row and carries the dense accumulator `Dc J i` from row to row. K10Step's `batch_of_sparse` showed at
spec level that rows without mask terms need no mask cells. This file is the circuit, and it goes one
step further: **only the nonzero mask entries are inputs.**

## Plan data (constants, not cells)

* `R` flagged rows (the rows with a mask contribution), `rowOf s` = the row number of flagged row `s`;
* `K` entries, `ent k = (s, J)`: entry `k` is flagged row `s` at index `J` of the mask table.

## The circuit `SparseMask R K D ent`

Inputs: `w : R` elements (the BAT chain's weight `W (rowOf s)` at each flagged row) and `v : K`
elements (entry `k`'s value, what row `rowOf s` adds at `J`). Cells: one `E3.Mul` per entry,
`p k = w (ent k).1 · v k` (**`3 K` cells**, `sparse_localLength`). Output: the `D`-entry mask vector
as **expressions** `out J = Σ_{k : (ent k).2 = J} p k` (no cells; an index no entry hits is the
constant 0). No accumulator exists, so nothing dense is carried between rows.

* `sparse_soundness` / `SparseMask.Spec`: `out J = Σ_{k at J} w (ent k).1 · v k`.
* `sparse_completeness` (no assumption).
* **`batch_of_entries`** (the upstream reading, `batch_of_sparse`'s conclusion): BAT rows over all
  `n` rows from `0, 1` (`K10.BatStep`, `hbat`), the flagged weights read from the BAT chain (`hw`),
  and the producer's tie `hcov` (at every row `i < n` and index `J`, upstream's `Row.maskSum` is the
  sum of the entries listed at `(i, J)`; so an unlisted `(i, J)` has maskSum 0: K10Step's `hfree`
  and `hMt` in one hypothesis). Then upstream's batching returns a row, and the circuit's output
  reads as its mask vector (`Out`).
* `batch_of_circuit`: the same from the circuit's spec.

## Extra inputs (BX-2 needs them; the producer owns them)

* the entry values `v k` (= `M J i` at the listed `(i, J)`), **3 cells per entry**, and their tie
  `hcov` (the `maskSum` table; K10Step's "G2 side table", not built here);
* the flagged rows' weights `w s`, **3 cells per flagged row**, read from the BAT chain at row
  `rowOf s` (`hw`); in a row-per-BAT-step layout they ride in the carried cells `C`.

## Sizes (section 4, all proved by `decide`)

Per call over `n` rows, `R` flagged rows, `K` entries, mask table `D`:
* local cells `bx2Local n K = 6 n + 3 K` (BAT steps + products; `bx2_cells`);
* input cells `bx2In n R K = 3 n + 3 + 3 R + 3 K` (targets, draw, flagged weights, entry values);
* carried cells per BAT row (the per-row width of `C`): `carry R = 9 + 3 R` (acc, weight, draw and
  the flagged weights so far), against the dense accumulator `carryDense D = 9 + 3 D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.BX2Sparse

open OnBytes OnBytes.Means
open VerifiableInference.Desc
open FlashVerify.Round (tw)
open FlashVerify.E3 (Ext toE P addV mulSpec)
open FlashVerify.Lane.Batch.OwnBatch (Fits MaskOk maskLen Ties Spec Out batch_of_spec)

/-! ## 1. Sums of elements as expressions -/

/-- The sum of a list of elements, coordinate-wise (an expression, no cells). -/
def sumV : List (Var Ext (F P)) → Var Ext (F P)
  | [] => ⟨.const 0, .const 0, .const 0⟩
  | a :: l => addV a (sumV l)

theorem toE_addV' (env : Environment (F P)) (a b : Var Ext (F P)) :
    toE (ProvableStruct.eval env (addV a b)) =
      toE (ProvableStruct.eval env a) + toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [toE, addV, circuit_norm, explicit_provable_type]

theorem toE_sumV (env : Environment (F P)) : ∀ l : List (Var Ext (F P)),
    toE (ProvableStruct.eval env (sumV l)) = (l.map fun a => toE (ProvableStruct.eval env a)).sum
  | [] => by
    apply Code.Cubic.ext <;> simp [toE, sumV, circuit_norm, explicit_provable_type]
  | a :: l => by
    simp only [sumV]
    rw [toE_addV', toE_sumV env l, List.map_cons, List.sum_cons]

/-- A sum over a filtered list is the sum of the `if`s. -/
theorem sum_filter_eq {α M : Type} [AddCommMonoid M] (p : α → Prop) [DecidablePred p] (f : α → M) :
    ∀ l : List α, ((l.filter fun a => decide (p a)).map f).sum =
      (l.map fun a => if p a then f a else 0).sum
  | [] => rfl
  | a :: l => by
    by_cases h : p a
    · rw [List.filter_cons, if_pos (decide_eq_true h)]
      simp only [List.map_cons, List.sum_cons, if_pos h, sum_filter_eq p f l]
    · rw [List.filter_cons, if_neg (show ¬ (decide (p a) = true) by simp [h])]
      simp only [List.map_cons, List.sum_cons, if_neg h, zero_add, sum_filter_eq p f l]

/-! ## 2. The circuit -/

/-- The input cells: the flagged rows' weights and the entries' values. -/
structure SparseIn (R K : ℕ) (F : Type) where
  w : Vector (Ext F) R
  v : Vector (Ext F) K
deriving ProvableStruct

/-- The entries at index `J` of the mask table (plan data). -/
def atJ {R K : ℕ} (ent : Fin K → Fin R × ℕ) (J : ℕ) : List (Fin K) :=
  (List.finRange K).filter fun k => decide ((ent k).2 = J)

/-- Entry `k`'s product operands: its flagged row's weight and its value. -/
def pairs {R K : ℕ} (ent : Fin K → Fin R × ℕ) (i : Var (SparseIn R K) (F P)) :
    Vector (Var E3.Pair (F P)) K :=
  Vector.ofFn fun k => ⟨i.w[(ent k).1], i.v[k]⟩

/-- The mask vector from the products: index `J` is the sum of the products listed at `J`. -/
def outOf {R K : ℕ} (D : ℕ) (ent : Fin K → Fin R × ℕ) (ps : Vector (Var Ext (F P)) K) :
    Vector (Var Ext (F P)) D :=
  Vector.ofFn fun J => sumV ((atJ ent J.val).map fun k => ps[k])

def sparseMain (R K D : ℕ) (ent : Fin K → Fin R × ℕ) (i : Var (SparseIn R K) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext D) (F P)) := do
  let ps ← Circuit.map (pairs ent i) fun p => E3.Mul p
  return outOf D ent ps

instance sparseElab (R K D : ℕ) (ent : Fin K → Fin R × ℕ) :
    ElaboratedCircuit (F P) (SparseIn R K) (ProvableVector Ext D) (sparseMain R K D ent) := by
  elaborate_circuit

/-- **The spec**: index `J` of the output is the sum, over the entries listed at `J`, of the
flagged row's weight times the entry's value. -/
def sparseSpec (R K D : ℕ) (ent : Fin K → Fin R × ℕ) (i : SparseIn R K (F P))
    (o : ProvableVector Ext D (F P)) : Prop :=
  ∀ J (hJ : J < D), toE o[J] = ((atJ ent J).map fun k => toE i.w[(ent k).1] * toE i.v[k]).sum

theorem toE_out {R K D : ℕ} (ent : Fin K → Fin R × ℕ) (env : Environment (F P))
    (ps : Vector (Var Ext (F P)) K) (J : ℕ) (hJ : J < D) :
    toE ((eval env (outOf D ent ps : Var (ProvableVector Ext D) (F P)) :
      ProvableVector Ext D (F P))[J]) =
      ((atJ ent J).map fun k => toE (ProvableStruct.eval env ps[k])).sum := by
  rw [← getElem_eval_vector env _ J hJ, ProvableStruct.eval_eq_eval]
  simp only [outOf, Vector.getElem_ofFn]
  rw [toE_sumV, List.map_map]
  rfl

theorem eval_at {m : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Ext m) (F P))
    (x : ProvableVector Ext m (F P)) (h : eval env v = x) (i : Fin m) :
    ProvableStruct.eval env v[i.val] = x[i.val] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem eval_pa (env : Environment (F P)) (a b : Var Ext (F P)) :
    (ProvableStruct.eval env (⟨a, b⟩ : Var E3.Pair (F P))).a = ProvableStruct.eval env a := by
  simp [circuit_norm, explicit_provable_type]

theorem eval_pb (env : Environment (F P)) (a b : Var Ext (F P)) :
    (ProvableStruct.eval env (⟨a, b⟩ : Var E3.Pair (F P))).b = ProvableStruct.eval env b := by
  simp [circuit_norm, explicit_provable_type]

theorem sparse_soundness (R K D : ℕ) (ent : Fin K → Fin R × ℕ) :
    GeneralFormalCircuit.Soundness (F P) (sparseMain R K D ent) (fun _ _ => True)
      (fun i o _ => sparseSpec R K D ent i o) := by
  circuit_proof_start [sparseMain, E3.Mul, mulSpec]
  obtain ⟨hw, hv⟩ := h_input
  intro J hJ
  rw [toE_out]
  congr 1
  apply List.map_congr_left
  intro k _
  dsimp only
  have hk := h_holds k
  simp only [pairs, Vector.getElem_ofFn, eval_pa, eval_pb, Fin.getElem_fin] at hk
  rw [eval_at env input_var_w input_w hw (ent k).1, eval_at env input_var_v input_v hv k] at hk
  try simp only [Fin.getElem_fin]
  refine Eq.trans ?_ hk
  rw [Vector.getElem_mapIdx]
  simp [circuit_norm, explicit_provable_type]

theorem sparse_completeness (R K D : ℕ) (ent : Fin K → Fin R × ℕ) :
    GeneralFormalCircuit.Completeness (F P) (sparseMain R K D ent) (fun _ _ _ => True)
      (fun _ _ _ => True) := by
  circuit_proof_start [sparseMain, E3.Mul]

/-- **BX-2: the sparse mask step.** One `E3.Mul` per listed entry; the mask vector as sums. -/
def SparseMask (R K D : ℕ) (ent : Fin K → Fin R × ℕ) :
    GeneralFormalCircuit (F P) (SparseIn R K) (ProvableVector Ext D) where
  main := sparseMain R K D ent
  Assumptions _ _ := True
  Spec i o _ := sparseSpec R K D ent i o
  soundness := sparse_soundness R K D ent
  completeness := sparse_completeness R K D ent

/-- **`3 K` cells** (one `Mul` per entry; the output is expressions). -/
theorem sparse_localLength (R K D : ℕ) (ent : Fin K → Fin R × ℕ) (i : Var (SparseIn R K) (F P)) :
    (SparseMask R K D ent).localLength i = 3 * K := by
  simp only [SparseMask, circuit_norm]
  all_goals ring

/-- The spec as a sum over all entries. -/
theorem out_of_spec {R K D : ℕ} {ent : Fin K → Fin R × ℕ} {i : SparseIn R K (F P)}
    {o : ProvableVector Ext D (F P)} (h : sparseSpec R K D ent i o) (J : ℕ) (hJ : J < D) :
    toE o[J] = ∑ k, if (ent k).2 = J then toE i.w[(ent k).1] * toE i.v[k] else 0 := by
  rw [h J hJ, atJ, sum_filter_eq, Fin.sum_univ_def]

/-! ## 3. The upstream reading -/

/-- The BAT chain's weights are the powers of the draw. -/
theorem pow_of_bat {n : ℕ} (xc : Ext (F P)) (A W T : ℕ → Ext (F P))
    (hbat : ∀ i < n, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hW0 : toE (W 0) = 1) : ∀ i ≤ n, toE (W i) = toE xc ^ i := by
  intro i
  induction i with
  | zero => intro _; rw [hW0, pow_zero]
  | succ i ih =>
    intro h
    have h1 : toE (W (i + 1)) = toE (W i) * toE xc := (hbat i (by omega)).2
    rw [h1, ih (by omega), pow_succ]

/-- **The sparse Horner sum.** If every row's value at `J` is the sum of the entries listed at
`(row, J)`, the Horner sum over the rows is the sum over the entries at `J` of `y^row · value`. -/
theorem horner_sparse {Kt : Type} [CommRing Kt] (n : ℕ) (y : Kt) (Mf : ℕ → Kt) {R K : ℕ}
    (rowOf : Fin R → ℕ) (ent : Fin K → Fin R × ℕ) (J : ℕ) (v : Fin K → Kt)
    (hr : ∀ s, rowOf s < n)
    (hc : ∀ i < n, Mf i = ∑ k, if rowOf (ent k).1 = i ∧ (ent k).2 = J then v k else 0) :
    hornerSum y ((List.range n).map Mf) =
      ∑ k, if (ent k).2 = J then y ^ rowOf (ent k).1 * v k else 0 := by
  rw [hornerSum_eq_sum]
  simp only [List.length_map, List.length_range]
  have e : ((List.range n).map fun i => y ^ i * ((List.range n).map Mf).getD i 0) =
      (List.range n).map fun i => y ^ i * Mf i := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [e, ← List.map_coe_finRange_eq_range, List.map_map, ← Fin.sum_univ_def]
  have e2 : ∀ i : Fin n, y ^ (i : ℕ) * Mf i =
      ∑ k, if rowOf (ent k).1 = i ∧ (ent k).2 = J then y ^ (i : ℕ) * v k else 0 := by
    intro i
    rw [hc i i.isLt, Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  have inner : ∀ k : Fin K,
      (∑ i : Fin n, if rowOf (ent k).1 = i ∧ (ent k).2 = J then y ^ (i : ℕ) * v k else 0) =
        if (ent k).2 = J then y ^ rowOf (ent k).1 * v k else 0 := by
    intro k
    by_cases hJ : (ent k).2 = J
    · rw [if_pos hJ, Finset.sum_eq_single (⟨rowOf (ent k).1, hr _⟩ : Fin n)]
      · simp [hJ]
      · intro b _ hb
        exact if_neg (by rintro ⟨h1, _⟩; exact hb (Fin.ext h1.symm))
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hJ]
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by rintro ⟨_, h2⟩; exact hJ h2)
  calc ∑ i : Fin n, ((fun i => y ^ i * Mf i) ∘ Fin.val) i
      = ∑ i : Fin n, ∑ k, (if rowOf (ent k).1 = i ∧ (ent k).2 = J then y ^ (i : ℕ) * v k
          else 0) := Finset.sum_congr rfl (fun i _ => e2 i)
    _ = ∑ k, ∑ i : Fin n, (if rowOf (ent k).1 = i ∧ (ent k).2 = J then y ^ (i : ℕ) * v k
          else 0) := Finset.sum_comm
    _ = ∑ k, if (ent k).2 = J then y ^ rowOf (ent k).1 * v k else 0 :=
          Finset.sum_congr rfl (fun k _ => inner k)

/-- **The batching from the sparse entries** (`batch_of_sparse`'s conclusion). BAT rows over all
`n` rows from `0, 1`; the flagged weights `w s` read from the BAT chain at row `rowOf s`; the
producer's tie `hcov` (upstream's `maskSum` at every `(i, J)` is the sum of the entries listed
there); the output `outD J` the sum over the entries at `J` of weight times value. Then upstream's
batching returns a row, and `A n`, `outD` read as its target and mask vector. -/
theorem batch_of_entries {S : Statement} {g : Nat} {input : RunInput} {x : E}
    (hF : Fits S g input) (hM : MaskOk S input) {R K : ℕ}
    (rowOf : Fin R → ℕ) (ent : Fin K → Fin R × ℕ)
    (xc : Ext (F P)) (A W T : ℕ → Ext (F P))
    (hbat : ∀ i < input.rows.size, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hx : toE xc = tw x) (hT : ∀ i (h : i < input.rows.size), toE (T i) = tw input.rows[i].target)
    (w : Fin R → Cb.Gl.E) (hr : ∀ s, rowOf s < input.rows.size)
    (hw : ∀ s, w s = toE (W (rowOf s))) (v : Fin K → Cb.Gl.E)
    (hcov : ∀ i (h : i < input.rows.size), ∀ J < maskLen input,
      input.rows[i].maskSum Model.Reading.gl S input.layout oneE J =
        ∑ k, if rowOf (ent k).1 = i ∧ (ent k).2 = J then v k else 0)
    (outD : ℕ → Cb.Gl.E)
    (hout : ∀ J < maskLen input, outD J = ∑ k, if (ent k).2 = J then w (ent k).1 * v k else 0) :
    ∃ row, Own.batch S g input x = some row ∧ Out input row (toE (A input.rows.size)) outD := by
  have hpow := pow_of_bat (n := input.rows.size) xc A W T hbat hW0
  let M : ℕ → ℕ → Cb.Gl.E := fun J i =>
    if h : i < input.rows.size then input.rows[i].maskSum Model.Reading.gl S input.layout oneE J
    else 0
  have ht : Ties S input x (toE xc) (fun i => toE (T i)) M := by
    refine ⟨hx, hT, fun J _ i h => ?_⟩
    simp only [M]
    rw [dif_pos h]
  refine batch_of_spec hF hM ht ⟨?_, fun J hJ => ?_⟩
  · have e := K10.horner_chain (toE xc) ((List.range input.rows.size).map fun i => toE (T i))
      (fun i => toE (A i)) (fun i => toE (W i)) (fun i => toE (T i))
      (fun i hi => hbat i (by simpa using hi)) (fun i hi => by simp)
    simp only [List.length_map, List.length_range] at e
    rw [e, hA0, hW0, zero_add, one_mul]
  · rw [hout J hJ, horner_sparse input.rows.size (toE xc) (M J) rowOf ent J v hr
      (fun i hi => by simp only [M]; rw [dif_pos hi]; exact hcov i hi J hJ)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hw (ent k).1, hpow (rowOf (ent k).1) (le_of_lt (hr (ent k).1))]

/-- **From the circuit's spec**: with `D = maskLen`, the circuit's output reads as upstream's
batched row's mask vector. -/
theorem batch_of_circuit {S : Statement} {g : Nat} {input : RunInput} {x : E}
    (hF : Fits S g input) (hM : MaskOk S input) {R K D : ℕ}
    (rowOf : Fin R → ℕ) (ent : Fin K → Fin R × ℕ) (hD : D = maskLen input)
    (xc : Ext (F P)) (A W T : ℕ → Ext (F P))
    (hbat : ∀ i < input.rows.size, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hx : toE xc = tw x) (hT : ∀ i (h : i < input.rows.size), toE (T i) = tw input.rows[i].target)
    (i : SparseIn R K (F P)) (o : ProvableVector Ext D (F P)) (hs : sparseSpec R K D ent i o)
    (hr : ∀ s, rowOf s < input.rows.size) (hw : ∀ s, toE i.w[s] = toE (W (rowOf s)))
    (hcov : ∀ r (h : r < input.rows.size), ∀ J < maskLen input,
      input.rows[r].maskSum Model.Reading.gl S input.layout oneE J =
        ∑ k, if rowOf (ent k).1 = r ∧ (ent k).2 = J then toE i.v[k] else 0) :
    ∃ row, Own.batch S g input x = some row ∧
      Out input row (toE (A input.rows.size)) (fun J => if h : J < D then toE o[J] else 0) :=
  batch_of_entries hF hM rowOf ent xc A W T hbat hA0 hW0 hx hT (fun s => toE i.w[s]) hr hw
    (fun k => toE i.v[k]) hcov _ (fun J hJ => by
      dsimp only
      rw [dif_pos (show J < D by omega)]
      exact out_of_spec hs J _)

/-! ## 4. Sizes

`bx2Local`: local cells of one call (n BAT steps, 6 each, and one `Mul` per entry);
`bx2In`: its input cells (targets, the draw, the flagged weights, the entries' values);
`carry R`: carried cells per BAT row when the call is laid as one row per BAT step (acc, weight,
draw, and the flagged rows' weights so far); `carryDense D`: the same with BX-1's dense accumulator;
`denseIn n D`: BX-1 with its inputs (`n (6 + 3 D)` local, `n (11 + 6 D)` inputs, as priced for
K12-C0). -/

def bx2Local (n K : ℕ) : ℕ := 6 * n + 3 * K
def bx2In (n R K : ℕ) : ℕ := 3 * n + 3 + 3 * R + 3 * K
def carry (R : ℕ) : ℕ := 9 + 3 * R
def carryDense (D : ℕ) : ℕ := 9 + 3 * D
def denseIn (n D : ℕ) : ℕ := n * (17 + 9 * D)

/-- **The local cells of one call, from the circuits**: `n` BAT steps and one BX-2 step. -/
theorem bx2_cells (n R K D : ℕ) (ent : Fin K → Fin R × ℕ) (b : Var K10.BatIn (F P))
    (i : Var (SparseIn R K) (F P)) :
    n * K10.BatStep.localLength b + (SparseMask R K D ent).localLength i = bx2Local n K := by
  rw [K10.bat_localLength, sparse_localLength, bx2Local]
  ring

/-- K10's plan: `R` flagged rows, each with all `D` entries (entry `k` = row `k / D`, index
`k % D`). -/
def rowsPlan (R D : ℕ) (k : Fin (R * D)) : Fin R × ℕ :=
  (⟨k.val / D, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm R D))⟩, k.val % D)

/-- **A K10 link** (n = 3,295 BAT rows, D = 8,192, the estimated m = 8 flagged rows with all
entries, so K = 65,536): 216,378 local cells (= K10Step's `sparseCells`), 206,520 input cells,
9 + 24 = 33 carried cells per row (dense: 24,585); BX-1 with inputs: 242,989,775 cells. -/
theorem k10_link : bx2Local 3295 (8 * 8192) = 216378 ∧ bx2In 3295 8 (8 * 8192) = 206520 ∧
    carry 8 = 33 ∧ carryDense 8192 = 24585 ∧ denseIn 3295 8192 = 242989775 ∧
    bx2Local 3295 (8 * 8192) = K10Step.sparseCells 3295 8 8192 := by
  decide

/-- **K12 key:c1:p5's BAT** (n = 981, D = 65,536): BX-1 with inputs is 578,634,021 cells (the
lead's 579M), dense carry 196,617 cells per row. Under BX-2 the call is `8,832 + 3 R + 6 K`
cells, whatever the support; the carry is `9 + 3 R` (at most 2,952 with every row flagged). -/
theorem k12_p5 : denseIn 981 65536 = 578634021 ∧ carryDense 65536 = 196617 ∧ carry 981 = 2952 ∧
    (∀ R K, bx2Local 981 K + bx2In 981 R K = 8832 + 3 * R + 6 * K) := by
  refine ⟨by decide, by decide, by decide, fun R K => ?_⟩
  unfold bx2Local bx2In
  ring

/-- Every row flagged with every entry (K = n D): BX-2 still saves the accumulator inputs. -/
theorem k12_p5_dense : bx2Local 981 (981 * 65536) + bx2In 981 981 (981 * 65536) = 385756671 := by
  decide

end FlashVerify.Lane.Batch.BX2Sparse
