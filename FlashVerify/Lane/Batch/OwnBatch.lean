import FlashVerify.Lane.Batch.K10
import FlashVerify.Lane.Batch.OwnBatchFits

/-!
# BX-1: one call of upstream's `Own.batch`, cell-level spec (shared by K10 and K12)

Upstream (read-only, pinned `9e2bdd8f`): `Johnson/Desc/Own/Batch.lean` (`Own.batch`: the rows of a
group, in order, become one row: the sum of `x^i` times row `i`), called by
`First/Close/Closing.lean:131-138` (`bat`, K10) and, through `H2K.batE`, by K12's `batJ`. Laws used,
not re-proved: `combine_mask_sum`, `combine_main_sum`, `combine_kept_all`
(`First/Close/Law/BatVector.lean`), `addToGroupRow_target` (through `K10.batch_target`),
`batch_returns` (re-proved without Honest imports in `OwnBatchFits.lean`), `batch_agrees` (`rfl`).

**No streaming** (CS-0, contract 16.2 rule 0): one call lies inside one chunk, never cut inside.
The cells of one call: the draw `x`, per row `i` its target `T i` and, per index `J` of the group's
mask table, what row `i` adds there `M J i` (upstream's `Row.maskSum` at weight 1); out: the
batched row's target `outT` and mask vector `outD J`. The batched row's main form `c` and kept forms
are not cells: they are recipes (FV-1/FV-2); `batch_main`/`batch_kept` read them entry by entry.

## Interface (exported names and what they guarantee)

* `Fits S g input`: the batching returns a row at every draw. A fact on shapes only (upstream: no
  refusal of `Own.batch` reads a coefficient, a target or x). `fits_of_rowIn`: from upstream's
  `GroupOk`/`RowIn` (facts that name no x and no value).
* `MaskOk S input`: `combine_mask_sum`'s premises (mask blocks aligned; rows fit; mask terms cover).
* `maskLen input = 2^(h + logEllZk)`: the length of the group's mask table.
* `Ties S input x xv T M`: the input cells read as upstream's values (`xv = tw x`, `T i` = row `i`'s
  target, `M J i` = row `i`'s `maskSum` at `J`).
* `Spec n D xv T M outT outD`: **the cell-level spec**: `outT = Σ xv^i T i`, and for `J < D`,
  `outD J = Σ xv^i M J i` (as `hornerSum` over rows `0 … n-1`).
* `Out input row outT outD`: the output cells read as `row.target` and `row.d[J]`, `J < maskLen`.
* **`spec_iff_of_batch`**: if `Own.batch S g input x = some row` (and `MaskOk`, `Ties`), then
  `Spec ↔ Out row`.
* **`spec_iff`**: under `Fits`, `MaskOk`, `Ties`:
  `Spec ↔ ∃ row, Own.batch S g input x = some row ∧ Out input row outT outD`.
  This is what K10-1 (`Guards`: `BatMeans … Own.batch … = some row`), K12-2 (`Routing`) and K12-5
  (`BatchResult`) cite.
* `batch_of_spec` (soundness, the `→` of `spec_iff`) and `spec_of_batch` (completeness: the honest
  outputs `tw row.target`, `tw row.d[J]` meet `Spec`).
* `batch_main`, `batch_kept`: the batched row's main form and kept forms, entry by entry (for the
  recipes); `batch_main` asks `MainBlocksOk` and `RowFits`.

**The circuit** (section 3): a BX row = `K10.BatStep` (6 cells) + `MaskStep D` (one `E3.MAdd` per
mask entry, 3 D cells): `row_cells` = 6 + 3 D, **proved** (from `localLength`); a call over `n` rows
is `n (6 + 3 D)` cells (n BX rows). `mask_soundness`/`mask_completeness` (under `True`), with
`K10.bat_soundness`/`bat_completeness`; `chain_spec`: the chain from `0, 1, 0` meets `Spec`;
**`batch_of_chain`**: with `Fits`, `MaskOk`, `Ties`, the last cells read as upstream's batched row.

Not here: why `Fits`/`MaskOk` hold for a given group (statement facts the carried state must keep:
K9's door, K12's front); the cells `M J i` (what each row adds at `J`) and their tie `Ties.mask`
(the producer's, K10-C's priced `maskSum` table); `Fits` from one evaluation (that a refusal reads
no draw is upstream's note, not proved here).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.OwnBatch

open OnBytes OnBytes.Means
open VerifiableInference.Desc
open FlashVerify.Round (tw tw_zero tw_one)

/-! ## 1. The spec -/

/-- **The batching returns a row at every draw** (a fact on shapes). -/
def Fits (S : Statement) (g : Nat) (input : RunInput) : Prop :=
  ∀ y : E, ∃ row, Own.batch S g input y = some row

/-- `Fits` from upstream's facts on the group and its rows, which name no draw and no value. -/
theorem fits_of_rowIn {S : Statement} {G : Group} {L : GroupLayout} {g : Nat} {rows : Array Row}
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L) (hOk : GroupOk S G)
    (hr : ∀ r ∈ rows.toList, RowIn S G r) : Fits S g ⟨L, rows⟩ :=
  fun y => OwnBatchFits.batch_returns g rows y hG hL hOk hr

/-- The premises of upstream's mask law (`combine_mask_sum`). -/
def MaskOk (S : Statement) (input : RunInput) : Prop :=
  MaskBlocksOk S input.layout ∧ ∀ r ∈ input.rows.toList, RowFits S r ∧ MaskFits S input.layout r

/-- The length of the group's mask table. -/
def maskLen (input : RunInput) : Nat := 2 ^ (input.layout.h + input.layout.logEllZk)

/-- **The input cells read as upstream's values**: the draw, each row's target, and what each row
adds at each index of the mask table (`Row.maskSum` at weight 1). -/
structure Ties (S : Statement) (input : RunInput) (x : E) (xv : Cb.Gl.E) (T : ℕ → Cb.Gl.E)
    (M : ℕ → ℕ → Cb.Gl.E) : Prop where
  draw : xv = tw x
  target : ∀ i (h : i < input.rows.size), T i = tw input.rows[i].target
  mask : ∀ J < maskLen input, ∀ i (h : i < input.rows.size),
    M J i = input.rows[i].maskSum Model.Reading.gl S input.layout oneE J

/-- **The cell-level spec of one batching** over `n` rows and `D` mask entries. -/
def Spec (n D : Nat) (xv : Cb.Gl.E) (T : ℕ → Cb.Gl.E) (M : ℕ → ℕ → Cb.Gl.E) (outT : Cb.Gl.E)
    (outD : ℕ → Cb.Gl.E) : Prop :=
  outT = hornerSum xv ((List.range n).map T) ∧
    ∀ J < D, outD J = hornerSum xv ((List.range n).map (M J))

/-- The output cells read as the batched row's target and mask vector. -/
def Out (input : RunInput) (row : GroupRow) (outT : Cb.Gl.E) (outD : ℕ → Cb.Gl.E) : Prop :=
  outT = tw row.target ∧ ∀ J < maskLen input, outD J = tw (row.d.getD J zeroE)

/-! ## 2. The theorems -/

theorem range_map_eq {α : Type} (n : Nat) (T : ℕ → α) (l : List α) (hl : l.length = n)
    (h : ∀ i (hi : i < n), T i = l[i]'(by omega)) : (List.range n).map T = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 _
    simp only [List.getElem_map, List.getElem_range]
    exact h i (by simpa using h1)

/-- **At a batching that returns `row`, the spec holds just if the output cells read as `row`.** -/
theorem spec_iff_of_batch {S : Statement} {g : Nat} {input : RunInput} {x : E} {row : GroupRow}
    {xv : Cb.Gl.E} {T : ℕ → Cb.Gl.E} {M : ℕ → ℕ → Cb.Gl.E} {outT : Cb.Gl.E} {outD : ℕ → Cb.Gl.E}
    (h : Own.batch S g input x = some row) (hM : MaskOk S input) (ht : Ties S input x xv T M) :
    Spec input.rows.size (maskLen input) xv T M outT outD ↔ Out input row outT outD := by
  have eT : (List.range input.rows.size).map T = input.rows.toList.map (fun r => tw r.target) :=
    range_map_eq _ _ _ (by simp) (fun i hi => by rw [ht.target i hi]; simp)
  have eM : ∀ J < maskLen input, (List.range input.rows.size).map (M J) =
      input.rows.toList.map (fun r => r.maskSum Model.Reading.gl S input.layout oneE J) :=
    fun J hJ => range_map_eq _ _ _ (by simp) (fun i hi => by rw [ht.mask J hJ i hi]; simp)
  have bT := K10.batch_target S g input x row h
  have bM := fun J (hJ : J < maskLen input) => K10.batch_mask S g input x row h hM.1 hM.2 J hJ
  unfold Spec Out
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, ht.draw, eT, bT], fun J hJ => by rw [h2 J hJ, ht.draw, eM J hJ, bM J hJ]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, ht.draw, eT, bT], fun J hJ => by rw [h2 J hJ, ht.draw, eM J hJ, bM J hJ]⟩

/-- **The spec of one batching**: under `Fits`, `MaskOk` and `Ties`, the cell-level spec holds just
if upstream's batching returns a row and the output cells read as it. -/
theorem spec_iff {S : Statement} {g : Nat} {input : RunInput} {x : E}
    {xv : Cb.Gl.E} {T : ℕ → Cb.Gl.E} {M : ℕ → ℕ → Cb.Gl.E} {outT : Cb.Gl.E} {outD : ℕ → Cb.Gl.E}
    (hF : Fits S g input) (hM : MaskOk S input) (ht : Ties S input x xv T M) :
    Spec input.rows.size (maskLen input) xv T M outT outD ↔
      ∃ row, Own.batch S g input x = some row ∧ Out input row outT outD := by
  obtain ⟨row, h⟩ := hF x
  rw [spec_iff_of_batch h hM ht]
  constructor
  · exact fun ho => ⟨row, h, ho⟩
  · rintro ⟨row', h', ho⟩
    obtain rfl := Option.some.inj (h.symm.trans h')
    exact ho

/-- Soundness: the spec gives upstream's batched row, read by the output cells. -/
theorem batch_of_spec {S : Statement} {g : Nat} {input : RunInput} {x : E}
    {xv : Cb.Gl.E} {T : ℕ → Cb.Gl.E} {M : ℕ → ℕ → Cb.Gl.E} {outT : Cb.Gl.E} {outD : ℕ → Cb.Gl.E}
    (hF : Fits S g input) (hM : MaskOk S input) (ht : Ties S input x xv T M)
    (hs : Spec input.rows.size (maskLen input) xv T M outT outD) :
    ∃ row, Own.batch S g input x = some row ∧ Out input row outT outD :=
  (spec_iff hF hM ht).1 hs

/-- Completeness: the honest outputs (upstream's row read in the field) meet the spec. -/
theorem spec_of_batch {S : Statement} {g : Nat} {input : RunInput} {x : E} {row : GroupRow}
    {xv : Cb.Gl.E} {T : ℕ → Cb.Gl.E} {M : ℕ → ℕ → Cb.Gl.E}
    (h : Own.batch S g input x = some row) (hM : MaskOk S input) (ht : Ties S input x xv T M) :
    Spec input.rows.size (maskLen input) xv T M (tw row.target) (fun J => tw (row.d.getD J zeroE)) :=
  (spec_iff_of_batch h hM ht).2 ⟨rfl, fun _ _ => rfl⟩

/-- The batched row's main form, at every index of the group's main table (for the recipe `c`). -/
theorem batch_main {S : Statement} {g : Nat} {input : RunInput} {x : E} {row : GroupRow}
    (h : Own.batch S g input x = some row) (hL : MainBlocksOk S input.layout)
    (hr : ∀ r ∈ input.rows.toList, RowFits S r) (J : Nat) :
    tw (row.c.entry J) = hornerSum (tw x) (input.rows.toList.map fun r =>
      r.mainSum Model.Reading.gl S input.layout oneE J) :=
  combine_main_sum Model.Reading.gl S g input x row h hL hr J

/-- The batched row's kept forms, at every oracle message and entry (for the recipe of `kept`). -/
theorem batch_kept {S : Statement} {g : Nat} {input : RunInput} {x : E} {row : GroupRow}
    (h : Own.batch S g input x = some row) (hr : ∀ r ∈ input.rows.toList, RowFits S r)
    (o idx : Nat) :
    keptSum Model.Reading.gl o idx row.kept.toList = hornerSum (tw x) (input.rows.toList.map fun r =>
      keptWeight (K := Cb.Gl.E) input.layout o * tw (r.coefficient o .main idx)) :=
  combine_kept_all Model.Reading.gl S g input x row h hr o idx

/-! ## 3. The circuit (phase 2)

One batching over `n` rows and `D = maskLen` mask entries is `n` **BX rows**, row `i` reading cells
`i` and writing cells `i + 1`:
* `K10.BatStep` (6 cells, `K10.bat_localLength`): `A (i+1) = A i + W i · T i`, `W (i+1) = W i · x`;
* `MaskStep D` (3 D cells, `mask_localLength`): for every `J < D`,
  `Dc J (i+1) = Dc J i + W i · M J i` (one `E3.MAdd` per entry, the same weight `W i`).
From `A 0 = 0`, `W 0 = 1`, `Dc J 0 = 0` the last cells meet `Spec` (`chain_spec`), so by `spec_iff`
they read as upstream's batched row (`batch_of_chain`). Cells per call: `n · (6 + 3 D)`
(`row_cells`, proved per row). The cells `M J i` (what row `i` adds at `J`, `Ties.mask`) are the
producer's (K10-C's priced `maskSum` table); they are not computed here. -/

section Circuit
open FlashVerify.E3 (Ext toE P Triple MAdd maddSpec)

theorem eval_at {m : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Triple m) (F P))
    (x : ProvableVector Triple m (F P)) (h : eval env v = x) (i : Fin m) :
    ProvableStruct.eval env v[i.val] = x[i.val] := by
  rw [← h, eval_vector]; simp [ProvableStruct.eval_eq_eval]

/-- The mask half of a BX row: one `MAdd` per entry. The caller puts the row's weight `W i` as the
`s` of every triple, the accumulator `Dc J i` as `a`, and `M J i` as `x`. -/
def maskMain (D : ℕ) (xs : Var (ProvableVector Triple D) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext D) (F P)) :=
  Circuit.map xs fun t => MAdd t

instance maskElaborated (D : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector Triple D) (ProvableVector Ext D) (maskMain D) := by
  elaborate_circuit

/-- Every entry is `a + s · x`. -/
def maskSpec (D : ℕ) (xs : ProvableVector Triple D (F P)) (ys : ProvableVector Ext D (F P)) :
    Prop :=
  ∀ J : Fin D, maddSpec xs[J] ys[J]

theorem mask_soundness (D : ℕ) : Soundness (F P) (maskMain D) (fun _ => True) (maskSpec D) := by
  circuit_proof_start [maskMain, MAdd, maddSpec]
  intro J
  have e := eval_at env input_var input h_input J
  have h := h_holds J
  rw [e] at h
  unfold maddSpec
  simp only [Fin.getElem_fin]
  rw [← h]
  rw [← getElem_eval_vector, Vector.getElem_mapIdx]
  simp [circuit_norm, explicit_provable_type]

theorem mask_completeness (D : ℕ) : Completeness (F P) (maskMain D) (fun _ => True) := by
  circuit_proof_start [maskMain, MAdd]

/-- **The mask half of a BX row.** -/
def MaskStep (D : ℕ) : FormalCircuit (F P) (ProvableVector Triple D) (ProvableVector Ext D) where
  main := maskMain D
  Spec := maskSpec D
  soundness := mask_soundness D
  completeness := mask_completeness D

/-- `3 D` cells. -/
theorem mask_localLength (D : ℕ) (xs : Var (ProvableVector Triple D) (F P)) :
    (MaskStep D).localLength xs = D * 3 := by
  simp only [MaskStep, circuit_norm]

/-- **A BX row: `6 + 3 D` cells.** -/
theorem row_cells (D : ℕ) (b : Var K10.BatIn (F P)) (xs : Var (ProvableVector Triple D) (F P)) :
    K10.BatStep.localLength b + (MaskStep D).localLength xs = 6 + 3 * D := by
  rw [K10.bat_localLength, mask_localLength]; ring

/-- **The chain of BX rows meets the spec.** `A, W, T`: BatStep's cells (acc, weight, target),
`xc` the draw; `Dc J`, `M J`: entry `J`'s accumulator and what each row adds there. -/
theorem chain_spec (n D : ℕ) (xc : Ext (F P)) (A W T : ℕ → Ext (F P)) (Dc M : ℕ → ℕ → Ext (F P))
    (hbat : ∀ i < n, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hmask : ∀ i < n, ∀ J < D, maddSpec ⟨Dc J i, W i, M J i⟩ (Dc J (i + 1)))
    (hD0 : ∀ J < D, toE (Dc J 0) = 0) :
    Spec n D (toE xc) (fun i => toE (T i)) (fun J i => toE (M J i)) (toE (A n))
      (fun J => toE (Dc J n)) := by
  unfold Spec
  refine ⟨?_, fun J hJ => ?_⟩
  · have e := K10.horner_chain (toE xc) ((List.range n).map fun i => toE (T i))
      (fun i => toE (A i)) (fun i => toE (W i)) (fun i => toE (T i))
      (fun i hi => hbat i (by simpa using hi))
      (fun i hi => by simp)
    simp only [List.length_map, List.length_range] at e
    rw [e, hA0, hW0, zero_add, one_mul]
  · show toE (Dc J n) = hornerSum (toE xc) ((List.range n).map fun i => toE (M J i))
    have e := K10.horner_chain (toE xc) ((List.range n).map fun i => toE (M J i))
      (fun i => toE (Dc J i)) (fun i => toE (W i)) (fun i => toE (M J i))
      (fun i hi => ⟨hmask i (by simpa using hi) J hJ, (hbat i (by simpa using hi)).2⟩)
      (fun i hi => by simp)
    simp only [List.length_map, List.length_range] at e
    rw [e, hD0 J hJ, hW0, zero_add, one_mul]

/-- **Soundness of the circuit**: BX rows over the group's rows, from `0, 1, 0`, at input cells that
read as upstream's values (`Ties`), under `Fits` and `MaskOk`: upstream's batching returns a row,
and the last cells read as its target and its mask vector. -/
theorem batch_of_chain {S : Statement} {g : Nat} {input : RunInput} {x : E}
    (hF : Fits S g input) (hM : MaskOk S input)
    (xc : Ext (F P)) (A W T : ℕ → Ext (F P)) (Dc M : ℕ → ℕ → Ext (F P))
    (hbat : ∀ i < input.rows.size, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hmask : ∀ i < input.rows.size, ∀ J < maskLen input,
      maddSpec ⟨Dc J i, W i, M J i⟩ (Dc J (i + 1)))
    (hD0 : ∀ J < maskLen input, toE (Dc J 0) = 0)
    (ht : Ties S input x (toE xc) (fun i => toE (T i)) (fun J i => toE (M J i))) :
    ∃ row, Own.batch S g input x = some row ∧
      Out input row (toE (A input.rows.size)) (fun J => toE (Dc J input.rows.size)) :=
  batch_of_spec hF hM ht (chain_spec _ _ xc A W T Dc M hbat hA0 hW0 hmask hD0)

/-- `MaskStep`'s spec, entry by entry, in the shape `chain_spec` asks. -/
theorem maskSpec_at {D : ℕ} {xs : ProvableVector Triple D (F P)} {ys : ProvableVector Ext D (F P)}
    (h : maskSpec D xs ys) (J : ℕ) (hJ : J < D) :
    toE ys[J] = toE xs[J].a + toE xs[J].s * toE xs[J].x :=
  h ⟨J, hJ⟩

end Circuit

end FlashVerify.Lane.Batch.OwnBatch
