import FlashVerify.Lane.Batch.K10Seq
import FlashVerify.Lane.Batch.MaskCarryK2

/-!
# K10-C, part 2: the sparse `maskSum` table (spec level) and its price

BX-1's circuit (`OwnBatch.chain_spec`, `batch_of_chain`) lays a `MaskStep D` (3 D cells) on every
batched row. K10Seq's `swRows_req_maskFree` shows that every row a first-chain switch lays is
mask-free, so at those rows `M J i = 0` (`K10Seq.maskSum_free`) and the mask accumulator does not
move. This file states the batch with **a public per-row flag `b i`**: at `b i = true` the row has a
`MaskStep` (its `M J i` cells tied to upstream's `maskSum`), at `b i = false` the accumulator is
copied and the row must be mask-free. `batch_of_sparse` gives the same conclusion as
`OwnBatch.batch_of_chain` (upstream's batching returns a row, the last cells read as its target and
mask vector), so a G2 table needs mask rows only where `b i = true`.

## Price (cells per link)

* Dense (BX-1): `n · (6 + 3 D)`; `D = 8192` (written h = 0, mask code ell = 8192), n = 3,295 /
  1,324 / 1,322 / 6 BAT rows: 81.0M / 32.5M / 32.5M / 0.15M cells.
* Sparse (this file): `6 n + 3 D · m`, `m = #{i | b i}` = the rows the switch does not lay (K9's door
  row and the members' sample rows; m ≈ 1 + 7 by the census's "~7 sample rows", **estimated**, not
  measured): 6 · 3,295 + 24,576 · 8 ≈ 0.22M cells per link, ≈ 8–11 compression-equivalents, against
  ≈ 3.1–4.1k for the dense form. The copy rows cost no mask cells if the table lays only the `m`
  mask rows and reads `W i` from the BAT chain at row `i` (a lookup per mask row: G2 side table,
  not built here).

Open (named): which rows have `b i = false` is a fact of the link's open rows (`runRows`): the
switch's rows (proved mask-free) plus the rows laid after it. That the open rows of a link's group
are exactly `swRows ++ [door row]` (and the members' sample rows) is a chain fact (owner: Batch,
with the K2 lane for the switch's adds, `MaskCarry.rows_of_adds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Step

open OnBytes OnBytes.Means
open VerifiableInference.Desc
open FlashVerify.Round (tw)
open FlashVerify.E3 (Ext toE P maddSpec)
open FlashVerify.Lane.Batch.OwnBatch (Fits MaskOk maskLen Ties Spec Out batch_of_spec)
open FlashVerify.Lane.Batch.K10Seq (MaskFree maskSum_free)

/-- The mask terms a sparse table stands for: `M J i` at flagged rows, 0 elsewhere. -/
def sparseM (b : ℕ → Bool) (M : ℕ → ℕ → Ext (F P)) (J i : ℕ) : Cb.Gl.E :=
  if b i then toE (M J i) else 0

/-- **The batching from a sparse mask chain.** BAT rows over all `n` rows (from `0, 1`); mask rows
(`MAdd` per entry, BAT's weight `W i`) only at flagged rows, the accumulator copied at the others;
the flagged rows' `M J i` tied to upstream's `maskSum`, the unflagged rows mask-free. Then
upstream's batching returns a row, and the last cells read as its target and its mask vector. -/
theorem batch_of_sparse {S : Statement} {g : Nat} {input : RunInput} {x : E}
    (hF : Fits S g input) (hM : MaskOk S input) (b : ℕ → Bool)
    (hfree : ∀ i (h : i < input.rows.size), b i = false → MaskFree input.rows[i])
    (xc : Ext (F P)) (A W T : ℕ → Ext (F P)) (Dc M : ℕ → ℕ → Ext (F P))
    (hbat : ∀ i < input.rows.size, K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hmask : ∀ i < input.rows.size, ∀ J < maskLen input, b i = true →
      maddSpec ⟨Dc J i, W i, M J i⟩ (Dc J (i + 1)))
    (hcopy : ∀ i < input.rows.size, ∀ J < maskLen input, b i = false →
      toE (Dc J (i + 1)) = toE (Dc J i))
    (hD0 : ∀ J < maskLen input, toE (Dc J 0) = 0)
    (hx : toE xc = tw x) (hT : ∀ i (h : i < input.rows.size), toE (T i) = tw input.rows[i].target)
    (hMt : ∀ J < maskLen input, ∀ i (h : i < input.rows.size), b i = true →
      toE (M J i) = input.rows[i].maskSum Model.Reading.gl S input.layout oneE J) :
    ∃ row, Own.batch S g input x = some row ∧
      Out input row (toE (A input.rows.size)) (fun J => toE (Dc J input.rows.size)) := by
  have ht : Ties S input x (toE xc) (fun i => toE (T i)) (sparseM b M) := by
    refine ⟨hx, hT, fun J hJ i hi => ?_⟩
    unfold sparseM
    cases hb : b i
    · rw [if_neg (by simp), maskSum_free _ _ _ _ _ (hfree i hi hb)]
    · rw [if_pos rfl]
      exact hMt J hJ i hi hb
  refine batch_of_spec hF hM ht ⟨?_, fun J hJ => ?_⟩
  · have e := K10.horner_chain (toE xc) ((List.range input.rows.size).map fun i => toE (T i))
      (fun i => toE (A i)) (fun i => toE (W i)) (fun i => toE (T i))
      (fun i hi => hbat i (by simpa using hi)) (fun i hi => by simp)
    simp only [List.length_map, List.length_range] at e
    rw [e, hA0, hW0, zero_add, one_mul]
  · have e := K10.horner_chain (toE xc) ((List.range input.rows.size).map (sparseM b M J))
      (fun i => toE (Dc J i)) (fun i => toE (W i)) (sparseM b M J)
      (fun i hi => by
        simp only [List.length_map, List.length_range] at hi
        refine ⟨?_, (hbat i hi).2⟩
        unfold sparseM
        cases hb : b i
        · rw [if_neg (by simp), mul_zero, add_zero]
          exact hcopy i hi J hJ hb
        · rw [if_pos rfl]
          exact hmask i hi J hJ hb)
      (fun i hi => by simp)
    simp only [List.length_map, List.length_range] at e
    show toE (Dc J input.rows.size) = _
    rw [e, hD0 J hJ, hW0, zero_add, one_mul]

/-- **The price**: cells of the sparse form over `n` rows with `m` flagged rows and `D` entries,
against the dense form (`OwnBatch.row_cells`: `6 + 3 D` per row). -/
def sparseCells (n m D : ℕ) : ℕ := 6 * n + 3 * D * m

def denseCells (n D : ℕ) : ℕ := n * (6 + 3 * D)

theorem sparse_le_dense (n m D : ℕ) (hm : m ≤ n) : sparseCells n m D ≤ denseCells n D := by
  unfold sparseCells denseCells
  nlinarith

/-- At the written link sizes (`D = 8192`, n = 3,295, m = 8 flagged rows, the estimate above). -/
theorem price_written : sparseCells 3295 8 8192 = 216378 ∧ denseCells 3295 8192 = 80997690 := by
  decide

/-! ## `closeBaseB` at the next closing: what the closing restores, what the blocks between owe

**Retired (lead, 9 Nov):** `closeBaseB` is not carried between closings; chunk D checks
`closeShapeB` and `closeOrdB` in its circuit (`K10Chunk.BeforeD`, `K10Seq.guarded_step_split`).
The lemmas below stay as statements about upstream's test; no chunk hypothesis uses them.

`closeBaseB P s` (upstream `BaseB.lean`) says yes just where `CloseBase P s D` holds at the record's
four (`closeBaseB_iff`). Its clauses split by who sets them between two closings of the first chain:
* **set by the closing itself** (`closing_sets`): `owed = none`, the frame's link moves to `l + 1`,
  and `WrittenGroups` is kept; under `WrittenGroups` and `l + 1 < 25` the link's request shape and
  request group exist (`link_group_of_written`), so the clauses `link` and `group` of `CloseBase`
  hold with `D.L`, `D.Gq` the written ones;
* **owed by the blocks between closings** (`Between`, a named frame hypothesis per block, owner:
  the lanes of K2 (switch rows), K1 (the mask's send), K9 (due, moment, door row), lead for the
  induction (4.7)): every `CloseBase` clause but `link` and `group`, at the record in front of the
  next closing, together with keeping `owed`, the frame's `shape`, `groups` and `link`.
`closeBase_restored` puts them together: the next closing's test says yes. -/

section Restored
open VerifiableInference.Desc.First.Close
open ProofFile.Honest.K10.YesFree (closeBaseB closeBaseB_of CloseBase BaseData)

/-- **What the closing sets**: the record behind it owes nothing, its frame's link is the next one,
and it keeps the frame invariant. -/
theorem closing_sets {f : ReqFrame} (hf : K10Kind.WrittenGroups f) (G : ReqGroup) (lay : GroupLayout)
    (row : GroupRow) (m : Nat) (S2 : Statement) (sum eps : E) (ms : List (E × E × E)) :
    let r : Rec := ⟨none, K10.closeOut f G lay row m S2 sum eps ms, S2⟩
    r.owed = none ∧ r.frame.link = f.link + 1 ∧ K10Kind.WrittenGroups r.frame :=
  ⟨rfl, rfl, K10Seq.written_closeOut hf G lay row m S2 sum eps ms⟩

/-- Under the frame invariant, every link below 25 has its written request shape and group. -/
theorem link_group_of_written {f : ReqFrame} (hf : K10Kind.WrittenGroups f)
    (hl : f.link < ReqLit.shapeFull.link.length) :
    ∃ L Gq, f.shape.link[f.link]? = some L ∧ f.groups[f.link]? = some Gq := by
  obtain ⟨hs, hg⟩ := hf
  refine ⟨ReqLit.shapeFull.link[f.link], (reqGroups ReqLit.shapeFull)[f.link]'(by
    rw [MaskCarryK2.reqGroups_size]; omega), ?_, ?_⟩
  · rw [hs, List.getElem?_eq_getElem hl]
  · rw [hg, hs, Array.getElem?_eq_getElem]

/-- **What the blocks between two closings owe** (a frame hypothesis, named per clause): at the
record `s` in front of the next closing, with the written link shape `L` and group `Gq`, every
clause of upstream's `CloseBase` that the closing does not set. -/
structure Between (P : Par) (s : Rec) (D : BaseData) : Prop where
  owed : s.owed = none
  due : s.frame.next = .laterOrClose ∧ s.frame.moment = reqMoments D.L
  mask : s.frame.mask = some D.m
  beginRun : Ground.ok (Ground.beginRunL s.st s.frame.group) = true
  there : s.st.groups[s.frame.group]? = some D.G
  inOrder : GroupOk s.st D.G
  rowsIn : ∀ r ∈ (Slice.runRows s.st D.G).toList, RowIn s.st D.G r
  termsOk : ∀ r ∈ (Slice.runRows s.st D.G).toList, ∀ t ∈ r.terms.toList, t.part = .main →
    t.v.ok = true
  rows : P.rows = (Slice.runRows s.st D.G).size
  kh : (Own.layoutOf s.st D.G).k = D.Gq.k ∧ (Own.layoutOf s.st D.G).h = D.Gq.h
  stretch : P.k = D.Gq.k
  code : D.G.code = s.frame.shape.code
  maskCode : D.G.maskCode = s.frame.shape.maskCode
  power : (s.st.codes.mask.getD s.frame.shape.maskCode default).ell =
    2 ^ ceilLog2 (s.st.codes.mask.getD s.frame.shape.maskCode default).ell
  bits : (Own.layoutOf s.st D.G).k + (Own.layoutOf s.st D.G).logEll ≤ 63
  shape : Own.foldShapeFits (D.S1 s) (D.F s) = true
  maskfits : Own.foldMaskFits (D.S1 s) (D.F s) D.m = true
  spendAsMask : Ground.ok (Ground.spendAsMaskL (D.S1 s) D.m) = true

/-- **`closeBaseB` restored for the next closing**: the frame invariant (kept by the closing), a
link below 25, and the blocks' clauses `Between` at the written link shape and group give the next
closing's test. -/
theorem closeBase_restored {P : Par} {s : Rec} (hf : K10Kind.WrittenGroups s.frame)
    (hl : s.frame.link < ReqLit.shapeFull.link.length) (m : Nat) (G : Group)
    (hB : ∀ L Gq, s.frame.shape.link[s.frame.link]? = some L → s.frame.groups[s.frame.link]? = some Gq →
      Between P s ⟨L, Gq, m, G⟩) :
    closeBaseB P s = true := by
  obtain ⟨L, Gq, h1, h2⟩ := link_group_of_written hf hl
  have B := hB L Gq h1 h2
  exact closeBaseB_of (D := ⟨L, Gq, m, G⟩) ⟨B.owed, h1, h2, B.due, B.mask, B.beginRun, B.there,
    B.inOrder, B.rowsIn, B.termsOk, B.rows, B.kh, B.stretch, B.code, B.maskCode, B.power, B.bits,
    B.shape, B.maskfits, B.spendAsMask⟩

/-- The written request has 25 links. -/
theorem shapeFull_links : ReqLit.shapeFull.link.length = 25 := by decide

end Restored

end FlashVerify.Lane.Batch.K10Step
