import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Lane.Batch.Codec
import FlashVerify.Contract.Blob
import Johnson.Desc.Own.SwitchRows
import Johnson.Top.H0.Tw.L9.Switch
import Johnson.Desc.First.Close.Law.CarriedRows
import OnBytes.Slice.ProgCodes

/-!
# BX-3 (M1–M3): the mask-row stream `foldMaskForm → d[0] blob → carried row → next Own.batch`

One module for both switch-behinds (K2's, chain 1, and K12's `switchE`): they run the same upstream
code (`Tw.L9.switchBehind`, `Johnson/Top/H0/Tw/L9/Switch.lean:239`, through `Tw.K2.rowsMade` →
`Own.swRows` → `Own.swCarried`, `Desc/Own/SwitchRows.lean:111`), and the same producer
(`foldOutput`, `OnBytes/Iop/Fold.lean:335`). Upstream read-only, pinned `9e2bdd8f`. M4 (G29 without
values) is not here (`Lane/Batch/MaskCarryG29.lean`).

## Exported names and what they guarantee

**M1, the `d[0]` blob** (K10-C and K12-C must agree on it):
* `CanonArr`: an array of canonical elements (every word below `P`).
* `d0Blob : Ledger.BlobFor CanonArr`: 3 cells per element (`cellsE`), no length cell; one to one by
  `cellsE_flat_inj`. Its handle on any cut hash is `d0Blob.handle H v` (`Contract/Blob.lean`).
* **`d0Bytes`**: the one byte form of `d[0]` (dense: one canonical cell per 8 bytes, 24 bytes per
  element; `d0Bytes_size`, `d0Bytes_inj`, `d0_handle_bytes`). Every writer and reader hashes it.
* `d0Blob_length`: `3 · size` cells. `d0_cells_ell`: with `row.d.size = ell · 2^h` and `h ≤ #γ`,
  the blob of a fold's `d[0]` has **`3 · ell` cells** (proved; `ell` = the stage's mask-code length).
* `canon_foldMaskForm` (O2): every entry of `foldMaskForm` is canonical (it ends in `mulE`,
  `canonE_mulE`). `foldD0`: the fold's `d[0]` as a `CanonArr`. `foldOutput_d`, `foldOutput_d0`,
  `foldOutput_masks`, `d0_canon`: `foldOutput`'s `d = #[foldMaskForm …, foldMaskWeights …]`, `masks = 2`,
  and every entry of its `d[0]` is canonical (every reachable record at `F_j`).
* `d0_read`: equal handles give equal blobs or a `HashCollision` (`H.InStatement`).

**M2, the carried-row relation** (K2 needs it across cuts A–D):
* `Carried S grp W old v`: open row 0 of group `grp` in `S` is `Own.swCarried W old`, and
  `old.d[0]? = some v.1` (the blob's value).
* `Carried.read`: a consumer's witness `v'` with the same handle is the blob, or a collision.
* `Carried.of_rows0`, `Carried.addRowS`, `Carried.addRows`: the relation survives every later
  `Tw.L9.addRowS` (rows are only pushed; row 0 stays).
* How it is made: `carried_head` (`swRows … = some rows` → row 0 of `rows` is `swCarried W old` at
  `W = swFrame …`), `swRows_of_rowsMade` (`Tw.K2.rowsMade … = some rows`, `rows ≠ []`),
  `rows_of_adds` (adding `rows` by `addRowS` appends them), `carried_of_adds` (a group with no open
  rows before the switch's adds has the carried row as row 0).

**M3, the `M J i` tie for the carried row** (BX-1's open `Ties.mask`, row 0):
* `places_strict`: `SwitchPlaces.get` is strictly increasing when `cut.bits ≤ rowBits` (the pad
  skip is strictly increasing; `cutIndex` is). `places_cut_stage`: this holds at every K12 stage
  target (`switchTargetStage`); `swFrame_fields`: `W.places = SwitchPlaces.make S.codes T`.
* `pieces_spec`: `switchPieces` cuts a stretch into runs that place entry `e` at `places.get
  (first + e)` (no gaps, no overlap). `restE_val`: the runs of `switchAddRestE` read, at an index,
  the sum of the entries placed there. `placeInv`, `placeSum_inv`: under a strictly increasing
  placement that is the entry at the **inverse of the run placement** (or 0).
* `carried_maskSum` (any reading): the carried row's `maskSum` at `J` is the kept members' pad part
  (`keptMask`, from the kept forms: recipe side) plus, if the rest is on the mask table,
  `maskWeight g J · Σ_j dAt (maskAt j) d[j] (maskBack g J) · x`, with `dAt … = d[j]` at the inverse
  of the run placement.
* `carriedCell S L W old d0 J`: the cell value `M J 0` from the blob value `d0`, the `d[1]` recipe
  (`old.d[1]`, = `foldMaskWeights …`, O4), `keptMask` and the public `maskWeight`/`maskBack`.
  `carried_tie`: `swCarried W old = some r`, `old.d[0] = d0`, `old.masks = 2` →
  `r.maskSum gl S L oneE J = carriedCell S L W old d0 J`.
* **`ties_mask_row0`**: from `Carried` (M2) and the blob value, `M J 0 = carriedCell …` discharges
  `Ties.mask` at row 0. `ties_mask_of` joins it with the other rows' ties; **`ties_carried`** gives
  BX-1's whole `OwnBatch.Ties` from the draw, the targets, row 0 by the blob, rows `i > 0` by the
  caller.

Premises left to the caller: `W.places.cut.bits ≤ W.places.rowBits` (a public shape fact; proved
for stage targets), `old.masks = 2` (`foldOutput_masks`), and for `carried_of_adds` that the group
had no open rows before the switch's adds (else the carried row sits at index `G.rows.size`:
`rows_of_adds`). Not here: G29 (M4), the circuit that lays the cells `M J 0` (they are copies of
blob cells at public places, `placeInv`, or recipe values).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.MaskCarry

open OnBytes
open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Log (canonE cellsE cellsE_flat_inj)

/-! ## M1. The `d[0]` blob -/

/-- An array of canonical elements (every word below `P`). -/
abbrev CanonArr : Type := {v : Array E // ∀ e ∈ v.toList, canonE e}

/-- **`d[0]` as a blob**: three cells per element, no length cell (the length is the stage's mask
code length, a plan fact; `cellsE_flat_inj` is one to one at any lengths). -/
def d0Blob : Ledger.BlobFor CanonArr where
  cells v := v.1.toList.flatMap cellsE
  inj a b h := Subtype.ext (Array.toList_inj.mp (cellsE_flat_inj _ _ a.2 b.2 h))

theorem flatMap_cellsE_length : ∀ l : List E, (l.flatMap cellsE).length = 3 * l.length
  | [] => rfl
  | e :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_cellsE_length l, List.length_cons]
    simp only [cellsE, List.length_cons, List.length_nil]
    omega

/-- The blob has `3 · size` cells. -/
theorem d0Blob_length (v : CanonArr) : (d0Blob.cells v).length = 3 * v.1.size := by
  show (v.1.toList.flatMap cellsE).length = _
  rw [flatMap_cellsE_length, Array.length_toList]

/-- **The one byte form of `d[0]`** (lead, 8 Nov): the dense canonical encoding, one base cell
(one canonical word below `P`) per 8 bytes (`u64n`), three cells per element. K10's writer, K2
(Enc-SW / Enc-K12) and K12 all hash exactly these bytes; none uses `Serial.cellsOf`. -/
def d0Bytes (v : CanonArr) : ByteArray := d0Blob.bytes v

/-- `d0Bytes` is `24 · size` bytes (8 per cell, 3 cells per element). -/
theorem d0Bytes_size (v : CanonArr) : (d0Bytes v).size = 24 * v.1.size := by
  unfold d0Bytes
  rw [Ledger.BlobFor.bytes_size, d0Blob_length]
  omega

/-- `d0Bytes` is one to one. -/
theorem d0Bytes_inj : Function.Injective d0Bytes := d0Blob.bytes_inj

/-- The handle is the hash of `d0Bytes`. -/
theorem d0_handle_bytes (H : CutHashI) (v : CanonArr) :
    d0Blob.handle H v = H.hash (d0Bytes v) := rfl

/-- **(O2)** Every entry of the folded old mask is canonical: `foldMaskForm` ends in `mulE`. -/
theorem canon_foldMaskForm (h : Nat) (d : Array E) (eps : E) (g : List E) :
    ∀ e ∈ (foldMaskForm h d eps g).toList, canonE e := by
  intro e he
  unfold foldMaskForm at he
  simp only [Array.toList_map, List.mem_map] at he
  obtain ⟨a, _, rfl⟩ := he
  exact canonE_mulE _ _

/-- The fold's `d[0]` as a blob value. -/
def foldD0 (h : Nat) (d : Array E) (eps : E) (g : List E) : CanonArr :=
  ⟨foldMaskForm h d eps g, canon_foldMaskForm h d eps g⟩

/-- `foldMaskForm` has `ell` entries when the dense row has `ell · 2^h` and `h ≤ #γ`. -/
theorem foldD0_size (h ell : Nat) (d : Array E) (eps : E) (g : List E)
    (hd : d.size = ell * 2 ^ h) (hg : h ≤ g.length) : (foldD0 h d eps g).1.size = ell := by
  show (foldMaskForm h d eps g).size = ell
  rw [First.Close.foldMaskForm_size, Nat.min_eq_left hg, hd, Nat.mul_div_cancel _ (Nat.two_pow_pos h)]

/-- **The blob of a fold's `d[0]` has `3 · ell` cells.** -/
theorem d0_cells_ell (h ell : Nat) (d : Array E) (eps : E) (g : List E)
    (hd : d.size = ell * 2 ^ h) (hg : h ≤ g.length) :
    (d0Blob.cells (foldD0 h d eps g)).length = 3 * ell := by
  rw [d0Blob_length, foldD0_size h ell d eps g hd hg]

/-- `foldOutput`'s two mask coefficient vectors. -/
theorem foldOutput_d (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) :
    (foldOutput S F row fresh eps gamma claim).d =
      #[foldMaskForm F.layout.h row.d eps gamma,
        foldMaskWeights F.layout.k F.layout.h (S.codes.mask.getD F.maskCode default).ell
          gamma.toArray] := rfl

theorem foldOutput_masks (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) : (foldOutput S F row fresh eps gamma claim).masks = 2 := rfl

theorem foldOutput_d0 (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) :
    (foldOutput S F row fresh eps gamma claim).d[0]? = some (foldD0 F.layout.h row.d eps gamma).1 := by
  rw [foldOutput_d]; rfl

/-- **(O2) at `F_j`**: every entry of the fold's `d[0]` is canonical. -/
theorem d0_canon (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) :
    ∀ e ∈ ((foldOutput S F row fresh eps gamma claim).d.getD 0 #[]).toList, canonE e := by
  have e : (foldOutput S F row fresh eps gamma claim).d.getD 0 #[] =
      foldMaskForm F.layout.h row.d eps gamma := by rw [foldOutput_d]; rfl
  rw [e]
  exact canon_foldMaskForm _ _ _ _

/-- **Reading the blob**: equal handles give equal blobs or a `HashCollision`. -/
theorem d0_read (H : CutHashI) (hH : H.InStatement) {v v' : CanonArr}
    (h : d0Blob.handle H v' = d0Blob.handle H v) : v' = v ∨ HashCollision :=
  (d0Blob.eq_or_collision H h).imp_right hH

/-! ## M3 (generic part). What a carried row adds at an index of the mask table -/

section Mask

variable {K : Type} [CommRing K] (ρ : Model.Reading K)

/-- What one run adds at `J` (a summand of `Row.maskSum`). -/
def runAt (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (w : OnBytes.Run) : K :=
  if w.part = .mask then
    maskWeight (K := K) S L w.oracle J * w.val ρ (maskBack S L w.oracle J) * ρ.val x
  else 0

/-- What one single entry adds at `J` (a summand of `Row.maskSum`). -/
def unitAt (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (u : Single) : K :=
  if u.part = .mask then
    maskWeight (K := K) S L u.oracle J *
      (if u.index = maskBack S L u.oracle J then ρ.val u.coeff else 0) * ρ.val x
  else 0

theorem maskSum_addRun (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row) (o : Nat)
    (part : Part) (first step : Nat) (c : Coeffs) :
    (r.addRun o part first step c).maskSum ρ S L x J =
      r.maskSum ρ S L x J + runAt ρ S L x J ⟨o, part, first, step, c⟩ := by
  simp only [Row.maskSum, Row.addRun, Array.toList_push, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, runAt]
  ring

theorem maskSum_addUnit (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row) (o : Nat)
    (part : Part) (index : Nat) (coeff : E) :
    (r.addUnit o part index coeff).maskSum ρ S L x J =
      r.maskSum ρ S L x J + unitAt ρ S L x J ⟨o, part, index, coeff⟩ := by
  simp only [Row.maskSum, Row.addUnit, Array.toList_push, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, unitAt]
  ring

theorem maskSum_addForm (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row) (o : Nat)
    (c : Form) : (r.addForm o c).maskSum ρ S L x J = r.maskSum ρ S L x J := rfl

theorem maskSum_empty (S : Statement) (L : GroupLayout) (x : E) (J : Nat) :
    ({} : Row).maskSum ρ S L x J = 0 := by
  simp [Row.maskSum]

theorem maskSum_target (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row) (t : E) :
    ({ r with target := t } : Row).maskSum ρ S L x J = r.maskSum ρ S L x J := rfl

/-- A fold of steps that each add a fixed amount at `J`. -/
theorem maskSum_foldl (S : Statement) (L : GroupLayout) (x : E) (J : Nat) {α : Type}
    (F : Row → α → Row) (eff : α → K)
    (hF : ∀ r a, (F r a).maskSum ρ S L x J = r.maskSum ρ S L x J + eff a) (l : List α) :
    ∀ r : Row, (l.foldl F r).maskSum ρ S L x J = r.maskSum ρ S L x J + (l.map eff).sum := by
  induction l with
  | nil => intro r; simp
  | cons a l ih =>
    intro r
    rw [List.foldl_cons, ih, hF, List.map_cons, List.sum_cons]
    ring

/-- `switchAddRestE`: one run a piece. -/
theorem maskSum_restE (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row) (g : Nat)
    (part : Part) (ps : List SwitchPiece) (coeff : Array E) :
    (switchAddRestE r g part ps coeff).maskSum ρ S L x J = r.maskSum ρ S L x J +
      (ps.map fun p => runAt ρ S L x J ⟨g, part, p.first, p.step,
        .own (coeff.extract p.start p.stop)⟩).sum := by
  unfold switchAddRestE
  exact maskSum_foldl ρ S L x J _ _
    (fun r p => maskSum_addRun ρ S L x J r g part p.first p.step (.own (coeff.extract p.start p.stop)))
    ps r

/-- What the kept member `k`'s carried form `c` adds at `J`: its old pad entries, laid on `g`'s
rest at `places.get (oldPadAt + n)`. -/
def keptAt (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (W : SwitchFrame) (k : KeptPlace)
    (c : Form) : K :=
  (k.pad.zipIdx.map fun p => unitAt ρ S L x J
    ⟨W.g, W.restPart, W.places.get (k.oldPadAt + p.2), c.entry p.1.index⟩).sum

theorem maskSum_addKept (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (W : SwitchFrame)
    (r : Row) (k : KeptPlace) (c : Form) :
    (W.addKept r k c).maskSum ρ S L x J = r.maskSum ρ S L x J + keptAt ρ S L x J W k c := by
  unfold SwitchFrame.addKept switchAddKept keptAt
  rw [maskSum_foldl ρ S L x J _ (fun p : PadPlace × Nat => unitAt ρ S L x J
    ⟨W.g, W.restPart, W.places.get (k.oldPadAt + p.2), c.entry p.1.index⟩) ?_ _ _,
    maskSum_addForm]
  intro r' p
  dsimp only
  rw [maskSum_addUnit, maskSum_addUnit]
  have e : unitAt ρ S L x J ⟨k.anew, .main, p.1.index, negE (c.entry p.1.index)⟩ = 0 := by
    simp [unitAt]
  rw [e, add_zero]

/-- **The kept members' part** of the carried row at `J` (from the kept forms: recipe side). -/
def keptMask (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (W : SwitchFrame)
    (old : SingleRows) : K :=
  (old.kept.toList.map fun f =>
    match W.kept.find? (·.old == f.oracle) with
    | some k => keptAt ρ S L x J W k f.c
    | none => 0).sum

end Mask

/-! ### `switchPieces`: the runs place entry `e` at `places.get (first + e)` -/

/-- One step of `switchPieces`' fold, at the placement `pl`. -/
def stepP (pl : Nat → Nat) (s : List SwitchPiece × Option OpenPiece) (i : Nat) :
    List SwitchPiece × Option OpenPiece :=
  match s.2 with
  | none => (s.1, some ⟨i, pl i, none, pl i⟩)
  | some o =>
    match o.step with
    | none => (s.1, some { o with step := some (pl i - o.first), last := pl i })
    | some d =>
      if pl i == o.last + d then (s.1, some { o with last := pl i })
      else (o.close i :: s.1, some ⟨i, pl i, none, pl i⟩)

/-- The end of `switchPieces`. -/
def finishP (count : Nat) (run : List SwitchPiece × Option OpenPiece) : List SwitchPiece :=
  match run.2 with
  | none => []
  | some o => (o.close count :: run.1).reverse

theorem switchPieces_eq (places : SwitchPlaces) (first count : Nat) :
    switchPieces places first count =
      finishP count ((List.range count).foldl (stepP fun i => places.get (first + i)) ([], none)) :=
  rfl

/-- A piece that follows the placement: step `> 0`, not empty, entry `start + t` at `first + step t`. -/
def Good (pl : Nat → Nat) (p : SwitchPiece) : Prop :=
  0 < p.step ∧ p.start < p.stop ∧ ∀ t, t < p.stop - p.start → pl (p.start + t) = p.first + p.step * t

section Sums

variable {K : Type} [CommRing K]

/-- What a piece reads at `idx`, entry values `v`. -/
def pieceSum (v : Nat → K) (idx : Nat) (p : SwitchPiece) : K :=
  ((List.range (p.stop - p.start)).map fun t =>
    if p.first + p.step * t = idx then v (p.start + t) else 0).sum

/-- The entries `0 … n-1`, placed by `pl`, read at `idx`. -/
def placeSum (pl : Nat → Nat) (v : Nat → K) (idx n : Nat) : K :=
  ((List.range n).map fun e => if pl e = idx then v e else 0).sum

theorem placeSum_snoc (pl : Nat → Nat) (v : Nat → K) (idx : Nat) (A : List SwitchPiece)
    (p : SwitchPiece) (hp : Good pl p)
    (hA : (A.map (pieceSum v idx)).sum = placeSum pl v idx p.start) :
    ((A ++ [p]).map (pieceSum v idx)).sum = placeSum pl v idx p.stop := by
  rw [List.map_append, List.sum_append, hA, List.map_singleton, List.sum_singleton]
  obtain ⟨_, hlt, hg⟩ := hp
  unfold placeSum pieceSum
  have e : p.stop = p.start + (p.stop - p.start) := by omega
  generalize hm : p.stop - p.start = m at hg e ⊢
  rw [e, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 2
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp only [Function.comp_apply]
  rw [hg t ht]

/-- The invariant of `switchPieces`' fold after `i` entries. -/
def Inv (pl : Nat → Nat) (v : Nat → K) (idx i : Nat) (s : List SwitchPiece × Option OpenPiece) :
    Prop :=
  match s.2 with
  | none => i = 0 ∧ s.1 = []
  | some o => o.start < i ∧ o.first = pl o.start ∧ o.last = pl (i - 1) ∧
      (∀ q ∈ s.1, Good pl q ∧ q.stop ≤ o.start) ∧
      (s.1.reverse.map (pieceSum v idx)).sum = placeSum pl v idx o.start ∧
      ((o.step = none ∧ o.start = i - 1) ∨
        ∃ d, o.step = some d ∧ 0 < d ∧ ∀ t, o.start + t ≤ i - 1 → pl (o.start + t) = o.first + d * t)

theorem inv_step (pl : Nat → Nat) (v : Nat → K) (idx i : Nat) (hinc : 0 < i → pl (i - 1) < pl i)
    (s : List SwitchPiece × Option OpenPiece) (h : Inv pl v idx i s) :
    Inv pl v idx (i + 1) (stepP pl s i) := by
  obtain ⟨cl, os⟩ := s
  cases os with
  | none =>
    simp only [Inv] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [stepP, Inv, placeSum]
  | some o =>
    simp only [Inv] at h
    obtain ⟨hs, hf, hl, hq, hsum, hst⟩ := h
    cases hstep : o.step with
    | none =>
      have hsi : o.start = i - 1 := by
        rcases hst with ⟨_, hsi⟩ | ⟨d, hd, _⟩
        · exact hsi
        · rw [hstep] at hd; cases hd
      have hi : 0 < i := by omega
      have hlt := hinc hi
      have hfi : o.first = pl (i - 1) := by rw [hf, hsi]
      simp only [stepP, hstep, Inv]
      refine ⟨by omega, hf, by simp, hq, hsum, Or.inr ⟨pl i - o.first, rfl, by omega, ?_⟩⟩
      intro t ht
      have : t = 0 ∨ t = 1 := by omega
      rcases this with rfl | rfl
      · simp [hf]
      · have e : o.start + 1 = i := by omega
        rw [e, hfi]
        omega
    | some d =>
      obtain ⟨hdpos, hpl⟩ : 0 < d ∧
          ∀ t, o.start + t ≤ i - 1 → pl (o.start + t) = o.first + d * t := by
        rcases hst with ⟨hn, _⟩ | ⟨d', hd', hdpos, hpl⟩
        · rw [hstep] at hn; cases hn
        · rw [hstep] at hd'; cases hd'; exact ⟨hdpos, hpl⟩
      by_cases hc : pl i = o.last + d
      · have hb : (pl i == o.last + d) = true := by simp [hc]
        simp only [stepP, hstep, hb, ↓reduceIte, Inv]
        refine ⟨by omega, hf, by simp, hq, hsum, Or.inr ⟨d, rfl, hdpos, ?_⟩⟩
        intro t ht
        by_cases ht' : o.start + t ≤ i - 1
        · exact hpl t ht'
        · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          have e1 : o.start + (t' + 1) = i := by omega
          have e2 := hpl t' (by omega)
          have e3 : o.start + t' = i - 1 := by omega
          rw [e3] at e2
          rw [e1, hc, hl, e2, Nat.mul_succ]
          omega
      · have hb : (pl i == o.last + d) = false := by simp [hc]
        simp only [stepP, hstep, hb, Bool.false_eq_true, ↓reduceIte, Inv]
        have hgood : Good pl (o.close i) := by
          refine ⟨by simp [OpenPiece.close, hstep, hdpos], by simp [OpenPiece.close]; omega, ?_⟩
          intro t ht
          simp only [OpenPiece.close, hstep, Option.getD_some] at ht ⊢
          exact hf ▸ hpl t (by omega)
        refine ⟨by omega, by first | rfl | trivial, by simp, ?_, ?_,
          Or.inl ⟨by first | rfl | trivial, by omega⟩⟩
        · intro q hq'
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact ⟨hgood, by simp [OpenPiece.close]⟩
          · exact ⟨(hq q hq').1, by have := (hq q hq').2; omega⟩
        · rw [List.reverse_cons]
          exact placeSum_snoc pl v idx _ _ hgood hsum

theorem inv_range (pl : Nat → Nat) (v : Nat → K) (idx count : Nat)
    (hinc : ∀ i, i + 1 < count → pl i < pl (i + 1)) (n : Nat) (hn : n ≤ count) :
    Inv pl v idx n ((List.range n).foldl (stepP pl) ([], none)) := by
  induction n with
  | zero => simp [Inv]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine inv_step pl v idx n (fun h => ?_) _ (ih (by omega))
    have := hinc (n - 1) (by omega)
    rwa [Nat.sub_add_cancel h] at this

/-- **`switchPieces` follows the placement**: every piece is `Good` and ends by `count`, and the
pieces read at `idx` what the entries placed at `idx` hold. -/
theorem pieces_spec (pl : Nat → Nat) (v : Nat → K) (idx count : Nat)
    (hinc : ∀ i, i + 1 < count → pl i < pl (i + 1)) :
    (∀ q ∈ finishP count ((List.range count).foldl (stepP pl) ([], none)),
        Good pl q ∧ q.stop ≤ count) ∧
      ((finishP count ((List.range count).foldl (stepP pl) ([], none))).map
        (pieceSum v idx)).sum = placeSum pl v idx count := by
  have h := inv_range pl v idx count hinc count (Nat.le_refl _)
  generalize (List.range count).foldl (stepP pl) ([], none) = s at h ⊢
  obtain ⟨cl, os⟩ := s
  cases os with
  | none =>
    simp only [Inv] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [finishP, placeSum]
  | some o =>
    simp only [Inv] at h
    obtain ⟨hs, hf, _, hq, hsum, hst⟩ := h
    have hgood : Good pl (o.close count) := by
      rcases hst with ⟨hn, hsi⟩ | ⟨d, hd, hdpos, hpl⟩
      · refine ⟨by simp [OpenPiece.close, hn], by simp [OpenPiece.close]; omega, ?_⟩
        intro t ht
        simp only [OpenPiece.close, hn, Option.getD_none] at ht ⊢
        have : t = 0 := by omega
        subst this
        simp [hf]
      · refine ⟨by simp [OpenPiece.close, hd, hdpos], by simp [OpenPiece.close]; omega, ?_⟩
        intro t ht
        simp only [OpenPiece.close, hd, Option.getD_some] at ht ⊢
        exact hf ▸ hpl t (by omega)
    simp only [finishP, List.reverse_cons]
    refine ⟨fun q hq' => ?_, placeSum_snoc pl v idx _ _ hgood hsum⟩
    rcases List.mem_append.1 hq' with hq' | hq'
    · have := hq q (List.mem_reverse.1 hq')
      exact ⟨this.1, by omega⟩
    · simp only [List.mem_singleton] at hq'
      subst hq'
      exact ⟨hgood, by simp [OpenPiece.close]⟩

/-- Under a one-to-one placement, what the entries placed at `idx` hold is the entry at the
inverse of the placement (or 0). -/
theorem placeSum_inv (pl : Nat → Nat) (hinj : ∀ a b, pl a = pl b → a = b) (v : Nat → K)
    (idx n : Nat) :
    placeSum pl v idx n =
      match (List.range n).find? (fun e => pl e == idx) with
      | some e => v e
      | none => 0 := by
  unfold placeSum
  cases h : (List.range n).find? (fun e => pl e == idx) with
  | none =>
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    have := List.find?_eq_none.1 h e he
    simp only [beq_iff_eq] at this
    simp [this]
  | some e0 =>
    have he : pl e0 = idx := by simpa using List.find?_some h
    have he0 : e0 < n := List.mem_range.1 (List.mem_of_find?_eq_some h)
    rw [List.map_congr_left (g := fun e => if e = e0 then v e else 0)]
    · rw [sum_range_single, if_pos he0]
    · intro e _
      by_cases h1 : e = e0
      · subst h1; simp [he]
      · have : pl e ≠ idx := fun h2 => h1 (hinj _ _ (h2.trans he.symm))
        simp [this, h1]

end Sums

/-! ### The placement of the rest is strictly increasing -/

theorem skip_strict (pad : List Nat) : ∀ i i' : Nat, i < i' →
    pad.foldl (fun j p => if p ≤ j then j + 1 else j) i <
      pad.foldl (fun j p => if p ≤ j then j + 1 else j) i' := by
  induction pad with
  | nil => intro i i' h; simpa using h
  | cons p ps ih =>
    intro i i' h
    simp only [List.foldl_cons]
    apply ih
    split_ifs <;> omega

theorem cutIndex_strict (cut : RowCut) (R : Nat) (hb : cut.bits ≤ R) {j j' : Nat} (h : j < j') :
    cutIndex cut R j < cutIndex cut R j' := by
  unfold cutIndex
  have hB : 2 ^ cut.bits ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hb
  have hpos : 0 < 2 ^ cut.bits := Nat.two_pow_pos _
  have hr := Nat.mod_lt j hpos
  have hr' := Nat.mod_lt j' hpos
  have dj := Nat.div_add_mod j (2 ^ cut.bits)
  have dj' := Nat.div_add_mod j' (2 ^ cut.bits)
  have hq : j / 2 ^ cut.bits ≤ j' / 2 ^ cut.bits := Nat.div_le_div_right h.le
  rcases Nat.eq_or_lt_of_le hq with e | lt
  · rw [e] at dj ⊢
    omega
  · have m1 : (j / 2 ^ cut.bits + 1) * 2 ^ R ≤ (j' / 2 ^ cut.bits) * 2 ^ R :=
      Nat.mul_le_mul_right _ lt
    rw [Nat.succ_mul] at m1
    omega

/-- **The places of the rest are strictly increasing** when the block's rows fit the table's row
bits. -/
theorem places_strict (P : SwitchPlaces) (hcut : P.cut.bits ≤ P.rowBits) {i i' : Nat}
    (h : i < i') : P.get i < P.get i' := by
  unfold SwitchPlaces.get
  exact cutIndex_strict _ _ hcut (skip_strict _ _ _ h)

/-- The rest's places at a K12 stage target (`switchTargetStage`): the block has `2^h` rows of a
table with `2^h` rows. -/
theorem places_cut_stage (codes : Codes) (code maskCode k h answers : Nat) :
    (SwitchPlaces.make codes (switchTargetStage code maskCode k h answers)).cut.bits ≤
      (SwitchPlaces.make codes (switchTargetStage code maskCode k h answers)).rowBits := by
  show h ≤ ceilLog2 (2 ^ h)
  exact le_of_eq (OnBytes.Slice.ceilLog2_two_pow h).symm

/-- The inverse of the run placement: the entry `e < n` placed at `idx`, if any. -/
def placeInv (P : SwitchPlaces) (first n idx : Nat) : Option Nat :=
  (List.range n).find? fun e => P.get (first + e) == idx

section Rest

variable {K : Type} [CommRing K] (ρ : Model.Reading K)

theorem getD_extract (d : Array E) (s t j : Nat) (hj : j < t - s) (ht : t ≤ d.size) :
    (d.extract s t).getD j zeroE = d.getD (s + j) zeroE := by
  have h1 : j < (d.extract s t).size := by rw [Array.size_extract]; omega
  have h2 : s + j < d.size := by omega
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2, Option.getD_some, Array.getElem_extract]

/-- One piece's run reads, at `idx`, the piece's entries placed there. -/
theorem runVal_piece (d : Array E) (g : Nat) (part : Part) (p : SwitchPiece) (hstep : 0 < p.step)
    (hs : p.stop ≤ d.size) (idx : Nat) :
    (⟨g, part, p.first, p.step, .own (d.extract p.start p.stop)⟩ : OnBytes.Run).val ρ idx =
      pieceSum (fun e => ρ.val (d.getD e zeroE)) idx p := by
  rw [← Run.sum_val ρ _ hstep idx]
  unfold pieceSum
  dsimp only
  have hsz : (Coeffs.own (d.extract p.start p.stop)).size = p.stop - p.start := by
    simp only [Coeffs.size, Array.size_extract]; omega
  rw [hsz]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  simp only [Coeffs.get]
  rw [getD_extract d _ _ _ ht hs]

/-- **The runs of `switchAddRestE` on a stretch**: at `idx` they read the entries placed there. -/
theorem restE_val (P : SwitchPlaces) (hcut : P.cut.bits ≤ P.rowBits) (first : Nat) (d : Array E)
    (g : Nat) (part : Part) (idx : Nat) :
    ((switchPieces P first d.size).map fun p =>
        (⟨g, part, p.first, p.step, .own (d.extract p.start p.stop)⟩ : OnBytes.Run).val ρ idx).sum =
      placeSum (fun e => P.get (first + e)) (fun e => ρ.val (d.getD e zeroE)) idx d.size := by
  have hinc : ∀ i, i + 1 < d.size → P.get (first + i) < P.get (first + (i + 1)) :=
    fun i _ => places_strict P hcut (by omega)
  obtain ⟨hg, hs⟩ := pieces_spec (fun e => P.get (first + e)) (fun e => ρ.val (d.getD e zeroE))
    idx d.size hinc
  rw [switchPieces_eq, ← hs]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact runVal_piece ρ d g part p (hg p hp).1.1 (hg p hp).2 idx

/-- **Mask row `j`'s coefficient at the inverse of the run placement** (0 if no entry is placed
at `idx`). -/
def dAt (P : SwitchPlaces) (first : Nat) (d : Array E) (idx : Nat) : K :=
  match placeInv P first d.size idx with
  | some e => ρ.val (d.getD e zeroE)
  | none => 0

theorem restE_dAt (P : SwitchPlaces) (hcut : P.cut.bits ≤ P.rowBits) (first : Nat) (d : Array E)
    (g : Nat) (part : Part) (idx : Nat) :
    ((switchPieces P first d.size).map fun p =>
        (⟨g, part, p.first, p.step, .own (d.extract p.start p.stop)⟩ : OnBytes.Run).val ρ idx).sum =
      dAt ρ P first d idx := by
  rw [restE_val ρ P hcut, placeSum_inv _ (fun a b h => ?_)]
  · rfl
  · rcases Nat.lt_trichotomy a b with hab | hab | hab
    · exact absurd h (Nat.ne_of_lt (places_strict P hcut (by omega)))
    · exact hab
    · exact absurd h (Nat.ne_of_gt (places_strict P hcut (by omega)))

/-- **M3: what the carried row adds at `J`** (any reading): the kept members' pad part, plus, if
the rest is on the mask table, `maskWeight g J` times the sum over the mask rows `j` of `d[j]` at
the inverse of the run placement, times `x`. -/
theorem carried_maskSum {W : SwitchFrame} {old : SingleRows} {r : Row}
    (h : Own.swCarried W old = some r) (hcut : W.places.cut.bits ≤ W.places.rowBits)
    (S : Statement) (L : GroupLayout) (x : E) (J : Nat) :
    r.maskSum ρ S L x J = keptMask ρ S L x J W old +
      (if W.restPart = .mask then
        maskWeight (K := K) S L W.g J *
          ((List.range old.masks).map fun j => dAt ρ W.places (W.parts.maskAt.getD j 0)
            (old.d.getD j #[]) (maskBack S L W.g J)).sum * ρ.val x
      else 0) := by
  unfold Own.swCarried at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [maskSum_target, maskSum_foldl ρ S L x J (fun r j => switchAddRestE r W.g W.restPart
      (switchPieces W.places (W.parts.maskAt.getD j 0) (old.d.getD j #[]).size) (old.d.getD j #[]))
      (fun j => (((switchPieces W.places
      (W.parts.maskAt.getD j 0) (old.d.getD j #[]).size).map fun p => runAt ρ S L x J
        ⟨W.g, W.restPart, p.first, p.step,
          .own ((old.d.getD j #[]).extract p.start p.stop)⟩).sum))
      (fun r j => maskSum_restE ρ S L x J r _ _ _ _)]
  -- the kept part
  have hk : b.maskSum ρ S L x J = keptMask ρ S L x J W old := by
    rw [← Array.foldlM_toList] at hb
    obtain ⟨_, e⟩ := OnBytes.foldlM_effect_inv (fun _ => True) (fun r : Row => r.maskSum ρ S L x J)
      _ (fun f : KeptForm => match W.kept.find? (·.old == f.oracle) with
        | some k => keptAt ρ S L x J W k f.c
        | none => 0) old.kept.toList (fun f _ b1 b2 _ hs => by
          simp only [Option.bind_eq_some_iff, Option.some.injEq] at hs
          obtain ⟨k, hk, rfl⟩ := hs
          refine ⟨trivial, ?_⟩
          beta_reduce
          rw [maskSum_addKept, hk]) _ _ trivial hb
    rw [e, maskSum_addForm, maskSum_empty, zero_add]
    rfl
  rw [hk]
  congr 1
  by_cases hm : W.restPart = .mask
  · rw [if_pos hm, List.map_congr_left (g := fun j => maskWeight (K := K) S L W.g J *
      dAt ρ W.places (W.parts.maskAt.getD j 0) (old.d.getD j #[]) (maskBack S L W.g J) * ρ.val x),
      List.sum_map_mul_right, List.sum_map_mul_left]
    intro j _
    simp only [runAt, hm, if_true]
    rw [List.sum_map_mul_right, List.sum_map_mul_left, restE_dAt ρ W.places hcut]
  · rw [if_neg hm]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    apply List.sum_eq_zero
    intro c hc
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hc
    simp [runAt, hm]

end Rest

/-! ## M3 for the batching: the cell `M J 0` of the carried row -/

/-- **The cell `M J 0` of the carried row**: the kept members' pad part (recipe), and, if the rest
is on the mask table, `maskWeight g J` (public) times `d[0]` (the blob value `d0`) and `d[1]` (the
recipe `old.d[1]`) at the inverse of the run placement. -/
def carriedCell (S : Statement) (L : GroupLayout) (W : SwitchFrame) (old : SingleRows) (d0 : Array E)
    (J : Nat) : Cb.Gl.E :=
  keptMask Model.Reading.gl S L oneE J W old +
    (if W.restPart = .mask then
      maskWeight (K := Cb.Gl.E) S L W.g J *
        (dAt Model.Reading.gl W.places (W.parts.maskAt.getD 0 0) d0 (maskBack S L W.g J) +
          dAt Model.Reading.gl W.places (W.parts.maskAt.getD 1 0) (old.d.getD 1 #[])
            (maskBack S L W.g J))
    else 0)

/-- **The carried row's `maskSum` at weight 1 is `carriedCell`.** -/
theorem carried_tie {W : SwitchFrame} {old : SingleRows} {r : Row} (h : Own.swCarried W old = some r)
    (hcut : W.places.cut.bits ≤ W.places.rowBits) {d0 : Array E} (hd0 : old.d.getD 0 #[] = d0)
    (hm : old.masks = 2) (S : Statement) (L : GroupLayout) (J : Nat) :
    r.maskSum Model.Reading.gl S L oneE J = carriedCell S L W old d0 J := by
  rw [carried_maskSum Model.Reading.gl h hcut, hm]
  unfold carriedCell
  rw [Model.Reading.gl.one, mul_one, ← hd0]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.map_append, List.sum_append]

/-! ## M2. The carried-row relation -/

/-- **The carried-row relation**: open row 0 of group `grp` in `S` is the carried claim
`Own.swCarried W old`, and `old.d[0]` is the blob's value `v`. -/
structure Carried (S : Statement) (grp : Nat) (W : SwitchFrame) (old : SingleRows) (v : CanonArr) :
    Prop where
  row0 : ∃ G r, S.groups[grp]? = some G ∧ Own.swCarried W old = some r ∧ G.rows[0]? = some r
  d0 : old.d[0]? = some v.1

/-- **Reading the blob in a later chunk**: a witness `v'` with the carried handle is the blob, or
there is a `HashCollision`. -/
theorem Carried.read {S : Statement} {grp : Nat} {W : SwitchFrame} {old : SingleRows}
    {v v' : CanonArr} (hc : Carried S grp W old v) (H : CutHashI) (hH : H.InStatement)
    (hh : d0Blob.handle H v' = d0Blob.handle H v) : Carried S grp W old v' ∨ HashCollision := by
  rcases d0_read H hH hh with rfl | hx
  · exact Or.inl hc
  · exact Or.inr hx

/-- The relation needs only row 0 of the group to stay. -/
theorem Carried.of_rows0 {S S' : Statement} {grp : Nat} {W : SwitchFrame} {old : SingleRows}
    {v : CanonArr} (hc : Carried S grp W old v)
    (h : ∀ G r, S.groups[grp]? = some G → G.rows[0]? = some r →
      ∃ G', S'.groups[grp]? = some G' ∧ G'.rows[0]? = some r) :
    Carried S' grp W old v := by
  obtain ⟨G, r, hG, hr, h0⟩ := hc.row0
  obtain ⟨G', hG', h0'⟩ := h G r hG h0
  exact ⟨⟨G', r, hG', hr, h0'⟩, hc.d0⟩

/-- `addRowS` pushes the row on its group (and changes nothing else). -/
theorem addRowS_eq {S S' : Statement} {g : Nat} {row : Row} (h : Tw.L9.addRowS S g row = .ok S') :
    ∃ G, S.groups[g]? = some G ∧
      S' = { S with groups := S.groups.modify g fun G => { G with rows := G.rows.push row } } := by
  unfold Tw.L9.addRowS at h
  split at h
  · cases h
  · rename_i G hG
    refine ⟨G, hG, ?_⟩
    repeat' split at h
    all_goals first
      | exact (Except.ok.inj h).symm
      | cases h

theorem groups_addRowS {S S' : Statement} {g : Nat} {row : Row}
    (h : Tw.L9.addRowS S g row = .ok S') (g' : Nat) :
    S'.groups[g']? = if g = g' then (S.groups[g']?).map (fun G => { G with rows := G.rows.push row })
      else S.groups[g']? := by
  obtain ⟨_, _, rfl⟩ := addRowS_eq h
  simp only [Array.getElem?_modify]

/-- **The relation survives a later `addRowS`** (on any group). -/
theorem Carried.addRowS {S S' : Statement} {grp g : Nat} {row : Row} {W : SwitchFrame}
    {old : SingleRows} {v : CanonArr} (hc : Carried S grp W old v)
    (h : Tw.L9.addRowS S g row = .ok S') : Carried S' grp W old v := by
  refine hc.of_rows0 (fun G r hG h0 => ?_)
  rw [groups_addRowS h grp, hG]
  by_cases e : g = grp
  · refine ⟨{ G with rows := G.rows.push row }, by simp [e], ?_⟩
    have hs : 0 < G.rows.size := by
      rcases Array.getElem?_eq_some_iff.1 h0 with ⟨hs, _⟩; exact hs
    simp only [Array.getElem?_push]
    rw [if_neg (by omega)]
    exact h0
  · exact ⟨G, by simp [e], h0⟩

/-- **The relation survives a list of later `addRowS`.** -/
theorem Carried.addRows {grp g : Nat} {W : SwitchFrame} {old : SingleRows} {v : CanonArr} :
    ∀ (rows : List Row) (S S' : Statement), Carried S grp W old v →
      rows.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok S' → Carried S' grp W old v
  | [], S, S', hc, h => by
    have : S = S' := by simpa [List.foldlM_nil, pure, Except.pure] using h
    exact this ▸ hc
  | r :: rs, S, S', hc, h => by
    rw [List.foldlM_cons] at h
    cases h1 : Tw.L9.addRowS S g r with
    | error e => rw [h1] at h; cases h
    | ok S1 =>
      rw [h1] at h
      exact Carried.addRows rs S1 S' (hc.addRowS h1) h

/-- **Adding `rows` by `addRowS` appends them to the group's open rows.** -/
theorem rows_of_adds {g : Nat} : ∀ (rows : List Row) (S S' : Statement) (G : Group),
    S.groups[g]? = some G → rows.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok S' →
    ∃ G', S'.groups[g]? = some G' ∧ G'.rows = G.rows ++ rows.toArray
  | [], S, S', G, hG, h => by
    have : S = S' := by simpa [List.foldlM_nil, pure, Except.pure] using h
    subst this
    exact ⟨G, hG, by simp⟩
  | r :: rs, S, S', G, hG, h => by
    rw [List.foldlM_cons] at h
    cases h1 : Tw.L9.addRowS S g r with
    | error e => rw [h1] at h; cases h
    | ok S1 =>
      rw [h1] at h
      have hG1 : S1.groups[g]? = some { G with rows := G.rows.push r } := by
        rw [groups_addRowS h1 g, if_pos rfl, hG]; rfl
      obtain ⟨G', hG', e⟩ := rows_of_adds rs S1 S' _ hG1 h
      refine ⟨G', hG', ?_⟩
      rw [e]
      apply Array.toList_inj.mp
      simp

/-- **Row 0 of the made rows is the carried claim.** -/
theorem carried_head {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (h : Own.swRows S old T g anew pos y = some rows) :
    ∃ W r, Own.swFrame S old T g anew = some W ∧ Own.swCarried W old = some r ∧
      rows.head? = some r := by
  unfold Own.swRows at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, W, hW, r, hr, _, _, _, _, rfl⟩ := h
  exact ⟨W, r, hW, hr, rfl⟩

/-- `Tw.K2.rowsMade` returns `swRows`' rows (when it returns any). -/
theorem swRows_of_rowsMade {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (h : Tw.K2.rowsMade S old T g anew pos y = some rows) (hne : rows ≠ []) :
    Own.swRows S old T g anew pos y = some rows := by
  unfold Tw.K2.rowsMade at h
  split at h
  · cases e : Own.swRows S old T g anew pos y with
    | none => rw [e] at h; simp at h; exact absurd h hne
    | some l => rw [e] at h; simpa using h
  · cases h

/-- **M2 made**: a group with no open rows before the switch's adds holds the carried claim as its
row 0 afterwards; with `old.d[0] = v`, that is `Carried`. -/
theorem carried_of_adds {S3 S4 : Statement} {grp : Nat} {old : SingleRows} {T : SwitchTarget}
    {g : Nat} {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row} {G : Group}
    (hrows : Own.swRows S3 old T g anew pos y = some rows) (hG : S3.groups[grp]? = some G)
    (hemp : G.rows = #[]) (hadd : rows.foldlM (fun S r => Tw.L9.addRowS S grp r) S3 = .ok S4)
    {v : CanonArr} (hv : old.d[0]? = some v.1) :
    ∃ W, Own.swFrame S3 old T g anew = some W ∧ Carried S4 grp W old v := by
  obtain ⟨W, r, hW, hr, hh⟩ := carried_head hrows
  obtain ⟨G', hG', e⟩ := rows_of_adds rows S3 S4 G hG hadd
  refine ⟨W, hW, ⟨G', r, hG', hr, ?_⟩, hv⟩
  rw [e, hemp]
  cases rows with
  | nil => simp at hh
  | cons a l => simp at hh; subst hh; simp

/-- The frame's fields that the tie reads. -/
theorem swFrame_fields {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {W : SwitchFrame} (h : Own.swFrame S old T g anew = some W) :
    W.places = SwitchPlaces.make S.codes T ∧ W.restPart = T.rest.part ∧ W.g = g ∧
      W.parts = switchParts S old := by
  unfold Own.swFrame at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## M3 discharged: BX-1's `Ties.mask` for the carried row -/

open OwnBatch (maskLen Ties)

/-- **`Ties.mask` at row 0 from M2 and the blob**: if row 0 of the batching's input is group
`grp`'s row 0, `Carried` holds with blob value `v`, and the cells `M J 0` are `carriedCell` at `v`,
then they read as row 0's `maskSum` at weight 1. -/
theorem ties_mask_row0 {S : Statement} {grp : Nat} {W : SwitchFrame} {old : SingleRows}
    {v : CanonArr} (hc : Carried S grp W old v) (hcut : W.places.cut.bits ≤ W.places.rowBits)
    (hm : old.masks = 2) {G : Group} (hG : S.groups[grp]? = some G) {S' : Statement}
    {input : RunInput} (hin : input.rows = G.rows) (M : ℕ → ℕ → Cb.Gl.E)
    (hM : ∀ J < maskLen input, M J 0 = carriedCell S' input.layout W old v.1 J) :
    ∀ J < maskLen input, ∀ (h : 0 < input.rows.size),
      M J 0 = input.rows[0].maskSum Model.Reading.gl S' input.layout oneE J := by
  intro J hJ h0
  obtain ⟨G1, r, hG1, hr, h0r⟩ := hc.row0
  rw [hG] at hG1
  cases hG1
  have e : input.rows[0] = r := by
    have : input.rows[0]? = some r := by rw [hin]; exact h0r
    rw [Array.getElem?_eq_getElem h0] at this
    exact Option.some.inj this
  have hd0 : old.d.getD 0 #[] = v.1 := by
    rw [Array.getD_eq_getD_getElem?, hc.d0]; rfl
  rw [e, hM J hJ, carried_tie hr hcut hd0 hm]

/-- `Ties.mask` from row 0 and the rows after it. -/
theorem ties_mask_of {S : Statement} {input : RunInput} {M : ℕ → ℕ → Cb.Gl.E}
    (h0 : ∀ J < maskLen input, ∀ (h : 0 < input.rows.size),
      M J 0 = input.rows[0].maskSum Model.Reading.gl S input.layout oneE J)
    (hrest : ∀ J < maskLen input, ∀ i (h : i < input.rows.size), 0 < i →
      M J i = input.rows[i].maskSum Model.Reading.gl S input.layout oneE J) :
    ∀ J < maskLen input, ∀ i (h : i < input.rows.size),
      M J i = input.rows[i].maskSum Model.Reading.gl S input.layout oneE J := by
  intro J hJ i hi
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · exact h0 J hJ hi
  · exact hrest J hJ i hi hp

/-- **BX-1's `Ties` for a batching whose row 0 is the carried claim**: the draw and targets as
before, row 0's mask cells from the blob (`carriedCell`), the other rows' by the caller. -/
theorem ties_carried {S : Statement} {grp : Nat} {W : SwitchFrame} {old : SingleRows}
    {v : CanonArr} (hc : Carried S grp W old v) (hcut : W.places.cut.bits ≤ W.places.rowBits)
    (hm : old.masks = 2) {G : Group} (hG : S.groups[grp]? = some G) {S' : Statement}
    {input : RunInput} (hin : input.rows = G.rows) {x : E} {xv : Cb.Gl.E} {T : ℕ → Cb.Gl.E}
    {M : ℕ → ℕ → Cb.Gl.E} (hx : xv = FlashVerify.Round.tw x)
    (hT : ∀ i (h : i < input.rows.size), T i = FlashVerify.Round.tw input.rows[i].target)
    (hM : ∀ J < maskLen input, M J 0 = carriedCell S' input.layout W old v.1 J)
    (hrest : ∀ J < maskLen input, ∀ i (h : i < input.rows.size), 0 < i →
      M J i = input.rows[i].maskSum Model.Reading.gl S' input.layout oneE J) :
    Ties S' input x xv T M :=
  ⟨hx, hT, ties_mask_of (ties_mask_row0 hc hcut hm hG hin M hM) hrest⟩

end FlashVerify.Lane.Batch.MaskCarry
