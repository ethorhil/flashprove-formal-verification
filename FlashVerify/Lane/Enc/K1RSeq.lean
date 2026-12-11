import FlashVerify.Lane.Enc.K1ChunkSeq
import FlashVerify.Pilot.CutDigest

/-!
# K1-Cr: the K1 send chunk keeps its sample rows — the part state, its sequence and the relation

K1-C's `k1Q` ends a send with a yes/no decision (`dec : RoundView → RoundView → Bool`). Here the
decision returns the send's **new sample rows** (`decR : … → Option RowsK`: per message to sample,
its number and its rows; for K1, the rows `sendP` puts into `d₂`), and the part state carries them:

* `k1QR`: as `k1Q`, on `K1P × RowsK`; position 1 stores `decR`'s rows.
* `K1CellsR`: K1-C's cut cells `K1Cells` plus `nr` sample-row cells (`Ext` cells; K1-1f's layout).
* `SendInR`: the cells a row binding reads (drawn elements, answer words, row cells); `proj`.
* `RR Bd hBd`: the **relational** state relation. `Bd y rs` says the rows `rs` are bound to the
  cells `y` (the instance: `MsgsBound` + row shape, `K1RRows`); `hBd`: at most one bound list.
  `Rel x s`: `s.1` is K1-C's `absP` of the core cells, and `s.2` is the bound list when the cells
  bind one, else `[]`. Unique by `hBd`, total (`relR_total`), so the standard kind's start clause
  holds with `Start = True`.
* `segment_of_factsR`: as `segment_of_facts`, with the decision's rows.
-/

namespace FlashVerify.Lane.Enc.K1Chunk

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Transcript.Call (wordsBA)

/-- The rows one K1 place keeps: per message to sample, its number and its new sample rows. -/
abbrev RowsK := List (ℕ × Array OnBytes.Row)

variable (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (K1 nA : ℕ)
  (decR : Fmt.RoundView → Fmt.RoundView → Option RowsK)

/-- **The two-position part sequence of one K1 send, keeping its rows.** As `k1Q`; the decision
returns the rows, which the state keeps (position 0 clears them). -/
def k1QR : SeqSpec where
  σ := K1P × RowsK
  ω _ := List UInt64 × ℕ
  step k s w :=
    if k = 0 then
      if s.1.st = 0 ∧ w.1.length = nR then
        match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.1.rho, r0⟩ (wordsBA w.1) .seeds 0 w.2 K1 with
        | some (c, bs) => some (⟨c.rho, 1, w.1, Fmt.drawRound .two e1 .seeds (Fmt.rowOf bs), []⟩, [])
        | none => none
      else none
    else if k = 1 then
      if s.1.st = 1 ∧ w.1.length = 3 * nA then
        match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.1.rho, r0 + 1⟩ (wordsBA w.1) .nothing 0
            w.2 0 with
        | some (c, bs) =>
          match decR ⟨[], s.1.d1⟩ ⟨(ansOf nA w.1).map .answer, Fmt.drawRound .two e2 .nothing (Fmt.rowOf bs)⟩ with
          | some rows => some (⟨c.rho, 2, s.1.roots, s.1.d1, ansOf nA w.1⟩, rows)
          | none => none
        | none => none
      else none
    else none
  len := 2
  inh _ := ⟨([], 0)⟩

/-! ## The cut cells and the relation -/

/-- **The carried cells with the sample rows**: K1-C's cells, then `nr` row cells. -/
structure K1CellsR (nR : ℕ) (e1 : Fmt.Entry) (nW nr : ℕ) (F : Type) where
  c : K1Cells nR e1 nW F
  rows : Vector (Ext F) nr
deriving ProvableStruct

/-- The cells a row binding reads: the drawn elements, the answer words, the row cells. -/
structure SendInR (e1 : Fmt.Entry) (nW nr : ℕ) (F : Type) where
  sd : Vector (Ext F) e1.drawE
  an : Vector (Word F) nW
  rows : Vector (Ext F) nr
deriving ProvableStruct

variable (nW nr : ℕ) (Bd : SendInR e1 nW nr (F P) → RowsK → Prop)
  (hBd : ∀ y r r', Bd y r → Bd y r' → r = r')

def proj (x : K1CellsR nR e1 nW nr (F P)) : SendInR e1 nW nr (F P) := ⟨x.c.sd, x.c.an, x.rows⟩

/-- **The cells stand for the state**: the core is K1-C's `absP`; the rows are the bound ones when
the cells bind rows, else none. -/
def RelR (x : K1CellsR nR e1 nW nr (F P)) (s : K1P × RowsK) : Prop :=
  s.1 = absP nR e1 nA nW x.c ∧ ((∃ rs, Bd (proj nR e1 nW nr x) rs) → Bd (proj nR e1 nW nr x) s.2) ∧
    ((¬ ∃ rs, Bd (proj nR e1 nW nr x) rs) → s.2 = [])

include hBd in
theorem relR_unique (x : K1CellsR nR e1 nW nr (F P)) (s s' : K1P × RowsK)
    (h : RelR nR e1 nA nW nr Bd x s) (h' : RelR nR e1 nA nW nr Bd x s') : s = s' := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  refine Prod.ext (a.trans a'.symm) ?_
  by_cases hg : ∃ rs, Bd (proj nR e1 nW nr x) rs
  · exact hBd _ _ _ (b hg) (b' hg)
  · rw [c hg, c' hg]

theorem relR_total (x : K1CellsR nR e1 nW nr (F P)) : ∃ s, RelR nR e1 nA nW nr Bd x s := by
  by_cases hg : ∃ rs, Bd (proj nR e1 nW nr x) rs
  · obtain ⟨rs, h⟩ := hg
    exact ⟨(absP nR e1 nA nW x.c, rs), rfl, fun _ => h, fun h' => absurd ⟨rs, h⟩ h'⟩
  · exact ⟨(absP nR e1 nA nW x.c, []), rfl, fun h => absurd h hg, fun _ => rfl⟩

/-- **The relational state relation of the K1 send part with its rows.** -/
def RR : StateRelR (K1P × RowsK) where
  Cells := K1CellsR nR e1 nW nr
  Rel := RelR nR e1 nA nW nr Bd
  unique x s s' h h' := Or.inl (relR_unique nR e1 nA nW nr Bd hBd x s s' h h')

/-- One chunk over both positions. -/
def cuts1R : Cuts (k1QR lab r0 nR e1 e2 K1 nA decR) 1 where
  pos i := 2 * i
  zero := rfl
  last := rfl
  mono _ _ := by omega

def sb1R : StateBytes (K1CellsR nR e1 nW nr) (8 * ProvableType.size (K1CellsR nR e1 nW nr)) :=
  (Compose.stateBytesFor (Pilot.CutDigest.rel (K1CellsR nR e1 nW nr))).toStateBytes

/-- The cells after the send, with the row cells. -/
def afterR (nx : Vector (Word (F P)) 4) (roots : Vector (Word (F P)) nR) (sd : Vector (Ext (F P)) e1.drawE)
    (an : Vector (Word (F P)) nW) (rows : Vector (Ext (F P)) nr) : K1CellsR nR e1 nW nr (F P) :=
  ⟨after nR e1 nW nx roots sd an, rows⟩

/-! ## The segment from the step's facts -/

variable {lab r0 nR e1 e2 K1 nA decR nW nr}

/-- **The segment of one K1 send from the step row's facts**, keeping the decision's rows `rs`
(`hdc`: from the send circuit's soundness, `K1RStep.SendTieR`). -/
theorem segment_of_factsR (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
    (hp1 : e1.poss = 0) (ht1 : e1.trits = 0)
    (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0) (ht2 : e2.trits = 0)
    (x : K1Cells nR e1 nW (F P)) (rs0 : RowsK)
    (msg1 : Vector (Word (F P)) nR) (nonce1 : Word (F P)) (nx1 : Vector (Word (F P)) 4)
    (d1 : DrawnCells e1 false (F P))
    (msg2 : Vector (Word (F P)) nW) (nonce2 : Word (F P)) (nx2 : Vector (Word (F P)) 4)
    (d2 : DrawnCells e2 false (F P)) (rs : RowsK)
    (hst : x.st = 0)
    (hq1 : RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), x.rho, msg1, nonce1, nx1, d1⟩ :
      RoundMsg nR e1 false (F P)))
    (hq2 : RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), nx1, msg2, nonce2, nx2, d2⟩ :
      RoundMsg nW e2 false (F P)))
    (hdc : decR ⟨[], ⟨d1.elems.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf nA (msg2.toList.map Word.toU)).map .answer, noDrawn⟩ = some rs) :
    (k1QR lab r0 nR e1 e2 K1 nA decR).Segment 0 2 (absP nR e1 nA nW x, rs0)
      (absP nR e1 nA nW (after nR e1 nW nx2 msg1 d1.elems msg2), rs) := by
  obtain ⟨b1, hb1, hd1⟩ := hq1
  obtain ⟨b2, hb2, hd2⟩ := hq2
  dsimp only at hb1 hb2 hd1 hd2
  rw [natCast_val lab hlab, natCast_val r0 (by omega)] at hb1
  rw [natCast_val lab hlab, natCast_val (r0 + 1) hr] at hb2
  simp only [wordOf] at hb1 hb2
  rw [drawnOf_plain d1 hp1 ht1] at hd1
  rw [drawnOf_none d2 hE2 hp2 ht2] at hd2
  let w0 : List UInt64 × ℕ := (msg1.toList.map Word.toU, nonce1.toU.toNat)
  let w1 : List UInt64 × ℕ := (msg2.toList.map Word.toU, nonce2.toU.toNat)
  let s1 : K1P × RowsK := (⟨wordsBA (nx1.toList.map Word.toU), 1, msg1.toList.map Word.toU,
    ⟨d1.elems.toList.map extWordsOf, [], [], none⟩, []⟩, [])
  have h0 : (k1QR lab r0 nR e1 e2 K1 nA decR).step 0 (absP nR e1 nA nW x, rs0) w0 = some s1 := by
    have hc : ((absP nR e1 nA nW x).st = 0 ∧ w0.1.length = nR) := by
      refine ⟨?_, by simp [w0]⟩
      show x.st.val = 0
      rw [hst, ZMod.val_zero]
    simp only [k1QR, if_pos hc]
    show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, wordsBA (x.rho.toList.map Word.toU), r0⟩
        (wordsBA (msg1.toList.map Word.toU)) .seeds 0 nonce1.toU.toNat K1 with
      | some (c, bs) => some ((⟨c.rho, 1, msg1.toList.map Word.toU,
          Fmt.drawRound .two e1 .seeds (Fmt.rowOf bs), []⟩ : K1P), ([] : RowsK))
      | none => none) = some s1
    erw [hb1]
    simp only [s1, ← hd1]
    rfl
  have h1 : (k1QR lab r0 nR e1 e2 K1 nA decR).step 1 s1 w1 =
      some (absP nR e1 nA nW (after nR e1 nW nx2 msg1 d1.elems msg2), rs) := by
    have hc : (s1.1.st = 1 ∧ w1.1.length = 3 * nA) := ⟨rfl, by simp [w1, hW]⟩
    have hdc' : decR ⟨[], s1.1.d1⟩ ⟨(ansOf nA w1.1).map .answer, noDrawn⟩ = some rs := hdc
    simp only [k1QR, show (1 : ℕ) ≠ 0 from Nat.one_ne_zero, if_false, if_pos hc]
    show (match Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, wordsBA (nx1.toList.map Word.toU), r0 + 1⟩
        (wordsBA (msg2.toList.map Word.toU)) .nothing 0 nonce2.toU.toNat 0 with
      | some (c, bs) =>
        match decR ⟨[], s1.1.d1⟩ ⟨(ansOf nA w1.1).map .answer, Fmt.drawRound .two e2 .nothing (Fmt.rowOf bs)⟩ with
        | some rows => some ((⟨c.rho, 2, s1.1.roots, s1.1.d1, ansOf nA w1.1⟩ : K1P), rows)
        | none => none
      | none => none) = _
    erw [hb2]
    simp only [← hd2, hdc']
    show some _ = some _
    simp only [absP, after, two_val, s1]
    rfl
  refine ⟨fun j => if j = 0 then w0 else w1, ?_⟩
  show ((k1QR lab r0 nR e1 e2 K1 nA decR).step 0 (absP nR e1 nA nW x, rs0) w0).bind
    (fun y => ((k1QR lab r0 nR e1 e2 K1 nA decR).step 1 y w1).bind (fun z => some z)) = _
  rw [h0]
  show ((k1QR lab r0 nR e1 e2 K1 nA decR).step 1 s1 w1).bind (fun z => some z) = _
  rw [h1]
  rfl

end FlashVerify.Lane.Enc.K1Chunk
