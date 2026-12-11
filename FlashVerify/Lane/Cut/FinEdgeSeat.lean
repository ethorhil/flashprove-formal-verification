import FlashVerify.Lane.Cut.FinEdge
import FlashVerify.Lane.Prox.K12SeatErased
import FlashVerify.Lane.Prox.RecordFrontFacts
import FlashVerify.Lane.Prox.RecordFrontCircuit
import FlashVerify.Lane.Prox.K12View

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The 353/354 export's first consumers (Lead 3, 15 Nov)

`FinEdge.lean` states the 353/354 export; this file feeds it into the two K12 consumers on `main`,
editing no Prox or Front file.

* **`seat_zero_cell_at_edge`** (step 1): the reached record `s` (where Prox's `EntryProvenance` holds
  of `(enterFinish s).st`) and a partner record `s'` behind the same cut (`ErasedEq s s'`).
  `enterFinish_erased` gives the K12 entry on `s'` with its statement erased-equal to the reached one,
  which is exactly `seat_zero_cell_certificate_erased`'s `hE` (`Lane/Prox/K12SeatErased.lean`).
  **`CutFormObligation s'.st` is a NAMED hypothesis, needed only for a partner `s' ≠ s`.** `stErase`
  blanks exactly the forms' `c` it reads, so no fact at `s` pays it at an arbitrary partner; that case
  would need it carried with `s'` (an `Inv` of the cut relation). **No consumer of the partner case
  exists (Lead 6 ruling 246): the certificate is needed at the REACHED entry**, where it is
  `FinEdgeReached.seat_zero_cell_at_reached` (no `hob`), and where `hob` at `s' := s` is discharged by
  `FinEdgeReached.cutFormObligation_at_reached` (from `entry`, via `cutFormObligation_of_sourceValid`).
  (STRUCK, ruling 246: the earlier text named `FirstShapeOk.cutFormObligation_of_invF` as `hob`'s payer; no fact at
  `s` can pay it at an erased-equal partner.)
* **`openClaims_of_export`** (step 2): the export plus one run of Prox's row circuit per exported row
  give the K12 front's open-claims test at the reached entry, `Ground.openClaimsE t.st t.g = .ok ()`,
  through `seatRows_of_export` and Prox's `RecordFront.openClaims_of_rows`
  (`Lane/Prox/RecordFrontFacts.lean:23`), the consumer of upstream `SeatLaws.lean:132-133`'s row shape.
* **`frontE_of_export`** (step 3, Lead 3 ruling (B), 15 Nov): the K12 front's whole test
  `K12.frontE t.st t.book t.g t.mask = .ok ()` on the REACHED record `t`, from step 2 and one run of
  Prox's front circuit (`FrontChecked`), whose `frontL` clauses (`frontL_of_spec`) are tied to `t`
  through the `frontStatement` view (`frontL_frontStatement`) by four named ties.
  Not used: Prox's `frontL_of_facts` (its `FrontFacts` producer is untraced).
-/

namespace FlashVerify.Lane.Cut.FinEdgeSeat

open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc
open FlashVerify.Serial
open FlashVerify.Lane.Cut.FinEdge
open FlashVerify.Lane.Prox.K12Shape
open FlashVerify.E3 FlashVerify.Lane.Prox.PartState FlashVerify.Lane.Prox.Record
  FlashVerify.Lane.Prox.RecordFront FlashVerify.Lane.Prox.K12CoeffIndep

/-- **Step 1: the seat certificate at the 354 chunk's record.** Provenance and `lengthsOk` on the
reached entry `t = enterFinish s`; the cut's form obligation on the partner record `s'`. -/
theorem seat_zero_cell_at_edge {i : StoredInstance} {p : K12.P12} {s s' : S} (hE : ErasedEq s s')
    {t : K12.T12} (ht : K12.enterFinish s = .ok t) (plan : SeatPlan i p)
    (entry : EntryProvenance i t.st) (hob : CutFormObligation s'.st)
    (lengths : t.st.codes.lengthsOk = true) :
    ∃ t' : K12.T12, K12.enterFinish s' = .ok t' ∧ ZeroCellAt p t' := by
  obtain ⟨t', ht', hst, -⟩ := enterFinish_erased hE ht
  have hst' : t'.st = s'.st := by
    obtain ⟨o, -, -, -, rfl⟩ := enterFinish_ok_iff.mp ht'
    rfl
  refine ⟨t', ht', seat_zero_cell_certificate_erased plan entry hst.symm ?_ lengths⟩
  rw [hst']
  exact hob

/-- **Step 2: the K12 front's open-claims test at the reached entry**, from the export and the row
circuit (`seatRows_of_export`) through Prox's `openClaims_of_rows`. -/
theorem openClaims_of_export {w : FrontSize} {codes : OnBytes.Codes} {bounds : FrontBounds w codes}
    {capacity : RowCapacity w.row} {layout : RowInput (rowContextSize w codes) w.row (F P)}
    {s s' : S} (hE : ErasedEq s s') {rows : Array OnBytes.Row} (e : FinExport s rows)
    {t : K12.T12} (ht : K12.enterFinish s = .ok t)
    (hrows : ∀ row ∈ rows.toList, RowChecked codes bounds capacity layout s'.st t.g row) :
    Ground.openClaimsE t.st t.g = .ok () := by
  obtain ⟨G, hG, hr⟩ := seatRows_of_export hE e ht hrows
  exact openClaims_of_rows t G hG hr

/-- **One run of Prox's front circuit, tied to the reached record `t`.**
Layer: `frontE` is concluded on the reached record `t`; `frontL` comes from the front circuit on
cells `x` (`frontSpec`, `frontL_of_spec`, a statement about `frontAbs codes frame x`), tied to `t`
through the `frontStatement` view (`frontL` reads nothing else of the Statement:
`frontL_frontStatement`) and through `book`, `g`, `mask` by the four named ties below.
These ties are class (a). Whether they hold for the cells the 354 chunk actually holds is the
cell-binding design question (register row "cell-binding design: raw public cells vs hashed handle",
UNOWNED). Register row: "FrontChecked's ties at the 354 chunk", which also covers the equivalent
ties of `RowChecked` (`FinEdge.lean`: context frame, group cell, row cells). -/
structure FrontChecked {w : FrontSize} (p : K12.P12) (codes : OnBytes.Codes) (frame : K12.T12)
    (x : FrontCells w (F P)) (t : K12.T12) : Prop where
  /-- The front circuit's Spec on the cells. -/
  spec : frontSpec p codes (frontInputOf x)
  /-- Tie 1: the Statement, through the front's view. -/
  statement : frontStatement t.st = frontStatement (frontAbs codes frame x).st
  /-- Tie 2: the book of trees. -/
  book : t.book = (frontAbs codes frame x).book
  /-- Tie 3: the group under test. -/
  group : t.g = (frontAbs codes frame x).g
  /-- Tie 4: the mask's message number. -/
  mask : t.mask = (frontAbs codes frame x).mask

/-- The front's own clauses at the reached record, from one tied run of the front circuit. -/
theorem frontL_of_checked {w : FrontSize} {p : K12.P12} {codes : OnBytes.Codes} {frame : K12.T12}
    {x : FrontCells w (F P)} {t : K12.T12} (h : FrontChecked p codes frame x t) :
    Ground.ok (K12.frontL t.st t.book t.g t.mask) = true := by
  rw [← frontL_frontStatement t.st, h.statement, frontL_frontStatement, h.book, h.group, h.mask]
  exact frontL_of_spec p codes frame x h.spec

/-- **Step 3: the K12 front's whole test on the reached record `t`.** Layer: `frontE` on `t`;
`frontL` from the front circuit on cells `x`, tied to `t` through the `frontStatement` view
(`FrontChecked`); the open claims from the export and the row circuit (`openClaims_of_export`). -/
theorem frontE_of_export {w : FrontSize} {codes : OnBytes.Codes} {bounds : FrontBounds w codes}
    {capacity : RowCapacity w.row} {layout : RowInput (rowContextSize w codes) w.row (F P)}
    {s s' : S} (hE : ErasedEq s s') {rows : Array OnBytes.Row} (e : FinExport s rows)
    {t : K12.T12} (ht : K12.enterFinish s = .ok t)
    (hrows : ∀ row ∈ rows.toList, RowChecked codes bounds capacity layout s'.st t.g row)
    {wf : FrontSize} {p : K12.P12} {codesF : OnBytes.Codes} {frame : K12.T12}
    {x : FrontCells wf (F P)} (hfront : FrontChecked p codesF frame x t) :
    K12.frontE t.st t.book t.g t.mask = .ok () := by
  have hf := frontL_of_checked hfront
  have hr := openClaims_of_export hE e ht hrows
  simp only [K12.frontE, refuse_of_ok _ hf, hr, bind, Except.bind]

end FlashVerify.Lane.Cut.FinEdgeSeat
