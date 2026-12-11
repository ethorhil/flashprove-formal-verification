import FlashVerify.Lane.Cut.FinEdge
import FlashVerify.Lane.Prox.K12SeatErased

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The seat certificate at the REACHED record (Front 4.4, Lead 6 ruling 246, 15 Nov)

`FinEdgeSeat.seat_zero_cell_at_edge` (step 1) proves the K12 seat certificate on a partner record `s'`
(`ErasedEq s s'`) and so needs the cut's form obligation `CutFormObligation s'.st` as a hypothesis (`hob`).
Ruling 246: the certificate is needed at the REACHED entry `t = enterFinish s`, where Prox's
`EntryProvenance` holds. There the obligation is not owed:

* **`cutFormObligation_of_sourceValid`**: `SourceValid S → CutFormObligation S`. Layer: the Statement.
  The open-row half is `RowIn.forms`'s `fits` conjunct (upstream `Johnson/Desc/Means/Says.lean:183-185`)
  through `InOrder.rows` (`Johnson/Desc/Means/Order.lean:131`); the sample-row `fits` is the same conjunct
  through `InOrder.samples` (`RowOn` is `RowIn` at a one-member group, `Order.lean:54-55`); `PlainForm` is
  `PlainRow`'s second conjunct (`OnBytes/Slice/BlkPlain.lean:29-30`) through `SamplesPlain`
  (`Johnson/AtFull/Shape/TakenRowsOrder.lean:72-73`).
* **`cutFormObligation_at_reached`**: `hob` at `s' := s` is discharged by `entry` (no new premise).
* **`seat_zero_cell_at_reached`**: the certificate on the reached entry, citing Prox's un-erased
  `seat_zero_cell_certificate` (`Lane/Prox/K12ShapeNine.lean:135`): step 1's premises minus `hE`, `s'`
  and `hob`.

**Not a payment of `hob` at a partner `s' ≠ s`.** `stErase` blanks exactly the forms' `c` that
`CutFormObligation` reads, so no fact at `s` gives it at an arbitrary erased-equal `s'`; that case
would need the obligation carried with `s'` (an `Inv` of the cut relation). No consumer of that case
exists (ruling 246).

**First caller (ruling 216): NONE YET; this file is UNWIRED.** Checked 15 Nov over `github/main` and every
lane ref: no theorem calls `seat_zero_cell_at_reached`, `cutFormObligation_at_reached`, or step 1's
`FinEdgeSeat.seat_zero_cell_at_edge`. The intended consumer is the K12 entry tie at the 353/354 cut, where
`FinEdgeSeat`'s steps 1-3 are to be combined at the reached entry; it replaces step 1 there. Until that
theorem exists, these results are proved, not wired.
-/

namespace FlashVerify.Lane.Cut.FinEdgeReached

open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc
open FlashVerify.Serial
open FlashVerify.Lane.Cut.FinEdge
open FlashVerify.Lane.Prox.K12Shape

/-- **`SourceValid` gives the cut's form obligation** at the same Statement. -/
theorem cutFormObligation_of_sourceValid {S : OnBytes.Statement} (h : SourceValid S) :
    CutFormObligation S := by
  obtain ⟨hio, -, hpl⟩ := h
  refine ⟨?_, ?_⟩
  · intro g G hG r hr f hf
    obtain ⟨-, -, -, hforms⟩ := hio.rows g G hG r hr
    exact (hforms f hf).2
  · intro o x hx r hr f hf
    obtain ⟨-, -, -, hforms⟩ := hio.samples o x hx r hr
    obtain ⟨-, hplain⟩ := hpl o x hx r hr
    exact ⟨(hforms f hf).2, hplain f hf⟩

/-- **Step 1's `hob` at `s' := s`**: on the reached record, the cut's form obligation follows from
the entry's provenance. -/
theorem cutFormObligation_at_reached {i : StoredInstance} {s : S} {t : K12.T12}
    (ht : K12.enterFinish s = .ok t) (entry : EntryProvenance i t.st) : CutFormObligation s.st := by
  obtain ⟨o, -, -, -, rfl⟩ := enterFinish_ok_iff.mp ht
  exact cutFormObligation_of_sourceValid (entryProvenance_sources entry)

/-- **The seat certificate on the reached entry** `t = enterFinish s` (ruling 246). Step 1's
premises minus the partner `s'`, `hE` and `hob`; `_ht` only records which record `t` is. -/
theorem seat_zero_cell_at_reached {i : StoredInstance} {p : K12.P12} {s : S} {t : K12.T12}
    (_ht : K12.enterFinish s = .ok t) (plan : SeatPlan i p) (entry : EntryProvenance i t.st)
    (lengths : t.st.codes.lengthsOk = true) : ZeroCellAt p t :=
  seat_zero_cell_certificate plan entry lengths

end FlashVerify.Lane.Cut.FinEdgeReached
