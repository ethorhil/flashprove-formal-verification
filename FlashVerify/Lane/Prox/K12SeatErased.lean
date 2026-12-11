import FlashVerify.Lane.Prox.K12ShapeNine
import FlashVerify.Lane.Prox.K12SourceTransfer

/-! # The seat certificate at the cut's edge state (prox-6, 14 Nov)

`seat_zero_cell_certificate` (`K12ShapeNine`) needs `EntryProvenance i t.st` for the EXACT
statement the K12 block sees. Across the 353/354 cut, that statement is pinned only up to `stErase`
(the cut relation's `ErasedEq`). Lead's ruling: leave the seven `K12Shape` theorems alone and transfer
at the single consumer. This is that consumer form: provenance on the reached statement `S`, the
edge statement `t.st` erased-equal to it, and the **cut's obligation** `CutFormObligation t.st`
(unowned payer: the `FirstRelW` instantiation, on the lead ledger).

`lengthsOk` needs no obligation: `stErase` leaves `codes` untouched (`codes_of_erase`).

**Not yet consumed**: the export of the 353/354 cut (export-cut lane) is the intended caller. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc

/-- `stErase` keeps `codes`, so erased-equal statements have the same codes. -/
theorem codes_of_erase {S S' : OnBytes.Statement}
    (hE : FlashVerify.Serial.stErase S = FlashVerify.Serial.stErase S') : S'.codes = S.codes := by
  have h := congrArg OnBytes.Statement.codes hE
  exact h.symm

/-- **The seat certificate at an erased-equal edge state.** -/
theorem seat_zero_cell_certificate_erased {i : StoredInstance} {p : K12.P12} {t : K12.T12}
    {S : OnBytes.Statement} (plan : SeatPlan i p) (entry : EntryProvenance i S)
    (hE : FlashVerify.Serial.stErase S = FlashVerify.Serial.stErase t.st)
    (hob : CutFormObligation t.st) (lengths : S.codes.lengthsOk = true) : ZeroCellAt p t :=
  zeroCellAt_of_sources p plan.early plan.answers i plan.stages t
    (sourceValid_transfer (entryProvenance_sources entry) hE hob)
    (by rw [codes_of_erase hE]; exact lengths)

end FlashVerify.Lane.Prox.K12Shape
