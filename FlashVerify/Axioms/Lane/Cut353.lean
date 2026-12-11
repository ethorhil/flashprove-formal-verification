import FlashVerify.Lane.Cut.FinEdge
import FlashVerify.Lane.Cut.FinEdgeSeat
import FlashVerify.Lane.Cut.FinEdgeReached

/-! Axiom audit for the 353/354 export cut (`Lane/Cut/FinEdge.lean`), step 4.6.

A focused audit, like `ProxCapacity.lean`: its import closure is `FinEdge`'s, so the gate builds
that closure only, not a whole lane audit. Not imported by `FlashVerify/Axioms.lean` (a shared
file); the integrator may add it there. -/

#print axioms FlashVerify.Lane.Cut.FinEdge.here_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.st_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.book_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.roots_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.rowsOwed_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.failed_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.noneWaits_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.fin_of_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.codes_stErase
#print axioms FlashVerify.Lane.Cut.FinEdge.groups_stErase
#print axioms FlashVerify.Lane.Cut.FinEdge.finRows_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.enterFinish_ok_iff
#print axioms FlashVerify.Lane.Cut.FinEdge.enterFinish_erased
#print axioms FlashVerify.Lane.Cut.FinEdge.enterFinish_rows
#print axioms FlashVerify.Lane.Cut.FinEdge.rowStatementFrame_stErase
#print axioms FlashVerify.Lane.Cut.FinEdge.rowL_of_checked
#print axioms FlashVerify.Lane.Cut.FinEdge.seatRows_of_export
#print axioms FlashVerify.Lane.Cut.FinEdgeSeat.seat_zero_cell_at_edge
#print axioms FlashVerify.Lane.Cut.FinEdgeSeat.openClaims_of_export
#print axioms FlashVerify.Lane.Cut.FinEdgeSeat.frontL_of_checked
#print axioms FlashVerify.Lane.Cut.FinEdgeSeat.frontE_of_export
#print axioms FlashVerify.Lane.Cut.FinEdgeReached.cutFormObligation_of_sourceValid
#print axioms FlashVerify.Lane.Cut.FinEdgeReached.cutFormObligation_at_reached
#print axioms FlashVerify.Lane.Cut.FinEdgeReached.seat_zero_cell_at_reached
-- Prox lemmas called directly, printed separately (so a dirty result says where it enters):
#print axioms FlashVerify.Lane.Prox.K12Shape.entryProvenance_sources
#print axioms FlashVerify.Lane.Prox.K12Shape.seat_zero_cell_certificate
-- FinEdge.enterFinish_ok_iff (also called) is already printed at Cut353.lean:21; not repeated.
-- The two Prox lines are also in Axioms/Lane/Prox.lean:2755,2757 (another closure); repeated here on purpose.
