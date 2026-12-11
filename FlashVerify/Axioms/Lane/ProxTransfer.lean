import FlashVerify.Lane.Prox.K12SeatErased
import FlashVerify.Lane.Prox.K12SourceTransfer

/-! Axiom audit: `SourceValid` across `stErase` (K12SourceTransfer). -/

#print axioms FlashVerify.Lane.Prox.K12Shape.tensors_ok_of_fits
#print axioms FlashVerify.Lane.Prox.K12Shape.fits_of_formOk_order
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.lift
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.has
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.rowBits
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.placeBits
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.tableBits
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.placeOk
#print axioms FlashVerify.Lane.Prox.K12Shape.ShapeAgree.groupOk
#print axioms FlashVerify.Lane.Prox.K12Shape.rowIn_transfer
#print axioms FlashVerify.Lane.Prox.K12Shape.shapeAgree_of_erase
#print axioms FlashVerify.Lane.Prox.K12Shape.oracle_lift
#print axioms FlashVerify.Lane.Prox.K12Shape.group_lift
#print axioms FlashVerify.Lane.Prox.K12Shape.row_lift
#print axioms FlashVerify.Lane.Prox.K12Shape.sourceValid_transfer
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_terms
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_units
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_runs
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_members
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_kept
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_code
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_maskCode
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_rows
#print axioms FlashVerify.Lane.Prox.K12Shape.erase_sampleRows

-- The seat certificate at the cut edge state (K12SeatErased).
#print axioms FlashVerify.Lane.Prox.K12Shape.codes_of_erase
#print axioms FlashVerify.Lane.Prox.K12Shape.seat_zero_cell_certificate_erased
