import FlashVerify.Lane.Prox.RecordStoredProducerStorage
import FlashVerify.Lane.Prox.RecordStorageObstruction
import FlashVerify.Lane.Prox.RecordStorageCover
import FlashVerify.Lane.Prox.RecordFrontCover
import FlashVerify.Lane.Prox.RecordStoreStorage
import FlashVerify.Lane.Prox.RecordStorageCarrier
import FlashVerify.Lane.Prox.RecordStoredCover
import FlashVerify.Lane.Prox.RecordFrontCarrier

-- A focused audit: building this module does not import the full lane audit.
#print axioms FlashVerify.Lane.Prox.PartState.tensorAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.formAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.runAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowAbs_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_of_cells
#print axioms FlashVerify.Lane.Prox.PartState.stretch_storage_obstruction
#print axioms FlashVerify.Lane.Prox.PartState.tensorBelow_plain_storage
#print axioms FlashVerify.Lane.Prox.PartState.tensorStorage_insertChoice
#print axioms FlashVerify.Lane.Prox.PartState.tensorStorage_onTable
#print axioms FlashVerify.Lane.Prox.PartState.formStorage_empty
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_empty
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_addUnit
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_add
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_counts
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_optionalAdd
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_foldUnits
#print axioms FlashVerify.Lane.Prox.PartState.send_pad_storage
#print axioms FlashVerify.Lane.Prox.PartState.send_tensor_storage
#print axioms FlashVerify.Lane.Prox.PartState.send_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_addLaid
#print axioms FlashVerify.Lane.Prox.PartState.recGamma_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.locX_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_part
#print axioms FlashVerify.Lane.Prox.PartState.storage_mapM
#print axioms FlashVerify.Lane.Prox.PartState.laysRec_produced_storage
#print axioms FlashVerify.Lane.Prox.PartState.storageTestRow_rowL
#print axioms FlashVerify.Lane.Prox.PartState.storageTestRow_not_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowL_does_not_bound_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_stage_storage_arithmetic
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_general
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_recGamma_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_laysRec_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.storedLocX_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedLocX_general
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_locX_storage
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_no_fallback

/-! PX-R stored carrier coverage: encoding coverage, store propagation, combined carriers. -/
#print axioms FlashVerify.Lane.Prox.PartState.padVec_take
#print axioms FlashVerify.Lane.Prox.PartState.list_choose
#print axioms FlashVerify.Lane.Prox.PartState.vec_cover
#print axioms FlashVerify.Lane.Prox.PartState.val_cast
#print axioms FlashVerify.Lane.Prox.PartState.element_cover
#print axioms FlashVerify.Lane.Prox.PartState.word_cover
#print axioms FlashVerify.Lane.Prox.PartState.zero_ne_one_F
#print axioms FlashVerify.Lane.Prox.PartState.two_ne_one_F
#print axioms FlashVerify.Lane.Prox.PartState.part_cover
#print axioms FlashVerify.Lane.Prox.PartState.array_cover
#print axioms FlashVerify.Lane.Prox.PartState.tensor_cover
#print axioms FlashVerify.Lane.Prox.PartState.form_cover
#print axioms FlashVerify.Lane.Prox.PartState.run_cover
#print axioms FlashVerify.Lane.Prox.PartState.rowCells_cover
#print axioms FlashVerify.Lane.Prox.PartState.zip_cover
#print axioms FlashVerify.Lane.Prox.PartState.array_zip_cover
#print axioms FlashVerify.Lane.Prox.PartState.ofFn_getD
#print axioms FlashVerify.Lane.Prox.PartState.boolCell_decide
#print axioms FlashVerify.Lane.Prox.PartState.frontOracle_cover
#print axioms FlashVerify.Lane.Prox.PartState.frontGroup_cover
#print axioms FlashVerify.Lane.Prox.PartState.passingAbs_passCell
#print axioms FlashVerify.Lane.Prox.PartState.frontCells_cover
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_none
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_same
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_modify
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_mono
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_and
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_addRowP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_addRowsFrom
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_addRowsP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_newGroupP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_recvP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_admitP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_joinP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_takeMaskP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_closeLedgerP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_spendAsMaskP
#print axioms FlashVerify.Lane.Prox.PartState.rowsHold_beginRunP
#print axioms FlashVerify.Lane.Prox.PartState.laysRec_rowsStorage
#print axioms FlashVerify.Lane.Prox.PartState.RowSize.Le.refl
#print axioms FlashVerify.Lane.Prox.PartState.RowSize.Le.trans
#print axioms FlashVerify.Lane.Prox.PartState.RowSize.le_join_left
#print axioms FlashVerify.Lane.Prox.PartState.RowSize.le_join_right
#print axioms FlashVerify.Lane.Prox.PartState.tensorStorage_mono
#print axioms FlashVerify.Lane.Prox.PartState.formStorage_mono
#print axioms FlashVerify.Lane.Prox.PartState.coeffStorage_mono
#print axioms FlashVerify.Lane.Prox.PartState.RowStorage.mono
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRecGamma_le_source
#print axioms FlashVerify.Lane.Prox.RecordFront.storedLocX_le_source
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSourceRow_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSourceRow_general
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSourceRow_small
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_recGamma_source
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_locX_source
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSource_no_fallback
#print axioms FlashVerify.Lane.Prox.PartState.frontFits_of
#print axioms FlashVerify.Lane.Prox.PartState.storedEntry_frontFits
#print axioms FlashVerify.Lane.Prox.PartState.loc_rowsStorage
#print axioms FlashVerify.Lane.Prox.PartState.k14Fold_row_storage
#print axioms FlashVerify.Lane.Prox.PartState.rowStorage_target
#print axioms FlashVerify.Lane.Prox.PartState.split_rowsStorage
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSource_le_k14
#print axioms FlashVerify.Lane.Prox.RecordFront.storedSplit_le_k14
#print axioms FlashVerify.Lane.Prox.RecordFront.storedK14Row_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedK14Row_general
#print axioms FlashVerify.Lane.Prox.RecordFront.storedK14Row_small
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_split_rowsStorage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_loc_rowsStorage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_laysRec_rowsStorage
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_front_cover
#print axioms FlashVerify.Lane.Prox.RecordFront.stored_front_general_of_circuit

-- The first FrontSize value (RecordFrontCarrier, 5b86584e): gives storedK14Row_capacity a call site.
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_row
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_capacity
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_general
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_rowSmall
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_bounds
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_small
#print axioms FlashVerify.Lane.Prox.RecordFront.storedRowFront_bounds_stored
