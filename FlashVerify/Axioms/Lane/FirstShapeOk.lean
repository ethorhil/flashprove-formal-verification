import FlashVerify.Serial.FirstShapeGround

/-! Axiom audit for the first chain's `ShapeOk` (`Serial/FirstShapeOk.lean`), Front 4.4, step 4.6.

A focused audit on the `Cut353.lean` pattern: its import closure is `FirstShapeOk`'s, so the gate
builds that closure only. Not imported by `FlashVerify/Axioms.lean` (a shared file); the integrator
may add it there. Until then it sits outside the root closure, so the daily full build does not
run these lines: only a gate that touches this file does. -/

#print axioms FlashVerify.Serial.FirstShapeOk.stFormAt_eq
#print axioms FlashVerify.Serial.FirstShapeOk.mainOk_of_invF
#print axioms FlashVerify.Serial.FirstShapeOk.exists_getElem?_of_mem_toList
#print axioms FlashVerify.Serial.FirstShapeOk.cutFormObligation_of_invF
#print axioms FlashVerify.Serial.FirstShapeOk.shapeOkAll_of_stOk
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_of_invF
#print axioms FlashVerify.Serial.FirstShapeOk.tableBits_eq_of_shape
#print axioms FlashVerify.Serial.FirstShapeOk.oracle_of_placeFits
#print axioms FlashVerify.Serial.FirstShapeOk.forms_of_rowL
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_withRow
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_addRowP
#print axioms FlashVerify.Serial.FirstShapeOk.openFrom_of_groups
#print axioms FlashVerify.Serial.FirstShapeOk.isSome_of_pair
#print axioms FlashVerify.Serial.FirstShapeOk.shape_of_pair
#print axioms FlashVerify.Serial.FirstShapeOk.sample_of_pair
#print axioms FlashVerify.Serial.FirstShapeOk.mainOk_sample_of
#print axioms FlashVerify.Serial.FirstShapeOk.mainOk_open_of
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_of_sameRows
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_of_oldRows
#print axioms FlashVerify.Serial.FirstShapeOk.closeLedgers_groups
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_newGroupP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_joinP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_addRowsFrom
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_addRowsP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_takeMaskP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_takeMasksInto
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_takeMasksP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_closeLedgerP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_spendAsMaskP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_beginRunP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_recvP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_adoptP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_admitP
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_modifyOracle
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_elsewhereP
