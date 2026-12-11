import FlashVerify.Serial.FirstShapeReach
import Johnson.Desc.AtSeats.Fit.SeatFits
import Johnson.Desc.AtSeats.Fit.QuietSeated
import Johnson.Desc.Tidy.K1Steps
import Johnson.Desc.Tidy.Fits
import Johnson.IMR.SeatKeeps
import Johnson.Goal.Meaning.RecSeated
import Johnson.Goal.Meaning.RecK7
import Johnson.Desc.K13.Keeps
import Johnson.Top.H0.K2Hands.BothFrontS
import Johnson.Top.H0.K2Hands.LotsK1
import Johnson.Top.H0.K2Hands.BothFront
import Johnson.Top.H0.K2Hands.SampleChainS
import Johnson.Top.H0.K2Hands.LotsKeep
import Johnson.Top.H0.K2Hands.PureKeeps
import Johnson.Desc.ProofFile.Law.MakerPublic

/-! Axiom audit for `Serial/FirstShapeOpen.lean`, `Serial/FirstShapeSeat.lean` and `Serial/FirstShapeReach.lean` (the first chain's
`ShapeOk`, per-block preservation of the open-row clause via upstream's `descPure_fits`; the sample
and start parts), Front 4.4.

A focused audit on the `Cut353.lean` pattern. Not imported by `FlashVerify/Axioms.lean` (a shared
file); the integrator may add it there. The upstream chain is printed separately (ruling 177), so a
contaminated result says where it enters. -/

#print axioms FlashVerify.Serial.FirstShapeOk.StOkOpen
#print axioms FlashVerify.Serial.FirstShapeOk.StOkSample
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_iff
#print axioms FlashVerify.Serial.FirstShapeOk.RO
#print axioms FlashVerify.Serial.FirstShapeOk.stOkOpen_of_old
#print axioms FlashVerify.Serial.FirstShapeOk.stOkOpen_of_sameRows
#print axioms FlashVerify.Serial.FirstShapeOk.stOkOpen_of_oldRows
#print axioms FlashVerify.Serial.FirstShapeOk.shape_modify
#print axioms FlashVerify.Serial.FirstShapeOk.stOkOpen_modifyOracle
#print axioms FlashVerify.Serial.FirstShapeOk.stOkOpen_withRow
#print axioms FlashVerify.Serial.FirstShapeOk.ro_newGroupP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_joinP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_addRowP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_takeMaskP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_closeLedgerP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_spendAsMaskP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_recvP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_adoptP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_admitP
#print axioms FlashVerify.Serial.FirstShapeOk.ro_elsewhereP
#print axioms FlashVerify.Serial.FirstShapeOk.groundKeeps_RO
#print axioms FlashVerify.Serial.FirstShapeOk.ro_begun
#print axioms FlashVerify.Serial.FirstShapeOk.ro_pendingRowO
#print axioms FlashVerify.Serial.FirstShapeOk.stKeeps_RO
#print axioms FlashVerify.Serial.FirstShapeOk.stQuiet_RO
#print axioms FlashVerify.Serial.FirstShapeOk.admitOn_RO
#print axioms FlashVerify.Serial.FirstShapeOk.atFinish_RO
#print axioms FlashVerify.Serial.FirstShapeOk.k2_RO
#print axioms FlashVerify.Serial.FirstShapeOk.descPure_RO
#print axioms FlashVerify.Serial.FirstShapeOk.stOkSample_of_rowsInv
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_of_empty
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_firstRecord
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_start
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_blank
#print axioms FlashVerify.Serial.FirstShapeOk.stOk_startS

-- upstream chain, printed separately (ruling 177): TidySeat side
#print axioms Meaning.K2.descPure_fits
#print axioms Meaning.K2.seatKeepsF_of
#print axioms Meaning.K2.seatBackF_of
#print axioms Meaning.K2.descPure_flatF
#print axioms Meaning.K2.by_reflQ
#print axioms Meaning.K2.by_transQ
#print axioms Meaning.K2.framesOf_byQ
#print axioms VerifiableInference.Desc.K1.firstAtS_fits
#print axioms VerifiableInference.Desc.K1.commitAtS_fits
#print axioms Meaning.K2.whole_byQ
#print axioms Meaning.K2.readsQuietAt_quiet
#print axioms Meaning.K2.theStated_quiet
#print axioms Meaning.K2.blockAtC_quiet
#print axioms Meaning.K2.k5AtN_quiet
#print axioms Meaning.K2.seatedClaims_quiet
#print axioms Meaning.K2.k7Of_quiet
#print axioms Meaning.K2.k8Whole_quiet
#print axioms Meaning.K2.headMerge11_quiet
#print axioms Meaning.K2.closeOf_byQ
#print axioms Meaning.K2.batchW_byQ
#print axioms Meaning.K2.headFrontQ_byQ
#print axioms Meaning.K2.headOpenQ_byQ
#print axioms Meaning.K2.finishFrontQ_byQ
#print axioms Meaning.K2.finishBehindQ_byQ
#print axioms VerifiableInference.Desc.K13.atM3_keeps
#print axioms VerifiableInference.Desc.Keeps.andThen_fits
#print axioms VerifiableInference.Desc.K1.sendAtS_fits
#print axioms VerifiableInference.Desc.K13.rowsB_keeps
#print axioms VerifiableInference.Desc.K13.Law.atFinish_keeps
#print axioms VerifiableInference.Desc.First.K2.yes_keeps_whole
#print axioms VerifiableInference.Desc.Ground.GroundKeeps.quiet

-- upstream chain, printed separately (ruling 177): BothFrontS side
#print axioms VerifiableInference.Desc.First.K2.keepsBoth_front
#print axioms VerifiableInference.Desc.First.K2.both_front_good
#print axioms VerifiableInference.Desc.First.K2.both_front
#print axioms VerifiableInference.Desc.First.K2.keepsS_k2
#print axioms VerifiableInference.Desc.First.K2.k1Share
#print axioms VerifiableInference.Desc.First.K2.lengths_of_desc
#print axioms VerifiableInference.Desc.First.K2.thePure_keeps
#print axioms VerifiableInference.Desc.First.K2.lotKeeps_k2_inv
#print axioms VerifiableInference.Desc.First.K2.lotKeeps_k2_ans
#print axioms VerifiableInference.Desc.First.K2.rides_inv
#print axioms VerifiableInference.Desc.First.K2.rides_ans
#print axioms VerifiableInference.Desc.Keeps1.pureZ_front
#print axioms ProofFile.Law.descPure_made

-- upstream lemmas called directly by FirstShapeOpen / FirstShapeSeat
#print axioms Johnson.Desc.First.Walk.Law.pendingRowO_spec
#print axioms VerifiableInference.Desc.First.K2.sameRows_closeLedgers
#print axioms VerifiableInference.Desc.First.K2.sameRows_groups
#print axioms OnBytes.Slice.form_parts
#print axioms Meaning.K2.s0_firstT

-- FirstShapeReach (the front: StOk at every reached state)
#print axioms FlashVerify.Serial.FirstShapeOk.reach_stOkOpen
#print axioms FlashVerify.Serial.FirstShapeOk.pub_eq
#print axioms FlashVerify.Serial.FirstShapeOk.chain_eq_of_fileDescBy
#print axioms FlashVerify.Serial.FirstShapeOk.sampleGoodS_of_empty
#print axioms FlashVerify.Serial.FirstShapeOk.sampleGoodS_startS
#print axioms FlashVerify.Serial.FirstShapeOk.reach_stOk
-- upstream lemmas called directly by FirstShapeReach (keepsBoth_front and s0_firstT are printed above)
#print axioms VerifiableInference.Desc.First.K2.goodS_of_reach
#print axioms VerifiableInference.Desc.First.K2.sampleGoodS_iff
#print axioms Johnson.Desc.First.Walk.Tied.reach_raw
#print axioms VerifiableInference.Desc.Keeps.steps_of_fits
#print axioms VerifiableInference.Desc.Keeps.planOk_blocks
