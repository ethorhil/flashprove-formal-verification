import FlashVerify.Serial.FirstFrameOrder
import Johnson.AtFull.Shape.CarriedRowsOrder
import Johnson.IMR.SeatKeeps
import Johnson.IMR.KeepsSeat
import Johnson.IMR.FrAll
import Johnson.IMR.FrK2
import Johnson.IMR.RowsSent
import Johnson.Goal.Meaning.RecQuiet
import Johnson.Goal.Meaning.RecSeated
import Johnson.Goal.Meaning.RecK7
import Johnson.Desc.AtSeats.StatementSeat
import Johnson.Desc.K12.SeatLaws
import Johnson.Desc.ProofFile.Law.MakerPublic
import Johnson.Top.H0.Walk.Reach

/-! Axiom audit for `Serial/FirstFrameOrder.lean` (`OrderAll`'s 12 frame-copy paths at every state
reached in the first chain's front; Lead 5 rulings 199/200), Front 4.4.

A focused audit on the `Cut353.lean` pattern. Not imported by `FlashVerify/Axioms.lean` (a shared
file). The upstream chain is printed separately (ruling 177): the two seat instances, every lemma
`seatKeeps_carr`'s and `seatBack_carr`'s bodies call, the seat theorem and its direct calls, the
reach bridge and the start. -/

#print axioms FlashVerify.Serial.FirstShapeOk.FrameOrd
#print axioms FlashVerify.Serial.FirstShapeOk.frameAt_mem
#print axioms FlashVerify.Serial.FirstShapeOk.frameOrd_of_eachF
#print axioms FlashVerify.Serial.FirstShapeOk.reach_of_fitsP
#print axioms FlashVerify.Serial.FirstShapeOk.reach_frameOrd
#print axioms FlashVerify.Serial.FirstShapeOk.pub_eq
#print axioms FlashVerify.Serial.FirstShapeOk.chain_eq_of_fileDescBy

-- upstream: the carried-rows instances and every lemma their bodies call (ruling 177)
#print axioms Johnson.AtFull.Shape.seatKeeps_carr
#print axioms Johnson.AtFull.Shape.seatBack_carr
#print axioms Johnson.AtFull.Shape.carr_ord
#print axioms Johnson.AtFull.Shape.carrStays_up
#print axioms Johnson.AtFull.Shape.whole_carr
#print axioms Johnson.AtFull.Shape.fn_carr
#print axioms Johnson.AtFull.Shape.closing_order
#print axioms Johnson.AtFull.Shape.closeFrame_order
#print axioms Johnson.AtFull.Shape.closing_carr
#print axioms Johnson.AtFull.Shape.closeOf_carr
#print axioms Johnson.AtFull.Shape.batch_carr
#print axioms Meaning.K2.whole_mono
#print axioms Meaning.K2.framesOf_fr
#print axioms Meaning.K2.firstAtS_fr
#print axioms Meaning.K2.laterAt_fr
#print axioms Meaning.K2.whole_fr
#print axioms Meaning.K2.readsQuietAt_quiet
#print axioms Meaning.K2.theStated_quiet
#print axioms Meaning.K2.blockAtC_quiet
#print axioms Meaning.K2.k5AtN_quiet
#print axioms Meaning.K2.seatedClaims_quiet
#print axioms Meaning.K2.k7Of_quiet
#print axioms Meaning.K2.k8Whole_quiet
#print axioms Meaning.K2.headMerge11_quiet
#print axioms Meaning.K2.ef_same
#print axioms Meaning.K2.atM3_fr
#print axioms Meaning.K2.atM4_fr
#print axioms Meaning.K2.sendAtS_fr
#print axioms VerifiableInference.Desc.First.K2.k2_rf
#print axioms VerifiableInference.Desc.First.K2.headFrontQ_rf
#print axioms VerifiableInference.Desc.First.K2.headOpenQ_rf
#print axioms VerifiableInference.Desc.First.K2.finishFrontQ_rf
#print axioms VerifiableInference.Desc.First.K2.finishBehindQ_rf
#print axioms VerifiableInference.Desc.K12.Seat.atFinish_ok

-- upstream: the seat theorem and its direct calls
#print axioms Meaning.K2.descPure_flat
#print axioms Meaning.K2.pureZ_flat
#print axioms Meaning.K2.thePure_keeps
#print axioms Meaning.K2.thePure_all
#print axioms Meaning.K2.pub_firstTree
#print axioms ProofFile.Law.descPure_made

-- upstream: the reach bridge, the plan tests, the front's length, the start
#print axioms VerifiableInference.Desc.Keeps.fits_of_decides
#print axioms VerifiableInference.Desc.Keeps.steps_of_fits
#print axioms VerifiableInference.Desc.Keeps.planOk_blocks
#print axioms Johnson.Desc.First.Walk.Tied.reach_raw
#print axioms VerifiableInference.Desc.First.K2.keepsBoth_front
#print axioms Johnson.AtFull.Shape.start_ord
#print axioms Johnson.AtFull.Shape.carrOrd_none
#print axioms Meaning.K2.s0_first
