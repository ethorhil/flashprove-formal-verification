import FlashVerify.Contract.QBlockStep
import FlashVerify.Lane.Batch.K10Place
import FlashVerify.Contract.QOneChunk
import FlashVerify.Lane.Batch.FirstSplitRead
import FlashVerify.Lane.Batch.FirstSplitWrite
import FlashVerify.Lane.Batch.K10QHist
import FlashVerify.Lane.Batch.K10QErase
import FlashVerify.Lane.Batch.K9ShutErase
import FlashVerify.Lane.Batch.K10QExit
import FlashVerify.Lane.Batch.K9ShutExit
import FlashVerify.Lane.Batch.K9ShutForms
import FlashVerify.Lane.Batch.K9ShutDuty
import FlashVerify.Lane.Batch.K9ShutPlace
import FlashVerify.Lane.Batch.K10QDuty
import FlashVerify.Lane.Batch.K10QDutyPlace
import FlashVerify.Lane.Batch.K9DoorErase

/-! Axiom audit for Batch (8)'s run-Q pieces D1 (`Contract/QBlockStep.lean`), D2
(`Lane/Batch/K10Place.lean`), D3 (`Contract/QOneChunk.lean`), D4 (`Lane/Batch/FirstSplitRead.lean`,
`Lane/Batch/FirstSplitWrite.lean`) D4b (`Lane/Batch/K10QHist.lean`) and D8's close[1]/close[2]
cases (`Lane/Batch/K10QErase.lean`, `Lane/Batch/K9ShutErase.lean`), chunk D's exit law
(`Lane/Batch/K10QExit.lean`) and close[2]'s (`Lane/Batch/K9ShutExit.lean`,
`Lane/Batch/K9ShutForms.lean`), and close[2]'s duty (`Lane/Batch/K9ShutDuty.lean`, `Lane/Batch/K9ShutPlace.lean`), rulings 243, 309; chunk D's duty (`Lane/Batch/K10QDuty.lean`, `Lane/Batch/K10QDutyPlace.lean`); close[0]'s E2 (`Lane/Batch/K9DoorErase.lean`).

A focused audit on the `Cut353.lean` pattern: its import closure is those modules'. Imported by
`FlashVerify/Axioms.lean` since integrator batch 5 (`28961c9a`). -/

#print axioms FlashVerify.Front.RunSt.QBlock.segmentQ_of_block
#print axioms FlashVerify.Front.RunSt.QBlock.segmentQ_of_plainBlock
#print axioms FlashVerify.Front.RunSt.QBlock.getElem_blocks_at_link
#print axioms FlashVerify.Lane.Batch.K10Place.closeAddresses_eq
#print axioms FlashVerify.Lane.Batch.K10Place.linkAt_close
#print axioms FlashVerify.Lane.Batch.K10Place.guarded_close_getElem
#print axioms FlashVerify.Lane.Batch.K10Place.step_guarded_place
#print axioms FlashVerify.Lane.Batch.K10Place.close1_step
#print axioms FlashVerify.Front.RunSt.QBlock.chunkFwd_proofOne
#print axioms FlashVerify.Front.RunSt.QBlock.chunkFwd_proofOne_cells
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.read_pins
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.blob_of_pins
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.st_of_pins
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.here_of_pins
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.check_of_pins
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.st_of_rel
#print axioms FlashVerify.Lane.Batch.FirstSplitRead.here_of_rel
#print axioms FlashVerify.Lane.Batch.FirstSplitWrite.write_st_here
#print axioms FlashVerify.Lane.Batch.FirstSplitWrite.write_all
#print axioms FlashVerify.Lane.Batch.K10QHist.claimRelD_wit
#print axioms FlashVerify.Lane.Batch.K10QHist.claimRelD_close
#print axioms FlashVerify.Lane.Batch.K10QErase.putRec_erasedCore
#print axioms FlashVerify.Lane.Batch.K9ShutErase.shut_erasedCore
#print axioms FlashVerify.Lane.Batch.K10QExit.write_putRec
#print axioms FlashVerify.Lane.Batch.K10QExit.exit_claimRelD
#print axioms FlashVerify.Lane.Batch.K9ShutExit.rest_putLink
#print axioms FlashVerify.Lane.Batch.K9ShutExit.write_shut
#print axioms FlashVerify.Lane.Batch.K9ShutExit.exit_claimRelD_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.frameAt_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.frameAt_erase_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.formAt_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.slotOf_erase_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.formTie_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.orderAll_shut
#print axioms FlashVerify.Lane.Batch.K9ShutForms.exit_claimRelD_shut'
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.chunkFwd_lens
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.rel_shut
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.shut_fwd
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.shutDuty
#print axioms FlashVerify.Lane.Batch.K9ShutPlace.shut_step
#print axioms FlashVerify.Lane.Batch.K9ShutPlace.close2_step
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.shut_fwd_of_place
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.shutDuty_of_place
#print axioms FlashVerify.Lane.Batch.K9ShutDuty.shutDuty_frame
#print axioms FlashVerify.Lane.Batch.K10QDuty.rel_close
#print axioms FlashVerify.Lane.Batch.K10QDuty.close_fwd
#print axioms FlashVerify.Lane.Batch.K10QDuty.closeDuty
#print axioms FlashVerify.Lane.Batch.K10QDutyPlace.close1_rounds
#print axioms FlashVerify.Lane.Batch.K10QDutyPlace.kcirc_congr
#print axioms FlashVerify.Lane.Batch.K10QDutyPlace.close_fwd_of_place
#print axioms FlashVerify.Lane.Batch.K10QDutyPlace.closeDuty_of_place
#print axioms FlashVerify.Lane.Batch.K9DoorErase.oracle_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.rowBits_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.placeBits_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.tableBits_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.tableThere_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.placeFits_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.map_modify_comm
#print axioms FlashVerify.Lane.Batch.K9DoorErase.takeMaskL_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.takeMaskP_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.equation_eraseLink
#print axioms FlashVerify.Lane.Batch.K9DoorErase.messageNow_eraseFrame
#print axioms FlashVerify.Lane.Batch.K9DoorErase.termsRow_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.takeN_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.ex_map_bind
#print axioms FlashVerify.Lane.Batch.K9DoorErase.ex_bind_map
#print axioms FlashVerify.Lane.Batch.K9DoorErase.ex_map_pure
#print axioms FlashVerify.Lane.Batch.K9DoorErase.ex_map_ite
#print axioms FlashVerify.Lane.Batch.K9DoorErase.asRow_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.group_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.stErase_withRow_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.rowL_stErase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.addRowP_erase
#print axioms FlashVerify.Lane.Batch.K9DoorErase.there_bind_erase'
#print axioms FlashVerify.Lane.Batch.K9DoorErase.door_erase
