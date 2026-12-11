import FlashVerify.Lane.Batch.Claims
import FlashVerify.Lane.Batch.K13Front
import FlashVerify.Lane.Batch.K13Quiet
import FlashVerify.Lane.Batch.K10
import FlashVerify.Lane.Batch.K10Kind
import FlashVerify.Lane.Batch.K9Batch
import FlashVerify.Lane.Batch.K13Rows
import FlashVerify.Lane.Batch.K9One
import FlashVerify.Lane.Batch.K13Batt
import FlashVerify.Lane.Batch.K9Sums
import FlashVerify.Lane.Batch.K13Pile
import FlashVerify.Contract.LogSplitR
import FlashVerify.Lane.Batch.FormRecipe
import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Lane.Batch.FormByValue
import FlashVerify.Lane.Batch.K9AddRows
import FlashVerify.Lane.Batch.MaskCarry
import FlashVerify.Lane.Batch.MaskCarryG29
import FlashVerify.Lane.Batch.FormRecipeEq
import FlashVerify.Lane.Batch.MaskCarryK2
import FlashVerify.Lane.Batch.K10CoreView
import FlashVerify.Lane.Batch.K13Effects
import FlashVerify.Lane.Batch.K13RowsEffects
import FlashVerify.Lane.Batch.K13RecipeShape
import FlashVerify.Lane.Batch.K13Chunk
import FlashVerify.Lane.Batch.K13Export
import FlashVerify.Lane.Batch.OwnBatchFits
import FlashVerify.Lane.Batch.K10Vals
import FlashVerify.Lane.Batch.K13Recipes
import FlashVerify.Lane.Batch.K13Seq
import FlashVerify.Lane.Batch.K13Step
import FlashVerify.Lane.Batch.K9Seq
import FlashVerify.Lane.Batch.K9Step
import FlashVerify.Lane.Batch.K9Chunk
import FlashVerify.Lane.Batch.K9ShutState
import FlashVerify.Lane.Batch.K9ShutStep
import FlashVerify.Lane.Batch.K10Seq
import FlashVerify.Lane.Batch.K10Step
import FlashVerify.Lane.Batch.K10Chunk
import FlashVerify.Lane.Batch.K10Checks
import FlashVerify.Lane.Batch.K10ShapeRow
import FlashVerify.Lane.Batch.K10RowIn
import FlashVerify.Lane.Batch.K10RowCheck
import FlashVerify.Lane.Batch.K10RowItems
import FlashVerify.Lane.Batch.ClaimSplit
import FlashVerify.Lane.Batch.K10Delta
import FlashVerify.Lane.Batch.K10Wire
import FlashVerify.Lane.Batch.K10RowRead
import FlashVerify.Lane.Batch.K10RowCut
import FlashVerify.Lane.Batch.K10RowVals
import FlashVerify.Lane.Batch.K10RowPlan
import FlashVerify.Lane.Batch.K10ChunkSound
import FlashVerify.Lane.Batch.K10OutCut
import FlashVerify.Lane.Batch.K10StepRow
import FlashVerify.Lane.Batch.K9Bounds
import FlashVerify.Lane.Batch.K9Carry
import FlashVerify.Lane.Batch.K9CarrySteps
import FlashVerify.Lane.Batch.K9CheckedDraw
import FlashVerify.Lane.Batch.K9DrawChecks
import FlashVerify.Lane.Batch.K9GuardAdds
import FlashVerify.Lane.Batch.K9GuardRows
import FlashVerify.Lane.Batch.K13Alloc
import FlashVerify.Lane.Batch.K13Statement
import FlashVerify.Lane.Batch.K13Tables
import FlashVerify.Lane.Batch.K9SourceViews
import FlashVerify.Lane.Batch.K9WordRows
import FlashVerify.Lane.Batch.K9WordEffects
import FlashVerify.Lane.Batch.K13Core
import FlashVerify.Lane.Batch.K13ArmRead
import FlashVerify.Lane.Batch.K13RowClauses
import FlashVerify.Lane.Batch.K13TableRead
import FlashVerify.Lane.Batch.K9NestedWords
import FlashVerify.Lane.Batch.K9PhysicalAdds
import FlashVerify.Lane.Batch.K9PhysicalSources
import FlashVerify.Lane.Batch.K9RunZero
import FlashVerify.Lane.Batch.K9SourceUpdate
import FlashVerify.Lane.Batch.K9UpdateFold
import FlashVerify.Lane.Batch.K13Cost
import FlashVerify.Lane.Batch.K13EvalShape
import FlashVerify.Lane.Batch.K13ValueCore
import FlashVerify.Lane.Batch.K9StaticPowers
import FlashVerify.Lane.Batch.K9StaticProgram
import FlashVerify.Lane.Batch.K9StaticUpdates
import FlashVerify.Lane.Batch.K9WeightedProgram
import FlashVerify.Lane.Batch.BX2Sparse
import FlashVerify.Lane.Batch.K10DoorOrder
import FlashVerify.Lane.Batch.ClaimPlanShape
import FlashVerify.Lane.Batch.FormTieDoor
import FlashVerify.Lane.Batch.K4FrontP
import FlashVerify.Lane.Batch.LinkHWrite
import FlashVerify.Lane.Batch.RecipeV
import FlashVerify.Lane.Batch.DoorClosed
import FlashVerify.Lane.Batch.K13PadRep
import FlashVerify.Lane.Batch.BatchIdx
import FlashVerify.Lane.Batch.ClaimPsi
import FlashVerify.Lane.Batch.FKeep348
import FlashVerify.Lane.Batch.K10TieRight
import FlashVerify.Lane.Batch.K10TieRightRun
import FlashVerify.Lane.Batch.K10PushRuns
import FlashVerify.Lane.Batch.K10LsCanon

/-! Axiom audit, lane Batch (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

/-! CL-1: the claim ledger (`FlashVerify.Lane.Batch.Claims`). -/
#print axioms FlashVerify.Lane.Batch.decClaim_enc
#print axioms FlashVerify.Lane.Batch.decClaims_enc
#print axioms FlashVerify.Lane.Batch.encClaim_prefix
#print axioms FlashVerify.Lane.Batch.encClaims_inj
#print axioms FlashVerify.Lane.Batch.encClaims_append
#print axioms FlashVerify.Lane.Batch.claimCut_size
#print axioms FlashVerify.Lane.Batch.claimLog_size
#print axioms FlashVerify.Lane.Batch.ClaimCut.holds_unique
#print axioms FlashVerify.Lane.Batch.withClaimsSplit
#print axioms FlashVerify.Lane.Batch.withClaimsState_rel
#print axioms FlashVerify.Lane.Batch.claimSplit
#print axioms FlashVerify.Lane.Batch.append_step
#print axioms FlashVerify.Lane.Batch.append_completes
#print axioms FlashVerify.Lane.Batch.completes_of_steps
#print axioms FlashVerify.Lane.Batch.claimsInBy_of_appends
#print axioms FlashVerify.Lane.Batch.link_claims_of_appends
#print axioms FlashVerify.Lane.Batch.accepts_of_cells
#print axioms FlashVerify.Lane.Batch.ClaimLog.holds_inv
#print axioms FlashVerify.Lane.Batch.read_step
#print axioms FlashVerify.Lane.Batch.read_end
#print axioms FlashVerify.Lane.Batch.readDigest
#print axioms FlashVerify.Lane.Batch.claimRead
#print axioms FlashVerify.Lane.Batch.afterStep_of_fact
#print axioms FlashVerify.Lane.Batch.after_completes
#print axioms FlashVerify.Lane.Batch.afterIn_of_facts
#print axioms FlashVerify.Lane.Batch.ClaimAppend.Fact.factB
#print axioms FlashVerify.Lane.Batch.ClaimLedger.InvR.inv
#print axioms FlashVerify.Lane.Batch.claimStep_of_runFact
#print axioms FlashVerify.Lane.Batch.append_stepR
#print axioms FlashVerify.Lane.Batch.append_completesR
#print axioms FlashVerify.Lane.Batch.ClaimLedger.afterB_all
#print axioms FlashVerify.Lane.Batch.claimsInBy_of_appendsR
#print axioms FlashVerify.Lane.Batch.ClaimLog.holds_invR
#print axioms FlashVerify.Lane.Batch.rdN_dec
#print axioms FlashVerify.Lane.Batch.rdE_dec
#print axioms FlashVerify.Lane.Batch.rdList_dec
#print axioms FlashVerify.Lane.Batch.Codec.decL_enc
#print axioms FlashVerify.Lane.Batch.Codec.decL_dec
#print axioms FlashVerify.Lane.Batch.Codec.prefix_inj
#print axioms FlashVerify.Lane.Batch.Codec.encL_inj
#print axioms FlashVerify.Lane.Batch.Codec.decAll_enc
#print axioms FlashVerify.Lane.Batch.Codec.decAll_self
#print axioms FlashVerify.Lane.Batch.Codec.decAll_dec
#print axioms FlashVerify.Lane.Batch.canonE_addE
#print axioms FlashVerify.Lane.Batch.canonE_subE
#print axioms FlashVerify.Lane.Batch.canonE_negE
#print axioms FlashVerify.Lane.Batch.canonE_scaleE
#print axioms FlashVerify.Lane.Batch.canonE_mulE
#print axioms FlashVerify.Lane.Batch.canonE_zeroE
#print axioms FlashVerify.Lane.Batch.canonE_oneE
#print axioms FlashVerify.Lane.Batch.canonE_powE
#print axioms FlashVerify.Lane.Batch.rdEnt_dec
#print axioms FlashVerify.Lane.Batch.rdSlot_dec
#print axioms FlashVerify.Lane.Batch.rdRun_dec
#print axioms FlashVerify.Lane.Batch.decClaim_dec
#print axioms FlashVerify.Lane.Batch.dec_canon
#print axioms FlashVerify.Lane.Batch.claimCodec
#print axioms FlashVerify.Lane.Batch.decClaims_dec
#print axioms FlashVerify.Lane.Batch.decAllClaims_enc
#print axioms FlashVerify.Lane.Batch.decAllClaims_dec
#print axioms FlashVerify.Lane.Batch.ClaimAppend.Fact.ofDec
#print axioms FlashVerify.Lane.Batch.ClaimAppend.FactB.ofDec
#print axioms FlashVerify.Lane.Batch.ClaimLog.holds_push
#print axioms FlashVerify.Lane.Batch.claim_chunk_step
#print axioms FlashVerify.Lane.Batch.claim_chunk_completes
#print axioms FlashVerify.Lane.Batch.claimPos_size
#print axioms FlashVerify.Lane.Batch.pushB_zipIdx
#print axioms FlashVerify.Lane.Batch.ClaimPos.holds_push
#print axioms FlashVerify.Lane.Batch.channel_read
#print axioms FlashVerify.Lane.Batch.claimRead_channel

/-! K13-1: the block `frontB` (`FlashVerify.Lane.Batch.K13Front`). -/
#print axioms FlashVerify.Lane.Batch.K13Front.front_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Front.frontB_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Front.soundness
#print axioms FlashVerify.Lane.Batch.K13Front.completeness
#print axioms FlashVerify.Lane.Batch.K13Front.frontB_sound
#print axioms FlashVerify.Lane.Batch.K13Front.prover_of
#print axioms FlashVerify.Lane.Batch.K13Front.frontB_complete
#print axioms FlashVerify.Lane.Batch.K13Front.atS_part

/-! K13-3: the block `quietB` (`FlashVerify.Lane.Batch.K13Quiet`). -/
#print axioms FlashVerify.Lane.Batch.K13Quiet.quiet_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Quiet.quietB_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Quiet.soundness
#print axioms FlashVerify.Lane.Batch.K13Quiet.completeness
#print axioms FlashVerify.Lane.Batch.K13Quiet.quietB_sound
#print axioms FlashVerify.Lane.Batch.K13Quiet.quietB_complete

/-! K10-1: the closing of a link (`FlashVerify.Lane.Batch.K10`). -/
#print axioms FlashVerify.Lane.Batch.K10.foldChain_cons
#print axioms FlashVerify.Lane.Batch.K10.roundsMeans_iff
#print axioms FlashVerify.Lane.Batch.K10.closeFrame_ok_iff
#print axioms FlashVerify.Lane.Batch.K10.kind_ok_iff
#print axioms FlashVerify.Lane.Batch.K10.kind_rounds
#print axioms FlashVerify.Lane.Batch.K10.closeFrame_clears
#print axioms FlashVerify.Lane.Batch.K10.foldClaimRound_tie
#print axioms FlashVerify.Lane.Batch.K10.foldClaimRound_tw
#print axioms FlashVerify.Lane.Batch.K10.batch_target
#print axioms FlashVerify.Lane.Batch.K10.tw_madd

/-! K9-1: the batching draw (`FlashVerify.Lane.Batch.K9Batch`). -/
#print axioms FlashVerify.Lane.Batch.K9Batch.soundness
#print axioms FlashVerify.Lane.Batch.K9Batch.completeness
#print axioms FlashVerify.Lane.Batch.K9Batch.localLength_eq
#print axioms FlashVerify.Lane.Batch.K9Batch.drawnClean_ok_iff
#print axioms FlashVerify.Lane.Batch.K9Batch.decide_ok_iff
#print axioms FlashVerify.Lane.Batch.K9Batch.ledgerEmpty_drawPart
#print axioms FlashVerify.Lane.Batch.K9Batch.guards_iff
#print axioms FlashVerify.Lane.Batch.K9Batch.rel_post
#print axioms FlashVerify.Lane.Batch.K9Batch.draw_sound
#print axioms FlashVerify.Lane.Batch.K9Batch.draw_complete
#print axioms FlashVerify.Lane.Batch.K9Batch.fits
#print axioms FlashVerify.Lane.Batch.K9Batch.draw_step
#print axioms FlashVerify.Lane.Batch.K9Batch.batch_decide
#print axioms FlashVerify.Lane.Batch.K9Batch.batch_step

/-! K13-4: the blocks `rowsB` and `oneRowB` (`FlashVerify.Lane.Batch.K13Rows`). -/
#print axioms FlashVerify.Lane.Batch.K13Rows.rows_eq_ground
#print axioms FlashVerify.Lane.Batch.K13Rows.localOk_of_rows
#print axioms FlashVerify.Lane.Batch.K13Rows.rowsB_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Rows.soundness
#print axioms FlashVerify.Lane.Batch.K13Rows.completeness
#print axioms FlashVerify.Lane.Batch.K13Rows.rowsB_sound
#print axioms FlashVerify.Lane.Batch.K13Rows.rowsB_complete
#print axioms FlashVerify.Lane.Batch.K13Rows.oneRowB_ok_iff
#print axioms FlashVerify.Lane.Batch.K13Rows.oneSoundness
#print axioms FlashVerify.Lane.Batch.K13Rows.oneCompleteness
#print axioms FlashVerify.Lane.Batch.K13Rows.oneRowB_sound
#print axioms FlashVerify.Lane.Batch.K13Rows.oneRowB_complete
#print axioms FlashVerify.Lane.Batch.K13Rows.atS_getSet

/-! K9-2 (K9-2b): claim intake with K8's claims spliced in, and the one equation (`FlashVerify.Lane.Batch.K9One`). -/
#print axioms FlashVerify.Lane.Batch.K9One.bind_ok_iff
#print axioms FlashVerify.Lane.Batch.K9One.need_ok_iff
#print axioms FlashVerify.Lane.Batch.K9One.there_ok_iff
#print axioms FlashVerify.Lane.Batch.K9One.pure_ok_iff
#print axioms FlashVerify.Lane.Batch.K9One.readOne
#print axioms FlashVerify.Lane.Batch.K9One.intake
#print axioms FlashVerify.Lane.Batch.K9One.handed
#print axioms FlashVerify.Lane.Batch.K9One.decClaims_succ
#print axioms FlashVerify.Lane.Batch.K9One.intake_of_dec
#print axioms FlashVerify.Lane.Batch.K9One.handed_zero
#print axioms FlashVerify.Lane.Batch.K9One.handed_succ
#print axioms FlashVerify.Lane.Batch.K9One.handed_of_dec
#print axioms FlashVerify.Lane.Batch.K9One.intake_of_all
#print axioms FlashVerify.Lane.Batch.K9One.k8Logged
#print axioms FlashVerify.Lane.Batch.K9One.splice
#print axioms FlashVerify.Lane.Batch.K9One.intakeR
#print axioms FlashVerify.Lane.Batch.K9One.handedR
#print axioms FlashVerify.Lane.Batch.K9One.addList_splice
#print axioms FlashVerify.Lane.Batch.K9One.intake_readsR
#print axioms FlashVerify.Lane.Batch.K9One.chan_of_channel
#print axioms FlashVerify.Lane.Batch.K9One.chan_of_cut
#print axioms FlashVerify.Lane.Batch.K9One.claimsUpTo_zero
#print axioms FlashVerify.Lane.Batch.K9One.claimsUpTo_add
#print axioms FlashVerify.Lane.Batch.K9One.claimsUpTo_congr
#print axioms FlashVerify.Lane.Batch.K9One.claimsUpTo_splice
#print axioms FlashVerify.Lane.Batch.K9One.invR_upTo
#print axioms FlashVerify.Lane.Batch.K9One.k8Logged_on
#print axioms FlashVerify.Lane.Batch.K9One.intake_link
#print axioms FlashVerify.Lane.Batch.K9One.intake_link_cut
#print axioms FlashVerify.Lane.Batch.K9One.adds_of_intake
#print axioms FlashVerify.Lane.Batch.K9One.total
#print axioms FlashVerify.Lane.Batch.K9One.OneOk
#print axioms FlashVerify.Lane.Batch.K9One.door_ok_iff
#print axioms FlashVerify.Lane.Batch.K9One.oneEquation_rounds
#print axioms FlashVerify.Lane.Batch.K9One.oneDecide
#print axioms FlashVerify.Lane.Batch.K9One.oneEquation_decide
#print axioms FlashVerify.Lane.Batch.K9One.oneEquation_step
#print axioms FlashVerify.Lane.Batch.K9One.oneEquation_blockStep
#print axioms FlashVerify.Lane.Batch.K9One.oneEquation_ok_iff

/-! K10-1 (part 2): readings, chains, the BAT gadget, the lane theorems. -/
#print axioms FlashVerify.Lane.Batch.K10.batch_mask
#print axioms FlashVerify.Lane.Batch.K10.foldMaskForm_zero
#print axioms FlashVerify.Lane.Batch.K10.tw_foldl_mul
#print axioms FlashVerify.Lane.Batch.K10.tw_map_mul_getD
#print axioms FlashVerify.Lane.Batch.K10.closeOut_target
#print axioms FlashVerify.Lane.Batch.K10.closeOut_gamma
#print axioms FlashVerify.Lane.Batch.K10.closeOut_d0
#print axioms FlashVerify.Lane.Batch.K10.closeOut_link
#print axioms FlashVerify.Lane.Batch.K10.guards_batch
#print axioms FlashVerify.Lane.Batch.K10.horner_chain
#print axioms FlashVerify.Lane.Batch.K10.fold_chain
#print axioms FlashVerify.Lane.Batch.K10.s_chain
#print axioms FlashVerify.Lane.Batch.K10.bat_soundness
#print axioms FlashVerify.Lane.Batch.K10.bat_completeness
#print axioms FlashVerify.Lane.Batch.K10.bat_localLength
#print axioms FlashVerify.Lane.Batch.K10.k10_sound
#print axioms FlashVerify.Lane.Batch.K10.k10_mask

/-! K13-2: the block `claimCombinationBlock` (`FlashVerify.Lane.Batch.K13Batt`). -/
#print axioms FlashVerify.Lane.Batch.K13Batt.takeMasksInto_length
#print axioms FlashVerify.Lane.Batch.K13Batt.takeMasksP_length
#print axioms FlashVerify.Lane.Batch.K13Batt.powersLoop_length
#print axioms FlashVerify.Lane.Batch.K13Batt.chiOf_length
#print axioms FlashVerify.Lane.Batch.K13Batt.claimOf_vars
#print axioms FlashVerify.Lane.Batch.K13Batt.hidingEntries_plain
#print axioms FlashVerify.Lane.Batch.K13Batt.heard_ok
#print axioms FlashVerify.Lane.Batch.K13Batt.runSum_ok
#print axioms FlashVerify.Lane.Batch.K13Batt.rowMaps_length
#print axioms FlashVerify.Lane.Batch.K13Batt.batt_eq
#print axioms FlashVerify.Lane.Batch.K13Batt.claimCombination_decide
#print axioms FlashVerify.Lane.Batch.K13Batt.claimCombination_eq
#print axioms FlashVerify.Lane.Batch.K13Batt.claimCombination_ok
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_powersLoop
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_chi
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_foldl_target
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_target
#print axioms FlashVerify.Lane.Batch.K13Batt.plain3_moment
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_claimAfter
#print axioms FlashVerify.Lane.Batch.K13Batt.rowMaps_eq
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_eqEval
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_polyAt_plain
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_hidingWalk
#print axioms FlashVerify.Lane.Batch.K13Batt.row_soundness
#print axioms FlashVerify.Lane.Batch.K13Batt.row_completeness
#print axioms FlashVerify.Lane.Batch.K13Batt.sum_zip_pow
#print axioms FlashVerify.Lane.Batch.K13Batt.tw_target_sum
#print axioms FlashVerify.Lane.Batch.K13Batt.row_fields
#print axioms FlashVerify.Lane.Batch.K13Batt.rows_chain
#print axioms FlashVerify.Lane.Batch.K13Batt.rounds_chain
#print axioms FlashVerify.Lane.Batch.K13Batt.roundP_of_spec
#print axioms FlashVerify.Lane.Batch.K13Batt.hideM_cons
#print axioms FlashVerify.Lane.Batch.K13Batt.local_soundness
#print axioms FlashVerify.Lane.Batch.K13Batt.local_completeness
#print axioms FlashVerify.Lane.Batch.K13Batt.claimCombination_sound
#print axioms FlashVerify.Lane.Batch.K13Batt.claimCombination_complete
#print axioms FlashVerify.Lane.Batch.K13Batt.fit_cons
#print axioms FlashVerify.Lane.Batch.K13Batt.sentE_of_items
#print axioms FlashVerify.Lane.Batch.K13Batt.oneDrawn_of_eq
#print axioms FlashVerify.Lane.Batch.K13Batt.fit_rounds
#print axioms FlashVerify.Lane.Batch.K13Batt.roundsRep_of_fit

/-! K10-2: K10's kind and its 25 written instances (`FlashVerify.Lane.Batch.K10Kind`). -/
#print axioms FlashVerify.Lane.Batch.K10Kind.census_tie
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_length
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_closed
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_get
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_rounds
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_plan
#print axioms FlashVerify.Lane.Batch.K10Kind.pars_sent
#print axioms FlashVerify.Lane.Batch.K10Kind.inst_shape
#print axioms FlashVerify.Lane.Batch.K10Kind.inst_ok_iff
#print axioms FlashVerify.Lane.Batch.K10Kind.group_h_zero
#print axioms FlashVerify.Lane.Batch.K10Kind.guards_h_zero

/-! K9-3: K9's sums and the adding of a claim (`FlashVerify.Lane.Batch.K9Sums`). -/
#print axioms FlashVerify.Lane.Batch.K9Sums.weightNext_ok_iff
#print axioms FlashVerify.Lane.Batch.K9Sums.wOf_eq
#print axioms FlashVerify.Lane.Batch.K9Sums.read_wOf
#print axioms FlashVerify.Lane.Batch.K9Sums.addOne_ok_iff
#print axioms FlashVerify.Lane.Batch.K9Sums.rowOf_modRow
#print axioms FlashVerify.Lane.Batch.K9Sums.l0Of_modRow
#print axioms FlashVerify.Lane.Batch.K9Sums.setRow_self
#print axioms FlashVerify.Lane.Batch.K9Sums.update_on
#print axioms FlashVerify.Lane.Batch.K9Sums.foldl_row
#print axioms FlashVerify.Lane.Batch.K9Sums.readAcc_modRow
#print axioms FlashVerify.Lane.Batch.K9Sums.rowView_readAcc
#print axioms FlashVerify.Lane.Batch.K9Sums.readV_modify
#print axioms FlashVerify.Lane.Batch.K9Sums.entryThere_iff
#print axioms FlashVerify.Lane.Batch.K9Sums.l0Of_eq
#print axioms FlashVerify.Lane.Batch.K9Sums.addEntry_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.addSlot_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.const_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.runLoop_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.runFitsRow_iff
#print axioms FlashVerify.Lane.Batch.K9Sums.addRun_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.foldlM_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.flatMap_single
#print axioms FlashVerify.Lane.Batch.K9Sums.addOne_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.wOf_eq_wAt
#print axioms FlashVerify.Lane.Batch.K9Sums.addList_reads
#print axioms FlashVerify.Lane.Batch.K9Sums.row_sound
#print axioms FlashVerify.Lane.Batch.K9Sums.rows_sound
#print axioms FlashVerify.Lane.Batch.K9Sums.addOne_rows
#print axioms FlashVerify.Lane.Batch.K9Sums.addList_rows
#print axioms FlashVerify.Lane.Batch.K9Sums.shape
#print axioms FlashVerify.Lane.Batch.K9Sums.entryThere_eq_of_shape
#print axioms FlashVerify.Lane.Batch.K9Sums.runFitsRow_eq_of_shape
#print axioms FlashVerify.Lane.Batch.K9Sums.shape_modRow
#print axioms FlashVerify.Lane.Batch.K9Sums.runLoop_size
#print axioms FlashVerify.Lane.Batch.K9Sums.addEntry_ok
#print axioms FlashVerify.Lane.Batch.K9Sums.addRun_ok
#print axioms FlashVerify.Lane.Batch.K9Sums.addSlot_ok
#print axioms FlashVerify.Lane.Batch.K9Sums.foldlM_ok
#print axioms FlashVerify.Lane.Batch.K9Sums.foldlM_steps
#print axioms FlashVerify.Lane.Batch.K9Sums.addEntry_step
#print axioms FlashVerify.Lane.Batch.K9Sums.addRun_step
#print axioms FlashVerify.Lane.Batch.K9Sums.addEntries_steps
#print axioms FlashVerify.Lane.Batch.K9Sums.addRuns_steps
#print axioms FlashVerify.Lane.Batch.K9Sums.FormFits
#print axioms FlashVerify.Lane.Batch.K9Sums.ClaimFits
#print axioms FlashVerify.Lane.Batch.K9Sums.formFits_congr
#print axioms FlashVerify.Lane.Batch.K9Sums.addOne_ok_of_fits
#print axioms FlashVerify.Lane.Batch.K9Sums.fits_of_addOne_ok
#print axioms FlashVerify.Lane.Batch.K9Sums.addOne_rows_fits
#print axioms FlashVerify.Lane.Batch.K9Sums.ListFits
#print axioms FlashVerify.Lane.Batch.K9Sums.getD_set!_ne
#print axioms FlashVerify.Lane.Batch.K9Sums.addList_ok_of_fits
#print axioms FlashVerify.Lane.Batch.K9Sums.addList_rows_fits
#print axioms FlashVerify.Lane.Batch.K9Sums.pow_chain
#print axioms FlashVerify.Lane.Batch.K9Sums.weight_rows
#print axioms FlashVerify.Lane.Batch.K9Sums.kc_cell
#print axioms FlashVerify.Lane.Batch.K9Sums.freeSlot_read_iff
#print axioms FlashVerify.Lane.Batch.K9Sums.zero_soundness
#print axioms FlashVerify.Lane.Batch.K9Sums.zero_completeness
#print axioms FlashVerify.Lane.Batch.K9Sums.nonzero_soundness
#print axioms FlashVerify.Lane.Batch.K9Sums.nonzero_completeness
#print axioms FlashVerify.Lane.Batch.K9Sums.freeSlot_rows
#print axioms FlashVerify.Lane.Batch.K9Sums.okE_of_canonE
#print axioms FlashVerify.Lane.Batch.K9Sums.freeSlot_rows_canon
#print axioms FlashVerify.Lane.Batch.K9Sums.freeSlot_complete

/-! K13-5: the pile's side log (`FlashVerify.Lane.Batch.K13Pile`). -/
#print axioms FlashVerify.Lane.Batch.K13Pile.natC
#print axioms FlashVerify.Lane.Batch.K13Pile.prodC
#print axioms FlashVerify.Lane.Batch.K13Pile.listC
#print axioms FlashVerify.Lane.Batch.K13Pile.isoC
#print axioms FlashVerify.Lane.Batch.K13Pile.arrayC
#print axioms FlashVerify.Lane.Batch.K13Pile.encL_length
#print axioms FlashVerify.Lane.Batch.K13Pile.encL_length_const
#print axioms FlashVerify.Lane.Batch.K13Pile.slotC
#print axioms FlashVerify.Lane.Batch.K13Pile.tensorC
#print axioms FlashVerify.Lane.Batch.K13Pile.rowC
#print axioms FlashVerify.Lane.Batch.K13Pile.tensorC_length
#print axioms FlashVerify.Lane.Batch.K13Pile.rowC_length
#print axioms FlashVerify.Lane.Batch.K13Pile.withLogSplit
#print axioms FlashVerify.Lane.Batch.K13Pile.withLogState
#print axioms FlashVerify.Lane.Batch.K13Pile.withLogState_rel
#print axioms FlashVerify.Lane.Batch.K13Pile.firstLens
#print axioms FlashVerify.Lane.Batch.K13Pile.pileState
#print axioms FlashVerify.Lane.Batch.K13Pile.PileLedger.init_inv
#print axioms FlashVerify.Lane.Batch.K13Pile.PileAppend.Fact.ofDec
#print axioms FlashVerify.Lane.Batch.K13Pile.append_step
#print axioms FlashVerify.Lane.Batch.K13Pile.holds_push
#print axioms FlashVerify.Lane.Batch.K13Pile.holds_inv
#print axioms FlashVerify.Lane.Batch.K13Pile.pile_chunk_step
#print axioms FlashVerify.Lane.Batch.K13Pile.pile_of_appends
#print axioms FlashVerify.Lane.Batch.K13Pile.leaveLink_out
#print axioms FlashVerify.Lane.Batch.K13Pile.leaveLink?_out
#print axioms FlashVerify.Lane.Batch.K13Pile.clearWith_pending
#print axioms FlashVerify.Lane.Batch.K13Pile.clearWith_step
#print axioms FlashVerify.Lane.Batch.K13Pile.pileRead
#print axioms FlashVerify.Lane.Batch.K13Pile.pileRead_all
#print axioms FlashVerify.Lane.Batch.K13Pile.pileRead_state
#print axioms FlashVerify.Lane.Batch.K13Pile.atS_pile
#print axioms FlashVerify.Lane.Batch.K13Pile.enter_pending
#print axioms FlashVerify.Lane.Batch.K13Pile.front_pile_cells
#print axioms FlashVerify.Lane.Batch.K13Pile.batt_pile_cells
#print axioms FlashVerify.Lane.Batch.K13Pile.pileLen_of_count

/-! FV-1: the form `c` as a recipe (`FlashVerify.Lane.Batch.FormRecipe`). -/
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_nil
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_cons
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_append
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_mod
#print axioms FlashVerify.Lane.Batch.FormRecipe.choiceK_length
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_choice
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_insert
#print axioms FlashVerify.Lane.Batch.FormRecipe.fixK_eq
#print axioms FlashVerify.Lane.Batch.FormRecipe.lowW_length
#print axioms FlashVerify.Lane.Batch.FormRecipe.eqK_cons
#print axioms FlashVerify.Lane.Batch.FormRecipe.eqK_mul_wVal
#print axioms FlashVerify.Lane.Batch.FormRecipe.lowK_add
#print axioms FlashVerify.Lane.Batch.FormRecipe.lowK_zero
#print axioms FlashVerify.Lane.Batch.FormRecipe.lowK_sum
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.val_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.vars_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.val_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.vars_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.val_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.RT.vars_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_empty
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_ofTensor
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_add
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_plus
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_addForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.val_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_add
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_plus
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_addForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.RF.vars_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.wVal_read
#print axioms FlashVerify.Lane.Batch.FormRecipe.eqVal_eq
#print axioms FlashVerify.Lane.Batch.FormRecipe.lowSum_eq
#print axioms FlashVerify.Lane.Batch.FormRecipe.readsT_read
#print axioms FlashVerify.Lane.Batch.FormRecipe.readT_product
#print axioms FlashVerify.Lane.Batch.FormRecipe.readsT_product
#print axioms FlashVerify.Lane.Batch.FormRecipe.vars_ofProduct
#print axioms FlashVerify.Lane.Batch.FormRecipe.product_shape
#print axioms FlashVerify.Lane.Batch.FormRecipe.readsT_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.readsT_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_empty
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_ofTensor
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_add
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_plus
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_addForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.dot_of_reads
#print axioms FlashVerify.Lane.Batch.FormRecipe.Plain.inOrder
#print axioms FlashVerify.Lane.Batch.FormRecipe.Plain.le
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_empty
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_ofTensor
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_add
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_plus
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_scale
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_addForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipe.fixLow_plainT
#print axioms FlashVerify.Lane.Batch.FormRecipe.fixLow_tensors
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_switchLift
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_switchLift
#print axioms FlashVerify.Lane.Batch.FormRecipe.vars_switchLift
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_genForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.plain_genForm
#print axioms FlashVerify.Lane.Batch.FormRecipe.foldOutput_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_foldOutput
#print axioms FlashVerify.Lane.Batch.FormRecipe.foldOutput_kept
#print axioms FlashVerify.Lane.Batch.FormRecipe.keptFactor_val
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_kept
#print axioms FlashVerify.Lane.Batch.FormRecipe.addFormTo_main
#print axioms FlashVerify.Lane.Batch.FormRecipe.addFormTo_kept
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_addFormTo
#print axioms FlashVerify.Lane.Batch.FormRecipe.batchLoop_val
#print axioms FlashVerify.Lane.Batch.FormRecipe.val_batchRecipe
#print axioms FlashVerify.Lane.Batch.FormRecipe.batchLoop_vars
#print axioms FlashVerify.Lane.Batch.FormRecipe.vars_batchRecipe
#print axioms FlashVerify.Lane.Batch.FormRecipe.cells_le
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_close
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_keptRecipe
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_congr
#print axioms FlashVerify.Lane.Batch.FormRecipe.ready_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.addEntryTo_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.addTermTo_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.foldlM_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.addRunTo_c
#print axioms FlashVerify.Lane.Batch.FormRecipe.val_sumR
#print axioms FlashVerify.Lane.Batch.FormRecipe.vars_sumR
#print axioms FlashVerify.Lane.Batch.FormRecipe.FormR.vars
#print axioms FlashVerify.Lane.Batch.FormRecipe.forms_fold
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_addToGroupRow
#print axioms FlashVerify.Lane.Batch.FormRecipe.foldl_keeps
#print axioms FlashVerify.Lane.Batch.FormRecipe.runs_quiet
#print axioms FlashVerify.Lane.Batch.FormRecipe.lastOk_addScaled
#print axioms FlashVerify.Lane.Batch.FormRecipe.lastOk_quiet
#print axioms FlashVerify.Lane.Batch.FormRecipe.combine_loop
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_combine
#print axioms FlashVerify.Lane.Batch.FormRecipe.reads_batch

/-! K13-5b: the recipe payload and the witnessed side log (`FlashVerify.Contract.LogSplitR`). -/
#print axioms FlashVerify.Contract.logRelR_unique
#print axioms FlashVerify.Contract.StateRelR.ofLogsR
#print axioms FlashVerify.Contract.LogSplit.toR
#print axioms FlashVerify.Contract.logRelR_toR
#print axioms FlashVerify.Contract.Ledger.LogStateFor.toR
#print axioms FlashVerify.Contract.Ledger.LogStateFor.rel_toR
#print axioms FlashVerify.Lane.Batch.K13Pile.facC
#print axioms FlashVerify.Lane.Batch.K13Pile.recC
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeC
#print axioms FlashVerify.Lane.Batch.K13Pile.arrayE_length
#print axioms FlashVerify.Lane.Batch.K13Pile.facC_length
#print axioms FlashVerify.Lane.Batch.K13Pile.recC_length
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeC_length
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeRow
#print axioms FlashVerify.Lane.Batch.K13Pile.interpRow
#print axioms FlashVerify.Lane.Batch.K13Pile.interpRow_of
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeOf
#print axioms FlashVerify.Lane.Batch.K13Pile.pendingRowO_recipe
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeSplit
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeState
#print axioms FlashVerify.Lane.Batch.K13Pile.recipeState_rel
#print axioms FlashVerify.Lane.Batch.K13Pile.PileLedger.init_invR
#print axioms FlashVerify.Lane.Batch.K13Pile.appendR_step
#print axioms FlashVerify.Lane.Batch.K13Pile.holds_invR
#print axioms FlashVerify.Lane.Batch.K13Pile.rowFnOf
#print axioms FlashVerify.Lane.Batch.K13Pile.closing_recipe

/-! BX-1: one `Own.batch` call, cell-level spec (`FlashVerify.Lane.Batch.OwnBatch`). -/
#print axioms FlashVerify.Lane.Batch.OwnBatch.fits_of_rowIn
#print axioms FlashVerify.Lane.Batch.OwnBatch.range_map_eq
#print axioms FlashVerify.Lane.Batch.OwnBatch.spec_iff_of_batch
#print axioms FlashVerify.Lane.Batch.OwnBatch.spec_iff
#print axioms FlashVerify.Lane.Batch.OwnBatch.batch_of_spec
#print axioms FlashVerify.Lane.Batch.OwnBatch.spec_of_batch
#print axioms FlashVerify.Lane.Batch.OwnBatch.batch_main
#print axioms FlashVerify.Lane.Batch.OwnBatch.batch_kept
#print axioms FlashVerify.Lane.Batch.OwnBatch.eval_at
#print axioms FlashVerify.Lane.Batch.OwnBatch.mask_soundness
#print axioms FlashVerify.Lane.Batch.OwnBatch.mask_completeness
#print axioms FlashVerify.Lane.Batch.OwnBatch.MaskStep
#print axioms FlashVerify.Lane.Batch.OwnBatch.mask_localLength
#print axioms FlashVerify.Lane.Batch.OwnBatch.row_cells
#print axioms FlashVerify.Lane.Batch.OwnBatch.chain_spec
#print axioms FlashVerify.Lane.Batch.OwnBatch.batch_of_chain
#print axioms FlashVerify.Lane.Batch.OwnBatch.maskSpec_at

/-! FV-2: "Form by value" (`FlashVerify.Lane.Batch.FormByValue`). -/
#print axioms FlashVerify.Lane.Batch.FormByValue.mem_cons_cons
#print axioms FlashVerify.Lane.Batch.FormByValue.insertK_from
#print axioms FlashVerify.Lane.Batch.FormByValue.mergeK_from
#print axioms FlashVerify.Lane.Batch.FormByValue.keyOk_tail
#print axioms FlashVerify.Lane.Batch.FormByValue.keyOk_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.insertK_val
#print axioms FlashVerify.Lane.Batch.FormByValue.mergeK_val
#print axioms FlashVerify.Lane.Batch.FormByValue.val_toRF
#print axioms FlashVerify.Lane.Batch.FormByValue.val_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.vars_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.insertK_keys
#print axioms FlashVerify.Lane.Batch.FormByValue.mergeK_nodup
#print axioms FlashVerify.Lane.Batch.FormByValue.mergeK_keys_sub
#print axioms FlashVerify.Lane.Batch.FormByValue.length_mergeK_le
#print axioms FlashVerify.Lane.Batch.FormByValue.length_mergeK_le_self
#print axioms FlashVerify.Lane.Batch.FormByValue.length_mergeK_grid
#print axioms FlashVerify.Lane.Batch.FormByValue.toRF_mapKR
#print axioms FlashVerify.Lane.Batch.FormByValue.keyOk_mapKR
#print axioms FlashVerify.Lane.Batch.FormByValue.toRF_scale
#print axioms FlashVerify.Lane.Batch.FormByValue.toRF_insertChoice
#print axioms FlashVerify.Lane.Batch.FormByValue.toRF_fixLow
#print axioms FlashVerify.Lane.Batch.FormByValue.keyOk_fix
#print axioms FlashVerify.Lane.Batch.FormByValue.val_fixMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.vars_fixMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.keyOk_fixMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.toRF_keyed
#print axioms FlashVerify.Lane.Batch.FormByValue.writeOutR_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.reads_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.entry_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.writeOut_reads
#print axioms FlashVerify.Lane.Batch.FormByValue.writeOut_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.dot_mergeK
#print axioms FlashVerify.Lane.Batch.FormByValue.reads_fixMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.reads_closeMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.vars_closeMerge
#print axioms FlashVerify.Lane.Batch.FormByValue.rows_split
#print axioms FlashVerify.Lane.Batch.FormByValue.counts_unmerged
#print axioms FlashVerify.Lane.Batch.FormByValue.counts_merged
#print axioms FlashVerify.Lane.Batch.FormByValue.counts_over_closings

/-! K9-3 for Lookup's `BatchRows`: `Adds`, sound and complete for `addList` (`K9AddRows.lean`). -/
#print axioms FlashVerify.Lane.Batch.K9AddRows.addOne_word
#print axioms FlashVerify.Lane.Batch.K9AddRows.addList_word
#print axioms FlashVerify.Lane.Batch.K9AddRows.listFits_of_addList
#print axioms FlashVerify.Lane.Batch.K9AddRows.rows_exist
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_sound
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_complete
#print axioms FlashVerify.Lane.Batch.K9AddRows.batchRows_fields
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_append
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_split
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_slots
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_moves
#print axioms FlashVerify.Lane.Batch.K9AddRows.adds_weight

/-! BX-3 M1–M3: the mask-row stream (`FlashVerify.Lane.Batch.MaskCarry`). -/
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0Blob
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0Bytes_size
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0Bytes_inj
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0_handle_bytes
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0Blob_length
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0_cells_ell
#print axioms FlashVerify.Lane.Batch.MaskCarry.canon_foldMaskForm
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0_canon
#print axioms FlashVerify.Lane.Batch.MaskCarry.foldOutput_d0
#print axioms FlashVerify.Lane.Batch.MaskCarry.d0_read
#print axioms FlashVerify.Lane.Batch.MaskCarry.pieces_spec
#print axioms FlashVerify.Lane.Batch.MaskCarry.places_strict
#print axioms FlashVerify.Lane.Batch.MaskCarry.places_cut_stage
#print axioms FlashVerify.Lane.Batch.MaskCarry.restE_dAt
#print axioms FlashVerify.Lane.Batch.MaskCarry.carried_maskSum
#print axioms FlashVerify.Lane.Batch.MaskCarry.carried_tie
#print axioms FlashVerify.Lane.Batch.MaskCarry.Carried.read
#print axioms FlashVerify.Lane.Batch.MaskCarry.Carried.addRowS
#print axioms FlashVerify.Lane.Batch.MaskCarry.Carried.addRows
#print axioms FlashVerify.Lane.Batch.MaskCarry.rows_of_adds
#print axioms FlashVerify.Lane.Batch.MaskCarry.carried_head
#print axioms FlashVerify.Lane.Batch.MaskCarry.swRows_of_rowsMade
#print axioms FlashVerify.Lane.Batch.MaskCarry.carried_of_adds
#print axioms FlashVerify.Lane.Batch.MaskCarry.swFrame_fields
#print axioms FlashVerify.Lane.Batch.MaskCarry.ties_mask_row0
#print axioms FlashVerify.Lane.Batch.MaskCarry.ties_mask_of
#print axioms FlashVerify.Lane.Batch.MaskCarry.ties_carried

/-! BX-3 M4: G29 for the carried row without reading d (`FlashVerify.Lane.Batch.MaskCarryG29`, Codex build server). -/
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.ShapeFacts.with_d
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_spares
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_padClause
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_g29
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_g29_any_d
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.ShapeFacts.with_c
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_g29_any_c
#print axioms FlashVerify.Lane.Batch.MaskCarryG29.carried_g29_any_cd

/-! BX-3: K2 cut bits (`FlashVerify.Lane.Batch.MaskCarryK2`, Codex build server). -/
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.reqGroupAt_rest_bits
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.reqGroupsFrom_rest_bits
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.reqGroups_rest_bits
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.places_cut
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.swFrame_cut
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.frame_cut
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.swFrame_places_strict
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.reqGroupsFrom_length
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.reqGroups_size
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.target_exists
#print axioms FlashVerify.Lane.Batch.MaskCarryK2.written_closing_targets

/-! FV-1b: the recipe of `c` and of the kept forms for rows that are not quiet
(`FlashVerify.Lane.Batch.FormRecipeEq`). -/
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.RFE.val_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.RFE.val_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.readsE_ofRF_iff
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.readsE_fixLow
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.readsE_insertChoice
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.readsE_switchLift
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.dot_of_readsE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.addEntryTo_loud
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.addRunTo_loud
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.runsVal_addScaled
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.unitsVal_addScaled
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.addTermTo_none
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.addTermTo_some
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.addToGroupRowE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.combine_loopE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_combineE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_batch'
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_closeE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_batch_of'
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_close_of'
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.rowR_of_quiet
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.rowR_read
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.form_eq
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.sampleRowE_parts
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.padK_read
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.sampleRow_R
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.sampleRow_R_kept
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.val_batchRecipeE
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_kept_batch
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.reads_kept_close
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.keptR_read
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.sampleRow_keptR
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.NonQuietRecipe

/-! K10-C part 1: chunk D premises from the record (`FlashVerify.Lane.Batch.K10Seq`). -/
#print axioms FlashVerify.Lane.Batch.K10Seq.guards_of_base
#print axioms FlashVerify.Lane.Batch.K10Seq.begun_facts
#print axioms FlashVerify.Lane.Batch.K10Seq.beginRun_of_base
#print axioms FlashVerify.Lane.Batch.K10Seq.begin_of_base
#print axioms FlashVerify.Lane.Batch.K10Seq.premises_of_base
#print axioms FlashVerify.Lane.Batch.K10Seq.written_closeOut
#print axioms FlashVerify.Lane.Batch.K10Seq.h_zero_of_written
#print axioms FlashVerify.Lane.Batch.K10Seq.pile_closing_step
#print axioms FlashVerify.Lane.Batch.K10Seq.maskSum_free
#print axioms FlashVerify.Lane.Batch.K10Seq.maskSums_free
#print axioms FlashVerify.Lane.Batch.K10Seq.closing_decide
#print axioms FlashVerify.Lane.Batch.K10Seq.guarded_step_base
#print axioms FlashVerify.Lane.Batch.K10Seq.stepD_premises

/-! CL-1e: claims across the B/C cut as a plan skeleton plus a value blob
(`FlashVerify.Lane.Batch.ClaimSplit`). -/
#print axioms FlashVerify.Lane.Batch.ClaimSplit.vals_length
#print axioms FlashVerify.Lane.Batch.ClaimSplit.rebuild_skel_vals
#print axioms FlashVerify.Lane.Batch.ClaimSplit.rebuildP_enc
#print axioms FlashVerify.Lane.Batch.ClaimSplit.rebuild_dec
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skel_vals_inj
#print axioms FlashVerify.Lane.Batch.ClaimSplit.rebuildL_enc
#print axioms FlashVerify.Lane.Batch.ClaimSplit.rebuildL_dec
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skelL_valsL_inj
#print axioms FlashVerify.Lane.Batch.ClaimSplit.canonVals_of_canonCl
#print axioms FlashVerify.Lane.Batch.ClaimSplit.claimValCodec
#print axioms FlashVerify.Lane.Batch.ClaimSplit.readCls_enc
#print axioms FlashVerify.Lane.Batch.ClaimSplit.readCls_dec
#print axioms FlashVerify.Lane.Batch.ClaimSplit.encVals_inj
#print axioms FlashVerify.Lane.Batch.ClaimSplit.encVals_length
#print axioms FlashVerify.Lane.Batch.ClaimSplit.encClaim_length
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valCut_size
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valCut_unique
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valRead
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valRead_eq
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valRead_hc
#print axioms FlashVerify.Lane.Batch.ClaimSplit.valLog_read
#print axioms FlashVerify.Lane.Batch.ClaimSplit.claimsInStep_ok
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skeleton_of_plan
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skeleton_of_plan_in
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skelLaw_of_strong
#print axioms FlashVerify.Lane.Batch.K10Seq.swCarried_maskFree
#print axioms FlashVerify.Lane.Batch.K10Seq.swOldSamples_maskFree
#print axioms FlashVerify.Lane.Batch.K10Seq.switchGenerators_maskFree
#print axioms FlashVerify.Lane.Batch.K10Seq.swRows_maskFree
#print axioms FlashVerify.Lane.Batch.K10Seq.reqGroups_rest_part
#print axioms FlashVerify.Lane.Batch.K10Seq.swRows_req_maskFree

/-! K10-C part 2: sparse maskSum table, closeBaseB restored (`FlashVerify.Lane.Batch.K10Step`). -/
#print axioms FlashVerify.Lane.Batch.K10Step.batch_of_sparse
#print axioms FlashVerify.Lane.Batch.K10Step.sparse_le_dense
#print axioms FlashVerify.Lane.Batch.K10Step.price_written
#print axioms FlashVerify.Lane.Batch.K10Step.closing_sets
#print axioms FlashVerify.Lane.Batch.K10Step.link_group_of_written
#print axioms FlashVerify.Lane.Batch.K10Step.closeBase_restored
#print axioms FlashVerify.Lane.Batch.K10Step.shapeFull_links
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.rowR_leaf
#print axioms FlashVerify.Lane.Batch.FormRecipeEq.keptR_leaf

/-! K10-C part 3: chunk D part sequence and StepOK (`FlashVerify.Lane.Batch.K10Chunk`). -/
#print axioms FlashVerify.Lane.Batch.K10Chunk.shapedView_shaped
#print axioms FlashVerify.Lane.Batch.K10Chunk.shaped_exists
#print axioms FlashVerify.Lane.Batch.K10Chunk.stepD_split
#print axioms FlashVerify.Lane.Batch.K10Chunk.segment_D
#print axioms FlashVerify.Lane.Batch.K10Chunk.segment_of_step
#print axioms FlashVerify.Lane.Batch.K10Chunk.bind_ok
#print axioms FlashVerify.Lane.Batch.K10Chunk.map_ok
#print axioms FlashVerify.Lane.Batch.K10Chunk.member_decide
#print axioms FlashVerify.Lane.Batch.K10Chunk.stepD_putRec
#print axioms FlashVerify.Lane.Batch.K10Chunk.stepOK_D
#print axioms FlashVerify.Lane.Batch.K10Chunk.shape_of_row
#print axioms FlashVerify.Lane.Batch.K10Chunk.group_of_row
#print axioms FlashVerify.Lane.Batch.K10Chunk.p3
#print axioms FlashVerify.Lane.Batch.K10Chunk.relD_size
#print axioms FlashVerify.Lane.Batch.K10Seq.guards_of_split
#print axioms FlashVerify.Lane.Batch.K10Seq.guarded_step_of_decide
#print axioms FlashVerify.Lane.Batch.K10Seq.guarded_step_split
#print axioms FlashVerify.Lane.Batch.K10Seq.begin_of_inB

/-! K10-C gadgets: chunk D's shape cells and `closeShapeB` on them (`K10Cells`, `K10Checks`). -/
#print axioms FlashVerify.Lane.Batch.K10Cells.shapeCells_size
#print axioms FlashVerify.Lane.Batch.K10Cells.tie_of_rel
#print axioms FlashVerify.Lane.Batch.K10Cells.mem_tie
#print axioms FlashVerify.Lane.Batch.K10Checks.memOk_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.begin_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.fold_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.mask_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.spend_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.closeShape_iff
#print axioms FlashVerify.Lane.Batch.K10Checks.closeShape_cells
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.le_length
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.mem_length
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.sel_length
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_length
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.le_soundness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.le_completeness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.mem_soundness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.mem_completeness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.memC_ll
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.selMain_length
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.sel_soundness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.sel_completeness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_soundness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_completeness
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shapeC
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_wf_of_rel
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_row_sound
#print axioms FlashVerify.Lane.Batch.K10ShapeRow.shape_row_complete
/-! K10-C: groupOkB and placeOk on chunk D's cells (`FlashVerify.Lane.Batch.K10RowIn`). -/
#print axioms FlashVerify.Lane.Batch.K10RowIn.begun_shape
#print axioms FlashVerify.Lane.Batch.K10RowIn.groupOk_of_view
#print axioms FlashVerify.Lane.Batch.K10RowIn.groupRowOk_of
#print axioms FlashVerify.Lane.Batch.K10RowIn.group_length
#print axioms FlashVerify.Lane.Batch.K10RowIn.group_soundness
#print axioms FlashVerify.Lane.Batch.K10RowIn.group_completeness
#print axioms FlashVerify.Lane.Batch.K10RowIn.group_row_sound
#print axioms FlashVerify.Lane.Batch.K10RowIn.group_row_complete
#print axioms FlashVerify.Lane.Batch.K10RowIn.placeOk_iff
#print axioms FlashVerify.Lane.Batch.K10RowIn.lt63_length
#print axioms FlashVerify.Lane.Batch.K10RowIn.one_hot
#print axioms FlashVerify.Lane.Batch.K10RowIn.place_length
#print axioms FlashVerify.Lane.Batch.K10RowIn.place_math
#print axioms FlashVerify.Lane.Batch.K10RowIn.place_cmath

/-! K9-C first piece (Codex, build server): K9Seq, K9Step, K9Chunk, K9ShutState, K9ShutStep. -/
#print axioms FlashVerify.Lane.Batch.K9Seq.door_step
#print axioms FlashVerify.Lane.Batch.K9Seq.door_step_of_oneOk
#print axioms FlashVerify.Lane.Batch.K9Seq.shut_blockStep
#print axioms FlashVerify.Lane.Batch.K9Seq.clear_blockStep
#print axioms FlashVerify.Lane.Batch.K9Seq.namesOk_nodup
#print axioms FlashVerify.Lane.Batch.K9Seq.orderOk_nodup
#print axioms FlashVerify.Lane.Batch.K9Step.shut_soundness
#print axioms FlashVerify.Lane.Batch.K9Step.shut_completeness
#print axioms FlashVerify.Lane.Batch.K9Step.shut_localLength
#print axioms FlashVerify.Lane.Batch.K9Step.shutPost_rel
#print axioms FlashVerify.Lane.Batch.K9Step.shut_step
#print axioms FlashVerify.Lane.Batch.K9Chunk.addList_splice_rows
#print axioms FlashVerify.Lane.Batch.K9Chunk.adds_decide_of_rows
#print axioms FlashVerify.Lane.Batch.K9Chunk.batch_blockStep_of_rows
#print axioms FlashVerify.Lane.Batch.K9ShutState.link_put
#print axioms FlashVerify.Lane.Batch.K9ShutState.put_put
#print axioms FlashVerify.Lane.Batch.K9ShutState.rebuild_get_rest
#print axioms FlashVerify.Lane.Batch.K9ShutState.rest_put
#print axioms FlashVerify.Lane.Batch.K9ShutState.closed_eq
#print axioms FlashVerify.Lane.Batch.K9ShutState.shut_rest
#print axioms FlashVerify.Lane.Batch.K9ShutState.shut_log_frame
#print axioms FlashVerify.Lane.Batch.K9ShutState.cells_size
#print axioms FlashVerify.Lane.Batch.K9ShutState.unique
#print axioms FlashVerify.Lane.Batch.K9ShutStep.soundness
#print axioms FlashVerify.Lane.Batch.K9ShutStep.completeness
#print axioms FlashVerify.Lane.Batch.K9ShutStep.localLength
#print axioms FlashVerify.Lane.Batch.K9ShutStep.link_present
#print axioms FlashVerify.Lane.Batch.K9ShutStep.rel_post
#print axioms FlashVerify.Lane.Batch.K9ShutStep.simulates
#print axioms FlashVerify.Lane.Batch.K9ShutStep.segment_of_spec

/-! OwnBatchFits (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.ceilLog2_eq
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.le_two_pow_ceilLog2
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.layout_eq
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.getD_map_range
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.sizesOf_some
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.sizesOf_of
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.find_some
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.find_of_mem
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.mem_of_find
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.main_block
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.main_block_of
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.mask_block
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.mask_block_of
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.main_apart
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.mask_apart
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.placeBits_main
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.placeBits_mask
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.layFacts
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.placeOk_iff
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.rowIn_fits
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.rowIn_maskFits
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.foldlM_total
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.addTermTo_total
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.addEntryTo_total
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.addFormTo_total
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.LayFacts.maskOk
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.LayFacts.mainOk
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.addToGroupRow_total
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.RunIn.addScaled
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.RunIn.scaled
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.mergeRun_in
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.foldl_mergeRun_in
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.rowIn_structured
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.AsideIn.addScaled
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.combine_returns
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.batch_returns
#print axioms FlashVerify.Lane.Batch.OwnBatchFits.fits_of_rowIn'
/-! K10Vals (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K10Vals.closeVals_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_empty
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_eq
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_le
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_ne
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_join
#print axioms FlashVerify.Lane.Batch.K10Vals.holds_collect
#print axioms FlashVerify.Lane.Batch.K10Vals.elemTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.distinctTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.markerTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.tensorTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.formTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.foldTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.EqRow
#print axioms FlashVerify.Lane.Batch.K10Vals.le_sound
#print axioms FlashVerify.Lane.Batch.K10Vals.le_complete
#print axioms FlashVerify.Lane.Batch.K10Vals.LeRow
#print axioms FlashVerify.Lane.Batch.K10Vals.NeRow
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_soundness
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_completeness
#print axioms FlashVerify.Lane.Batch.K10Vals.FoldRow
#print axioms FlashVerify.Lane.Batch.K10Vals.all_read
#print axioms FlashVerify.Lane.Batch.K10Vals.readTests_iff
#print axioms FlashVerify.Lane.Batch.K10Vals.foldRow_sound
#print axioms FlashVerify.Lane.Batch.K10Vals.foldRow_complete
#print axioms FlashVerify.Lane.Batch.K10Vals.vals_sound
#print axioms FlashVerify.Lane.Batch.K10Vals.vals_complete
#print axioms FlashVerify.Lane.Batch.K10Vals.vals_of_sparse
#print axioms FlashVerify.Lane.Batch.K10Vals.closing_of_vals
#print axioms FlashVerify.Lane.Batch.K10Vals.eq_length
#print axioms FlashVerify.Lane.Batch.K10Vals.le_length
#print axioms FlashVerify.Lane.Batch.K10Vals.ne_length
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_localLength
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_inputCells
#print axioms FlashVerify.Lane.Batch.K10Vals.counts_of_read
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_cells
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_cells_of_read
#print axioms FlashVerify.Lane.Batch.K10Vals.written_uniform
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_round_length
#print axioms FlashVerify.Lane.Batch.K10Vals.written_fold_arithmetic
#print axioms FlashVerify.Lane.Batch.K10Vals.eval_pair_at
#print axioms FlashVerify.Lane.Batch.K10Vals.fold_arithmetic_length
#print axioms FlashVerify.Lane.Batch.K10Vals.foldRowCircuit
#print axioms FlashVerify.Lane.Batch.K10Vals.written_bat_fold
/-! K13Recipes (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Recipes.weights
#print axioms FlashVerify.Lane.Batch.K13Recipes.masks
#print axioms FlashVerify.Lane.Batch.K13Recipes.scale_vars
#print axioms FlashVerify.Lane.Batch.K13Recipes.pileForm_of_shapes
#print axioms FlashVerify.Lane.Batch.K13Recipes.scaleForm_oracles
#print axioms FlashVerify.Lane.Batch.K13Recipes.claim_masks
#print axioms FlashVerify.Lane.Batch.K13Recipes.rowOnTable
#print axioms FlashVerify.Lane.Batch.K13Recipes.out_masks
#print axioms FlashVerify.Lane.Batch.K13Recipes.combined_onTable
#print axioms FlashVerify.Lane.Batch.K13Recipes.combined_weights
/-! K13Seq (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Seq.proofCut_unique
#print axioms FlashVerify.Lane.Batch.K13Seq.proof_set_frame
#print axioms FlashVerify.Lane.Batch.K13Seq.proof_enter_frame
#print axioms FlashVerify.Lane.Batch.K13Seq.keeps_andThen
#print axioms FlashVerify.Lane.Batch.K13Seq.front_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.quiet_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.rows_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.batt_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.atM3_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.atM4_keeps
#print axioms FlashVerify.Lane.Batch.K13Seq.proofSteps_frame
#print axioms FlashVerify.Lane.Batch.K13Seq.proofSeq_len
#print axioms FlashVerify.Lane.Batch.K13Seq.proofSeq_front
#print axioms FlashVerify.Lane.Batch.K13Seq.proofSeq_rows
#print axioms FlashVerify.Lane.Batch.K13Seq.proofSeq_chain
#print axioms FlashVerify.Lane.Batch.K13Seq.keySeq_len
#print axioms FlashVerify.Lane.Batch.K13Seq.keyCut_unique
#print axioms FlashVerify.Lane.Batch.K13Seq.keySeq_batch
#print axioms FlashVerify.Lane.Batch.K13Seq.keySeq_send
#print axioms FlashVerify.Lane.Batch.K13Seq.keySeq_chain
/-! K13Step (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Step.shape_soundness
#print axioms FlashVerify.Lane.Batch.K13Step.shape_size
#print axioms FlashVerify.Lane.Batch.K13Step.shape_completeness
#print axioms FlashVerify.Lane.Batch.K13Step.shape_onTable
#print axioms FlashVerify.Lane.Batch.K13Step.shapeCells_spec
#print axioms FlashVerify.Lane.Batch.K13Step.logged_onTable

/-! K10-C delta blob Δ_i, contract 17 (`FlashVerify.Lane.Batch.K10Delta`). -/
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_split_val
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_plus_val
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_scale_val
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_addForm_val
#print axioms FlashVerify.Lane.Batch.K10Delta.fixLow_uncut
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_ofTensor
#print axioms FlashVerify.Lane.Batch.K10Delta.ok_ofTensor
#print axioms FlashVerify.Lane.Batch.K10Delta.sliceOf_fixLow_uncut
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_ofForm
#print axioms FlashVerify.Lane.Batch.K10Delta.fixOk_ofForm
#print axioms FlashVerify.Lane.Batch.K10Delta.DeltaI.blob
#print axioms FlashVerify.Lane.Batch.K10Delta.delta_read
#print axioms FlashVerify.Lane.Batch.K10Delta.blob_cells
#print axioms FlashVerify.Lane.Batch.K10Delta.blob_bytes
#print axioms FlashVerify.Lane.Batch.K10Delta.ofTensor_cells
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaSpec_ofFold
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaSpec_unique
#print axioms FlashVerify.Lane.Batch.K10Delta.delta_of_closing
#print axioms FlashVerify.Lane.Batch.K10Delta.delta_of_closing_read
#print axioms FlashVerify.Lane.Batch.K10Delta.keptC_length
#print axioms FlashVerify.Lane.Batch.K10Delta.holds_scale
#print axioms FlashVerify.Lane.Batch.K10Delta.holds_fixLow
#print axioms FlashVerify.Lane.Batch.K10Delta.placed_fold
#print axioms FlashVerify.Lane.Batch.K10Delta.placed_scale
#print axioms FlashVerify.Lane.Batch.K10Delta.placedL_length
#print axioms FlashVerify.Lane.Batch.K10Delta.fits_pad
#print axioms FlashVerify.Lane.Batch.K10Delta.padEntries_length
#print axioms FlashVerify.Lane.Batch.K10Delta.cells_of_fits
#print axioms FlashVerify.Lane.Batch.K10Delta.blob_cells_plan
#print axioms FlashVerify.Lane.Batch.K10Delta.canon_zero
#print axioms FlashVerify.Lane.Batch.K10Delta.canon_pad
#print axioms FlashVerify.Lane.Batch.K10Delta.inOrder_zero
#print axioms FlashVerify.Lane.Batch.K10Delta.fixOk_pad
#print axioms FlashVerify.Lane.Batch.K10Delta.filterMap_mapOpt
#print axioms FlashVerify.Lane.Batch.K10Delta.form_scaleSec
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_zero_val
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_pad_val
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_foldSec_val
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_mainRaw_val
#print axioms FlashVerify.Lane.Batch.K10Delta.entry_keptRaw_val
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaSpec_val
#print axioms FlashVerify.Lane.Batch.K10Delta.canon_keptNil
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaSpec_ofPad
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaKeptSpec_ofPad
#print axioms FlashVerify.Lane.Batch.K10Delta.fits_ofPad
#print axioms FlashVerify.Lane.Batch.K10Delta.forall₂_get?_right
#print axioms FlashVerify.Lane.Batch.K10Delta.delta_of_closing_kept
#print axioms FlashVerify.Lane.Batch.K10Delta.deltaTCells_split
#print axioms FlashVerify.Lane.Batch.K10Delta.fits_plan_data
#print axioms FlashVerify.Lane.Batch.K10Delta.dense_pairs_one
#print axioms FlashVerify.Lane.Batch.K10Delta.slotCells_split

/-! K10-C: rowInB / closeOrdB per run row (`FlashVerify.Lane.Batch.K10RowCheck`). -/
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeT_some
#print axioms FlashVerify.Lane.Batch.K10RowCheck.get_view
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeOk_some
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeT_none_some
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeOk_tb
#print axioms FlashVerify.Lane.Batch.K10RowCheck.distinct_iff
#print axioms FlashVerify.Lane.Batch.K10RowCheck.ok_iff
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeOk_vars
#print axioms FlashVerify.Lane.Batch.K10RowCheck.placeOk_index
#print axioms FlashVerify.Lane.Batch.K10RowCheck.form_bool
#print axioms FlashVerify.Lane.Batch.K10RowCheck.row_iff
#print axioms FlashVerify.Lane.Batch.K10RowCheck.rows_sound
#print axioms FlashVerify.Lane.Batch.K10RowCheck.rows_complete

/-! K10-C: the run-row item circuits (`FlashVerify.Lane.Batch.K10RowItems`). -/
#print axioms FlashVerify.Lane.Batch.K10RowItems.sel_map
#print axioms FlashVerify.Lane.Batch.K10RowItems.place_soundness
#print axioms FlashVerify.Lane.Batch.K10RowItems.place_completeness
#print axioms FlashVerify.Lane.Batch.K10RowItems.place0_length
#print axioms FlashVerify.Lane.Batch.K10RowItems.place0_soundness
#print axioms FlashVerify.Lane.Batch.K10RowItems.place0_completeness
#print axioms FlashVerify.Lane.Batch.K10RowItems.place0_of
#print axioms FlashVerify.Lane.Batch.K10RowItems.at0_of
#print axioms FlashVerify.Lane.Batch.K10RowItems.ten0_length
#print axioms FlashVerify.Lane.Batch.K10RowItems.ten0_soundness
#print axioms FlashVerify.Lane.Batch.K10RowItems.ten0_completeness
#print axioms FlashVerify.Lane.Batch.K10RowItems.tenD_length
#print axioms FlashVerify.Lane.Batch.K10RowItems.add_pow_val
#print axioms FlashVerify.Lane.Batch.K10RowItems.tenD_soundness
#print axioms FlashVerify.Lane.Batch.K10RowItems.tenD_completeness
#print axioms FlashVerify.Lane.Batch.K10RowItems.run_length
#print axioms FlashVerify.Lane.Batch.K10RowItems.run_soundness
#print axioms FlashVerify.Lane.Batch.K10RowItems.run_completeness
#print axioms FlashVerify.Lane.Batch.K10RowItems.run_val
#print axioms FlashVerify.Lane.Batch.K10RowCheck.tab_tie
#print axioms FlashVerify.Lane.Batch.K10RowCheck.place_item
#print axioms FlashVerify.Lane.Batch.K10RowCheck.tabs_pos
#print axioms FlashVerify.Lane.Batch.K10RowCheck.place0_item
#print axioms FlashVerify.Lane.Batch.K10RowCheck.ten0_item
#print axioms FlashVerify.Lane.Batch.K10RowCheck.tenD_item
#print axioms FlashVerify.Lane.Batch.K10RowCheck.run_item

/-! K10CoreView (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K10CoreView.base_iff
#print axioms FlashVerify.Lane.Batch.K10CoreView.view_length
#print axioms FlashVerify.Lane.Batch.K10CoreView.blockRel_iff
#print axioms FlashVerify.Lane.Batch.K10CoreView.relD_iff
#print axioms FlashVerify.Lane.Batch.K10CoreView.forget
#print axioms FlashVerify.Lane.Batch.K10CoreView.shape_tie
#print axioms FlashVerify.Lane.Batch.K10CoreView.core_tie
#print axioms FlashVerify.Lane.Batch.K10CoreView.entry_of_view
#print axioms FlashVerify.Lane.Batch.K10CoreView.exit_of_old
#print axioms FlashVerify.Lane.Batch.K10CoreView.stateBytes_canon
#print axioms FlashVerify.Lane.Batch.K10CoreView.stepS_D
#print axioms FlashVerify.Lane.Batch.K10CoreView.coreCells_size
#print axioms FlashVerify.Lane.Batch.K10CoreView.relD_size
#print axioms FlashVerify.Lane.Batch.K10CoreView.cut_overhead
/-! K13Seq (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Seq.proofCore_transport
#print axioms FlashVerify.Lane.Batch.K13Seq.proofArmCut_unique
/-! K13Chunk (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Chunk.pair_segment
#print axioms FlashVerify.Lane.Batch.K13Chunk.stepOK
#print axioms FlashVerify.Lane.Batch.K13Chunk.proof_stepOK
#print axioms FlashVerify.Lane.Batch.K13Chunk.key_stepOK
#print axioms FlashVerify.Lane.Batch.K13Chunk.chunkSoundR
/-! K13Effects (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Effects.tests_soundness
#print axioms FlashVerify.Lane.Batch.K13Effects.tests_size
#print axioms FlashVerify.Lane.Batch.K13Effects.tests_completeness
#print axioms FlashVerify.Lane.Batch.K13Effects.testsCells_rep
#print axioms FlashVerify.Lane.Batch.K13Effects.tests_ok
#print axioms FlashVerify.Lane.Batch.K13Effects.testsCells_spec
#print axioms FlashVerify.Lane.Batch.K13Effects.newGroup_of_tests
#print axioms FlashVerify.Lane.Batch.K13Effects.join_of_tests
#print axioms FlashVerify.Lane.Batch.K13Effects.addRow_of_tests
#print axioms FlashVerify.Lane.Batch.K13Effects.addRows_one_of_tests
#print axioms FlashVerify.Lane.Batch.K13Effects.takeMask_of_tests
#print axioms FlashVerify.Lane.Batch.K13Effects.MaskCheck.step
#print axioms FlashVerify.Lane.Batch.K13Effects.maskCheck_of_step
#print axioms FlashVerify.Lane.Batch.K13Effects.MaskRun.into
#print axioms FlashVerify.Lane.Batch.K13Effects.takeMasks_of_trace
#print axioms FlashVerify.Lane.Batch.K13Effects.MaskRun.length
#print axioms FlashVerify.Lane.Batch.K13Effects.maskRun_of_into
#print axioms FlashVerify.Lane.Batch.K13Effects.takeMasks_iff_trace
/-! K13Export (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13Export.exported_soundness
/-! K13RecipeShape (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.blockBits_le
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.block_vars
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.stretch_vars
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.weights_vars
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.recipe_parts
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.recipe_onTable
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.recipeShape_size
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.recipe_onTable_of_shape
#print axioms FlashVerify.Lane.Batch.K13RecipeShape.logged_onTable
/-! K13RowsEffects (Codex, build server). -/
#print axioms FlashVerify.Lane.Batch.K13RowsEffects.JoinCheck.step
#print axioms FlashVerify.Lane.Batch.K13RowsEffects.JoinRun.step
#print axioms FlashVerify.Lane.Batch.K13RowsEffects.rows_of_checks
#print axioms FlashVerify.Lane.Batch.K13RowsEffects.batt_of_checks
/-! K10-C wiring: run-row items and fold-row check to closeOrdB/rowInB/closeValsB (`FlashVerify.Lane.Batch.K10Wire`). -/
#print axioms FlashVerify.Lane.Batch.K10Wire.item_ok
#print axioms FlashVerify.Lane.Batch.K10Wire.inB_of_items
#print axioms FlashVerify.Lane.Batch.K10Wire.ord_of_items
#print axioms FlashVerify.Lane.Batch.K10Wire.batDraw_of_shaped
#print axioms FlashVerify.Lane.Batch.K10Wire.batch_some
#print axioms FlashVerify.Lane.Batch.K10Wire.vals_of_checks
/-! K10-C chunk D kind and ensemble soundness on the enlarged cut (`FlashVerify.Lane.Batch.K10ChunkSound`). -/
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.stepS
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.kindD
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.soundnessD
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.runRowsRead
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.foldReadAt
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.outTransport
/-! K10-C chunk D's exit cut, the closing's delta (`FlashVerify.Lane.Batch.K10OutCut`). -/
#print axioms FlashVerify.Lane.Batch.K10OutCut.exit_unique
#print axioms FlashVerify.Lane.Batch.K10OutCut.relO
#print axioms FlashVerify.Lane.Batch.K10OutCut.toIn
#print axioms FlashVerify.Lane.Batch.K10OutCut.entry_of_in
#print axioms FlashVerify.Lane.Batch.K10OutCut.base_of_in
#print axioms FlashVerify.Lane.Batch.K10OutCut.exit_of_step
#print axioms FlashVerify.Lane.Batch.K10OutCut.exit_close
#print axioms FlashVerify.Lane.Batch.K10OutCut.relO_size
/-! K10-C run-row blob read (`FlashVerify.Lane.Batch.K10RowRead`, `K10RowCut`). -/
#print axioms FlashVerify.Lane.Batch.K10RowRead.natsV_ne
#print axioms FlashVerify.Lane.Batch.K10RowRead.pair_bits
#print axioms FlashVerify.Lane.Batch.K10RowRead.item_prefix
#print axioms FlashVerify.Lane.Batch.K10RowRead.items_parse
#print axioms FlashVerify.Lane.Batch.K10RowRead.flatN_append_inj
#print axioms FlashVerify.Lane.Batch.K10RowRead.fold_prefix
#print axioms FlashVerify.Lane.Batch.K10RowRead.cast_list_inj
#print axioms FlashVerify.Lane.Batch.K10RowRead.read_of_hash
#print axioms FlashVerify.Lane.Batch.K10RowRead.natsC_length_tenD
#print axioms FlashVerify.Lane.Batch.K10RowRead.foldNatsC_length
#print axioms FlashVerify.Lane.Batch.K10RowCut.rowHandle_size
#print axioms FlashVerify.Lane.Batch.K10RowCut.toView
#print axioms FlashVerify.Lane.Batch.K10RowCut.handle_tie
#print axioms FlashVerify.Lane.Batch.K10RowCut.entry_of_rows
#print axioms FlashVerify.Lane.Batch.K10RowCut.exit_of_view
#print axioms FlashVerify.Lane.Batch.K10RowCut.relR_size

/-! K10-C run-row read, skeleton plus values (`FlashVerify.Lane.Batch.K10RowVals`). -/
#print axioms FlashVerify.Lane.Batch.K10RowVals.nBits_skel
#print axioms FlashVerify.Lane.Batch.K10RowVals.fill_skelI
#print axioms FlashVerify.Lane.Batch.K10RowVals.fill_skel
#print axioms FlashVerify.Lane.Batch.K10RowVals.fill_skel'
#print axioms FlashVerify.Lane.Batch.K10RowVals.items_erase
#print axioms FlashVerify.Lane.Batch.K10RowVals.erase_rowV
#print axioms FlashVerify.Lane.Batch.K10RowVals.skel_of_forms
#print axioms FlashVerify.Lane.Batch.K10RowVals.collect_congr
#print axioms FlashVerify.Lane.Batch.K10RowVals.collect_map
#print axioms FlashVerify.Lane.Batch.K10RowVals.tensorTests_order
#print axioms FlashVerify.Lane.Batch.K10RowVals.formTests_order
#print axioms FlashVerify.Lane.Batch.K10RowVals.foldTests_order
#print axioms FlashVerify.Lane.Batch.K10RowVals.group_of_base
#print axioms FlashVerify.Lane.Batch.K10RowVals.bits_true
#print axioms FlashVerify.Lane.Batch.K10RowVals.gate_of_const
#print axioms FlashVerify.Lane.Batch.K10RowVals.items_eq
#print axioms FlashVerify.Lane.Batch.K10RowVals.mem_itemsS
#print axioms FlashVerify.Lane.Batch.K10RowVals.ten_mem
#print axioms FlashVerify.Lane.Batch.K10RowVals.inOrder_of
#print axioms FlashVerify.Lane.Batch.K10RowVals.order_rows
#print axioms FlashVerify.Lane.Batch.K10RowVals.read_of_const
#print axioms FlashVerify.Lane.Batch.K10RowVals.toViewV
#print axioms FlashVerify.Lane.Batch.K10RowVals.handle_tieV
#print axioms FlashVerify.Lane.Batch.K10RowVals.entry_of_rowsV
#print axioms FlashVerify.Lane.Batch.K10RowVals.exit_of_viewV
#print axioms FlashVerify.Lane.Batch.K10RowVals.relRV_size
#print axioms FlashVerify.Lane.Batch.K10RowVals.read_at_cut
#print axioms FlashVerify.Lane.Batch.K10RowVals.nb_eq
#print axioms FlashVerify.Lane.Batch.K10RowVals.rowBytesV_size
#print axioms FlashVerify.Lane.Batch.K9Bounds.math
#print axioms FlashVerify.Lane.Batch.K9Bounds.difference_small
#print axioms FlashVerify.Lane.Batch.K9Bounds.soundness
#print axioms FlashVerify.Lane.Batch.K9Bounds.completeness
#print axioms FlashVerify.Lane.Batch.K9Bounds.localLength
#print axioms FlashVerify.Lane.Batch.K9Bounds.sub_val
#print axioms FlashVerify.Lane.Batch.K9Carry.cells_size
#print axioms FlashVerify.Lane.Batch.K9Carry.core
#print axioms FlashVerify.Lane.Batch.K9Carry.part
#print axioms FlashVerify.Lane.Batch.K9Carry.flags
#print axioms FlashVerify.Lane.Batch.K9Carry.putLink_rest
#print axioms FlashVerify.Lane.Batch.K9Carry.putFork_rest
#print axioms FlashVerify.Lane.Batch.K9Carry.set_rest
#print axioms FlashVerify.Lane.Batch.K9Carry.transport
#print axioms FlashVerify.Lane.Batch.K9Carry.draw_step
#print axioms FlashVerify.Lane.Batch.K9CarrySteps.read_set
#print axioms FlashVerify.Lane.Batch.K9CarrySteps.adds_decide
#print axioms FlashVerify.Lane.Batch.K9CarrySteps.batch_step
#print axioms FlashVerify.Lane.Batch.K9CarrySteps.door_step
#print axioms FlashVerify.Lane.Batch.K9CarrySteps.base_transport
#print axioms FlashVerify.Lane.Batch.K9CheckedDraw.soundness
#print axioms FlashVerify.Lane.Batch.K9CheckedDraw.completeness
#print axioms FlashVerify.Lane.Batch.K9CheckedDraw.rel_checked
#print axioms FlashVerify.Lane.Batch.K9CheckedDraw.draw_sound
#print axioms FlashVerify.Lane.Batch.K9CheckedDraw.localLength
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.moment_soundness
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.moment_completeness
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.moment_flag
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.ledgerWords_empty_iff
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.ledger_soundness
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.ledger_completeness
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.zero_word
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.ledger_flag
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.moment_length
#print axioms FlashVerify.Lane.Batch.K9DrawChecks.ledger_length
#print axioms FlashVerify.Lane.Batch.K9GuardAdds.claimFits
#print axioms FlashVerify.Lane.Batch.K9GuardAdds.addOne
#print axioms FlashVerify.Lane.Batch.K9GuardAdds.addList
#print axioms FlashVerify.Lane.Batch.K9GuardAdds.adds
#print axioms FlashVerify.Lane.Batch.K9GuardRows.next_soundness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.next_completeness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.next_of_spec
#print axioms FlashVerify.Lane.Batch.K9GuardRows.next_iff
#print axioms FlashVerify.Lane.Batch.K9GuardRows.entry_soundness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.entry_completeness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.entry_of_spec
#print axioms FlashVerify.Lane.Batch.K9GuardRows.entry_iff
#print axioms FlashVerify.Lane.Batch.K9GuardRows.run_soundness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.run_completeness
#print axioms FlashVerify.Lane.Batch.K9GuardRows.run_of_spec
#print axioms FlashVerify.Lane.Batch.K9GuardRows.run_iff
#print axioms FlashVerify.Lane.Batch.K9GuardRows.slot_of_spec
#print axioms FlashVerify.Lane.Batch.K9GuardRows.claimFits_of_rows
#print axioms FlashVerify.Lane.Batch.K9GuardRows.next_length
#print axioms FlashVerify.Lane.Batch.K9GuardRows.entry_length
#print axioms FlashVerify.Lane.Batch.K9GuardRows.run_length
#print axioms FlashVerify.Lane.Batch.K13Alloc.hit_soundness
#print axioms FlashVerify.Lane.Batch.K13Alloc.skip_soundness
#print axioms FlashVerify.Lane.Batch.K13Alloc.hit_completeness
#print axioms FlashVerify.Lane.Batch.K13Alloc.skip_completeness
#print axioms FlashVerify.Lane.Batch.K13Alloc.Search.exec
#print axioms FlashVerify.Lane.Batch.K13Alloc.search_of_exec
#print axioms FlashVerify.Lane.Batch.K13Alloc.search_iff
#print axioms FlashVerify.Lane.Batch.K13Alloc.maskIndex_of_search
#print axioms FlashVerify.Lane.Batch.K13Alloc.hit_of_spec
#print axioms FlashVerify.Lane.Batch.K13Alloc.skip_of_spec
#print axioms FlashVerify.Lane.Batch.K13Alloc.takeMask_numerical
#print axioms FlashVerify.Lane.Batch.K13Alloc.AllocRun.into
#print axioms FlashVerify.Lane.Batch.K13Alloc.takeMasks_read
#print axioms FlashVerify.Lane.Batch.K13Statement.reader_binding
#print axioms FlashVerify.Lane.Batch.K13Statement.code_soundness
#print axioms FlashVerify.Lane.Batch.K13Statement.code_completeness
#print axioms FlashVerify.Lane.Batch.K13Statement.core_size
#print axioms FlashVerify.Lane.Batch.K13Statement.code_length
#print axioms FlashVerify.Lane.Batch.K13Statement.code_tests
#print axioms FlashVerify.Lane.Batch.K13Statement.newGroup_read
#print axioms FlashVerify.Lane.Batch.K13Statement.newGroup_step
#print axioms FlashVerify.Lane.Batch.K13Statement.mask_soundness
#print axioms FlashVerify.Lane.Batch.K13Statement.mask_completeness
#print axioms FlashVerify.Lane.Batch.K13Statement.maskCore_size
#print axioms FlashVerify.Lane.Batch.K13Statement.mask_tests
#print axioms FlashVerify.Lane.Batch.K13Statement.takeMask_read
#print axioms FlashVerify.Lane.Batch.K13Statement.mask_ledger
#print axioms FlashVerify.Lane.Batch.K13Statement.takeMask_step
#print axioms FlashVerify.Lane.Batch.K13Statement.rows_soundness
#print axioms FlashVerify.Lane.Batch.K13Statement.rows_completeness
#print axioms FlashVerify.Lane.Batch.K13Statement.rowsCore_size
#print axioms FlashVerify.Lane.Batch.K13Statement.rows_length
#print axioms FlashVerify.Lane.Batch.K13Statement.rows_tests
#print axioms FlashVerify.Lane.Batch.K13Statement.rows_read
#print axioms FlashVerify.Lane.Batch.K13Statement.avoid_ne
#print axioms FlashVerify.Lane.Batch.K13Statement.join_soundness
#print axioms FlashVerify.Lane.Batch.K13Statement.join_completeness
#print axioms FlashVerify.Lane.Batch.K13Statement.joinCore_size
#print axioms FlashVerify.Lane.Batch.K13Statement.join_length
#print axioms FlashVerify.Lane.Batch.K13Statement.join_tests
#print axioms FlashVerify.Lane.Batch.K13Statement.join_read
#print axioms FlashVerify.Lane.Batch.K13Statement.join_step
#print axioms FlashVerify.Lane.Batch.K13Tables.hide_soundness
#print axioms FlashVerify.Lane.Batch.K13Tables.hide_completeness
#print axioms FlashVerify.Lane.Batch.K13Tables.hide_length
#print axioms FlashVerify.Lane.Batch.K13Tables.hide_interior
#print axioms FlashVerify.Lane.Batch.K13Tables.hide_terminal
#print axioms FlashVerify.Lane.Batch.K13Tables.psc_soundness
#print axioms FlashVerify.Lane.Batch.K13Tables.psc_completeness
#print axioms FlashVerify.Lane.Batch.K13Tables.psc_length
#print axioms FlashVerify.Lane.Batch.K9SourceViews.read_soundness
#print axioms FlashVerify.Lane.Batch.K9SourceViews.read_completeness
#print axioms FlashVerify.Lane.Batch.K9SourceViews.read_length
#print axioms FlashVerify.Lane.Batch.K9SourceViews.source_size
#print axioms FlashVerify.Lane.Batch.K9SourceViews.binding
#print axioms FlashVerify.Lane.Batch.K9SourceViews.moment_read
#print axioms FlashVerify.Lane.Batch.K9SourceViews.ledger_read
#print axioms FlashVerify.Lane.Batch.K9SourceViews.next_read
#print axioms FlashVerify.Lane.Batch.K9SourceViews.entry_read
#print axioms FlashVerify.Lane.Batch.K9SourceViews.run_read
#print axioms FlashVerify.Lane.Batch.K9WordRows.select_soundness
#print axioms FlashVerify.Lane.Batch.K9WordRows.select_completeness
#print axioms FlashVerify.Lane.Batch.K9WordRows.cell_soundness
#print axioms FlashVerify.Lane.Batch.K9WordRows.cell_completeness
#print axioms FlashVerify.Lane.Batch.K9WordRows.read_eOf
#print axioms FlashVerify.Lane.Batch.K9WordRows.canon_eOf
#print axioms FlashVerify.Lane.Batch.K9WordRows.cell_words
#print axioms FlashVerify.Lane.Batch.K9WordRows.cellAt_eval
#print axioms FlashVerify.Lane.Batch.K9WordRows.update_soundness
#print axioms FlashVerify.Lane.Batch.K9WordRows.update_completeness
#print axioms FlashVerify.Lane.Batch.K9WordRows.address_iff
#print axioms FlashVerify.Lane.Batch.K9WordRows.update_words
#print axioms FlashVerify.Lane.Batch.K9WordRows.cell_length
#print axioms FlashVerify.Lane.Batch.K9WordRows.update_length
#print axioms FlashVerify.Lane.Batch.K9WordEffects.exact_of_read
#print axioms FlashVerify.Lane.Batch.K9WordEffects.weight_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.run_factor_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.slot_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.column_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.constant_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.marks_modify
#print axioms FlashVerify.Lane.Batch.K9WordEffects.mark_words
#print axioms FlashVerify.Lane.Batch.K9WordEffects.counter_next
#print axioms FlashVerify.Lane.Batch.K9WordEffects.sequence_words
#print axioms FlashVerify.Lane.Batch.K13Core.decode_enc
#print axioms FlashVerify.Lane.Batch.K13Core.decode_canonical
#print axioms FlashVerify.Lane.Batch.K13Core.base
#print axioms FlashVerify.Lane.Batch.K13Core.read
#print axioms FlashVerify.Lane.Batch.K13Core.decode_read
#print axioms FlashVerify.Lane.Batch.K13Core.transport
#print axioms FlashVerify.Lane.Batch.K13Core.recipes
#print axioms FlashVerify.Lane.Batch.K13Core.recipes_read
#print axioms FlashVerify.Lane.Batch.K13Core.proof_part
#print axioms FlashVerify.Lane.Batch.K13Core.proof_decode
#print axioms FlashVerify.Lane.Batch.K13Core.proof_transport
#print axioms FlashVerify.Lane.Batch.K13Core.proof_code_tests
#print axioms FlashVerify.Lane.Batch.K13Core.key_part
#print axioms FlashVerify.Lane.Batch.K13Core.proof_view
#print axioms FlashVerify.Lane.Batch.K13Core.key_transport
#print axioms FlashVerify.Lane.Batch.K13Core.core_size
#print axioms FlashVerify.Lane.Batch.K13Core.proof_size
#print axioms FlashVerify.Lane.Batch.K13Core.key_size
#print axioms FlashVerify.Lane.Batch.K13ArmRead.rel
#print axioms FlashVerify.Lane.Batch.K13ArmRead.carrySer
#print axioms FlashVerify.Lane.Batch.K13ArmRead.cells_size
#print axioms FlashVerify.Lane.Batch.K13ArmRead.part
#print axioms FlashVerify.Lane.Batch.K13ArmRead.transport
#print axioms FlashVerify.Lane.Batch.K13ArmRead.counted
#print axioms FlashVerify.Lane.Batch.K13ArmRead.no_reads
#print axioms FlashVerify.Lane.Batch.K13ArmRead.groups_empty
#print axioms FlashVerify.Lane.Batch.K13ArmRead.ready
#print axioms FlashVerify.Lane.Batch.K13ArmRead.rounds
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pads_soundness
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pads_completeness
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pads_zero
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pads_size
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pads_length
#print axioms FlashVerify.Lane.Batch.K13RowClauses.pad_checked
#print axioms FlashVerify.Lane.Batch.K13RowClauses.rowL_of_seven_pad
#print axioms FlashVerify.Lane.Batch.K13RowClauses.rowL_checked
#print axioms FlashVerify.Lane.Batch.K13RowClauses.rowL_carried
#print axioms FlashVerify.Lane.Batch.K13RowClauses.proof_read
#print axioms FlashVerify.Lane.Batch.K13TableRead.pull
#print axioms FlashVerify.Lane.Batch.K13TableRead.pull_length
#print axioms FlashVerify.Lane.Batch.K13TableRead.pile_read
#print axioms FlashVerify.Lane.Batch.K13TableRead.pile_chain
#print axioms FlashVerify.Lane.Batch.K13TableRead.pile_maps
#print axioms FlashVerify.Lane.Batch.K13TableRead.authenticated_target
#print axioms FlashVerify.Lane.Batch.K13TableRead.psc_chain
#print axioms FlashVerify.Lane.Batch.K13TableRead.HideRun.exact
#print axioms FlashVerify.Lane.Batch.K13TableRead.searchTable
#print axioms FlashVerify.Lane.Batch.K13TableRead.hitTable
#print axioms FlashVerify.Lane.Batch.K13TableRead.skipTable
#print axioms FlashVerify.Lane.Batch.K13TableRead.searchComponent
#print axioms FlashVerify.Lane.Batch.K13TableRead.searchPull
#print axioms FlashVerify.Lane.Batch.K13TableRead.SearchRead.search
#print axioms FlashVerify.Lane.Batch.K13TableRead.AllocRead.run
#print axioms FlashVerify.Lane.Batch.K13TableRead.AllocRead.exec
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Update.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.modify_at
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Entry.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Entries.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.RunLoop.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Run.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Runs.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Slots.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.decode_markWord
#print axioms FlashVerify.Lane.Batch.K9NestedWords.One.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.One.frame
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Program.exact
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Program.sound
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Program.sound_words
#print axioms FlashVerify.Lane.Batch.K9NestedWords.Program.frame
#print axioms FlashVerify.Lane.Batch.K9PhysicalAdds.addList
#print axioms FlashVerify.Lane.Batch.K9PhysicalAdds.batch_step
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.binding
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.constant_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.theta_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.slot_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.entry_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.run_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.marks_source
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.update_of_read
#print axioms FlashVerify.Lane.Batch.K9PhysicalSources.source_size
#print axioms FlashVerify.Lane.Batch.K9RunZero.soundness
#print axioms FlashVerify.Lane.Batch.K9RunZero.completeness
#print axioms FlashVerify.Lane.Batch.K9RunZero.word_zero_iff
#print axioms FlashVerify.Lane.Batch.K9RunZero.flag
#print axioms FlashVerify.Lane.Batch.K9RunZero.localLength
#print axioms FlashVerify.Lane.Batch.K9RunZero.branch_soundness
#print axioms FlashVerify.Lane.Batch.K9RunZero.branch_completeness
#print axioms FlashVerify.Lane.Batch.K9RunZero.branch_word
#print axioms FlashVerify.Lane.Batch.K9RunZero.Checked.exact
#print axioms FlashVerify.Lane.Batch.K9RunZero.branch_length
#print axioms FlashVerify.Lane.Batch.K9SourceUpdate.soundness
#print axioms FlashVerify.Lane.Batch.K9SourceUpdate.completeness
#print axioms FlashVerify.Lane.Batch.K9SourceUpdate.exact
#print axioms FlashVerify.Lane.Batch.K9SourceUpdate.localLength
#print axioms FlashVerify.Lane.Batch.K9UpdateFold.soundness
#print axioms FlashVerify.Lane.Batch.K9UpdateFold.completeness
#print axioms FlashVerify.Lane.Batch.K9UpdateFold.localLength
#print axioms FlashVerify.Lane.Batch.K13Cost.bytes
#print axioms FlashVerify.Lane.Batch.K13Cost.natCells_nonempty
#print axioms FlashVerify.Lane.Batch.K13Cost.numbers_le_flatCells
#print axioms FlashVerify.Lane.Batch.K13Cost.numbers_le_cells
#print axioms FlashVerify.Lane.Batch.K13Cost.cells_prod
#print axioms FlashVerify.Lane.Batch.K13Cost.cells_list
#print axioms FlashVerify.Lane.Batch.K13Cost.cells_array
#print axioms FlashVerify.Lane.Batch.K13Cost.row_numbers
#print axioms FlashVerify.Lane.Batch.K13Cost.row_cells
#print axioms FlashVerify.Lane.Batch.K13Cost.group_rows
#print axioms FlashVerify.Lane.Batch.K13Cost.statement_rows
#print axioms FlashVerify.Lane.Batch.K13Cost.proof_rows
#print axioms FlashVerify.Lane.Batch.K13Cost.old_over_budget
#print axioms FlashVerify.Lane.Batch.K13Cost.budget_iff
#print axioms FlashVerify.Lane.Batch.K13Cost.two_sides
#print axioms FlashVerify.Lane.Batch.K13EvalShape.word_read
#print axioms FlashVerify.Lane.Batch.K13EvalShape.row_is_eval
#print axioms FlashVerify.Lane.Batch.K13EvalShape.seven_length
#print axioms FlashVerify.Lane.Batch.K13EvalShape.row_seven
#print axioms FlashVerify.Lane.Batch.K13EvalShape.seven_bind
#print axioms FlashVerify.Lane.Batch.K13EvalShape.fieldExt_read
#print axioms FlashVerify.Lane.Batch.K13EvalShape.pad_bind
#print axioms FlashVerify.Lane.Batch.K13EvalShape.checked
#print axioms FlashVerify.Lane.Batch.K13EvalShape.input_size
#print axioms FlashVerify.Lane.Batch.K13EvalShape.parse_serialize
#print axioms FlashVerify.Lane.Batch.K13ValueCore.payload_cells
#print axioms FlashVerify.Lane.Batch.K13ValueCore.payload_bytes
#print axioms FlashVerify.Lane.Batch.K13ValueCore.base
#print axioms FlashVerify.Lane.Batch.K13ValueCore.read
#print axioms FlashVerify.Lane.Batch.K13ValueCore.checked_read
#print axioms FlashVerify.Lane.Batch.K13ValueCore.transport
#print axioms FlashVerify.Lane.Batch.K13ValueCore.checked_transport
#print axioms FlashVerify.Lane.Batch.K13ValueCore.base_size
#print axioms FlashVerify.Lane.Batch.K13ValueCore.proof_size
#print axioms FlashVerify.Lane.Batch.K13ValueCore.key_size
#print axioms FlashVerify.Lane.Batch.K13ValueCore.hash
#print axioms FlashVerify.Lane.Batch.K13ValueCore.hash_calls
#print axioms FlashVerify.Lane.Batch.K13ValueCore.within_budget
/-! K10-C chunk D's concrete step row (`FlashVerify.Lane.Batch.K10StepRow`). -/
#print axioms FlashVerify.Lane.Batch.K10StepRow.step_soundness
#print axioms FlashVerify.Lane.Batch.K10StepRow.step_completeness
#print axioms FlashVerify.Lane.Batch.K10StepRow.stepG_ll
#print axioms FlashVerify.Lane.Batch.K10StepRow.itemsC_spec
#print axioms FlashVerify.Lane.Batch.K10StepRow.itemsC_ll
#print axioms FlashVerify.Lane.Batch.K10StepRow.reads_cellOf
#print axioms FlashVerify.Lane.Batch.K10StepRow.coversK_cells
#print axioms FlashVerify.Lane.Batch.K10StepRow.readTests_foldVals
#print axioms FlashVerify.Lane.Batch.K10StepRow.absHandle_rowConst
#print axioms FlashVerify.Lane.Batch.K10StepRow.stepDuty_row
#print axioms FlashVerify.Lane.Batch.K10StepRow.stepA_row
#print axioms FlashVerify.Lane.Batch.K10StepRow.stepRow_ll
#print axioms FlashVerify.Lane.Batch.K10StepRow.soundnessD_row

/-! K10-C plan law for the run-row constant (`FlashVerify.Lane.Batch.K10RowPlan`). -/
#print axioms FlashVerify.Lane.Batch.K10RowPlan.foldTestsS_eq
#print axioms FlashVerify.Lane.Batch.K10RowPlan.planKV_of
#print axioms FlashVerify.Lane.Batch.K10RowPlan.kViewF_chainF
#print axioms FlashVerify.Lane.Batch.K10RowPlan.foldK_of
#print axioms FlashVerify.Lane.Batch.K10RowPlan.gate_plan
#print axioms FlashVerify.Lane.Batch.K10RowPlan.base_of_shape
#print axioms FlashVerify.Lane.Batch.K10RowPlan.gate_of_shape
#print axioms FlashVerify.Lane.Batch.K10RowPlan.gate_of_view
#print axioms FlashVerify.Lane.Batch.K10RowPlan.gate_at_entry
#print axioms FlashVerify.Lane.Batch.K10RowPlan.kOk_iff
#print axioms FlashVerify.Lane.Batch.K10RowPlan.kOk_itemsSk
#print axioms FlashVerify.Lane.Batch.K10RowPlan.kOk_planKV
#print axioms FlashVerify.Lane.Batch.K10RowPlan.kOk_of_order
#print axioms FlashVerify.Lane.Batch.K10RowPlan.sum_map_flatMap
#print axioms FlashVerify.Lane.Batch.K10RowPlan.nBits_row
#print axioms FlashVerify.Lane.Batch.K10RowPlan.nb_itemsSk
#print axioms FlashVerify.Lane.Batch.K10RowPlan.nb_planKV
#print axioms FlashVerify.Lane.Batch.K10RowPlan.nb_split
#print axioms FlashVerify.Lane.Batch.K10RowPlan.rowBytes_plan
#print axioms FlashVerify.Lane.Batch.K10RowPlan.entryGate_plan
#print axioms FlashVerify.Lane.Batch.K10RowPlan.entryGate_at_entry
#print axioms FlashVerify.Lane.Batch.K10RowPlan.entryD_of_rowsV
#print axioms FlashVerify.Lane.Batch.K9StaticPowers.soundness
#print axioms FlashVerify.Lane.Batch.K9StaticPowers.completeness
#print axioms FlashVerify.Lane.Batch.K9StaticPowers.localLength
#print axioms FlashVerify.Lane.Batch.K9StaticProgram.ops_eval
#print axioms FlashVerify.Lane.Batch.K9StaticProgram.soundness
#print axioms FlashVerify.Lane.Batch.K9StaticProgram.completeness
#print axioms FlashVerify.Lane.Batch.K9StaticProgram.localLength
#print axioms FlashVerify.Lane.Batch.K9StaticProgram.inputWidth
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.updateInput_eval
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.soundness
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.completeness
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.zeroFlag_words
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.active_cases
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.scaled_zero
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.scaled_one
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.update_zero
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.word_effect
#print axioms FlashVerify.Lane.Batch.K9StaticUpdates.localLength
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.soundness
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.completeness
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.powers_exact
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.power_row
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.weight_word
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.word_effect
#print axioms FlashVerify.Lane.Batch.K9WeightedProgram.localLength
#print axioms FlashVerify.Lane.Batch.BX2Sparse.toE_sumV
#print axioms FlashVerify.Lane.Batch.BX2Sparse.sum_filter_eq
#print axioms FlashVerify.Lane.Batch.BX2Sparse.toE_out
#print axioms FlashVerify.Lane.Batch.BX2Sparse.sparse_soundness
#print axioms FlashVerify.Lane.Batch.BX2Sparse.sparse_completeness
#print axioms FlashVerify.Lane.Batch.BX2Sparse.SparseMask
#print axioms FlashVerify.Lane.Batch.BX2Sparse.sparse_localLength
#print axioms FlashVerify.Lane.Batch.BX2Sparse.out_of_spec
#print axioms FlashVerify.Lane.Batch.BX2Sparse.pow_of_bat
#print axioms FlashVerify.Lane.Batch.BX2Sparse.horner_sparse
#print axioms FlashVerify.Lane.Batch.BX2Sparse.batch_of_entries
#print axioms FlashVerify.Lane.Batch.BX2Sparse.batch_of_circuit
#print axioms FlashVerify.Lane.Batch.BX2Sparse.bx2_cells
#print axioms FlashVerify.Lane.Batch.BX2Sparse.k10_link
#print axioms FlashVerify.Lane.Batch.BX2Sparse.k12_p5
#print axioms FlashVerify.Lane.Batch.BX2Sparse.k12_p5_dense

-- ClaimSplit: SkelLawP, the plan-level premise beside Inv (lane-batch-5, 13 Nov; checked on the Mac
-- with a planted must-fail control, and grepped for sorryAx by name).
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skelLawP_of_skelLaw
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skeleton_of_planP
#print axioms FlashVerify.Lane.Batch.ClaimSplit.skeleton_of_planP_in

-- K10DoorOrder (the nine door-order declarations Lookup deletes its copies of, plus the entry three).
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.doorOrder_of_closeOrdB
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.bits_tenV
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.bits_place
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.bits_run
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.row_bits
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.bitsS_true
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.bitsS_ones
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.rowHandleV_const
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.order_of_const
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.const_iff
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.order_of_relRV
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.closeOrd_at_entry
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.doorOrder_at_entry
#print axioms FlashVerify.Lane.Batch.K10DoorOrder.gate_at_entry

-- ClaimPlanShape: built for the FIRST time on 13 Nov (lane-batch-5); it had never compiled before.
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.segRun_cons
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.shape_of_segment
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.adds_claims
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.batch_split
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.claimPoint_shape
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.skeleton_of_stored
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.k9_replay
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.k9_claimPoint

-- FormTieDoor: built for the FIRST time on 13 Nov (lane-batch-5). Its `sorryAx` was never a planted
-- `sorry` — it came from `formTie_door` being REJECTED (field-notation and index-binder errors), so
-- Lean gave its callers sorry bodies. With those fixed the module is clean.
#print axioms FlashVerify.Lane.Batch.FormTieDoor.formTie_door
#print axioms FlashVerify.Lane.Batch.FormTieDoor.formTie_door_ofForm
#print axioms FlashVerify.Lane.Batch.FormTieDoor.valueOf_setDoor_keep
#print axioms FlashVerify.Lane.Batch.FormTieDoor.door_frame
#print axioms FlashVerify.Lane.Batch.FormTieDoor.takeMaskP_keep
#print axioms FlashVerify.Lane.Batch.FormTieDoor.doorDeltas_tie

-- K4FrontP: the two (a) checks on the plan constant, the `P` they give, and `hpres` for the K4-front
-- order. Built for the FIRST time on 13 Nov (lane-batch-5).
#print axioms FlashVerify.Lane.Batch.K4FrontP.frontP_of_ck
#print axioms FlashVerify.Lane.Batch.K4FrontP.FrontP.sized
#print axioms FlashVerify.Lane.Batch.K4FrontP.FrontP.degV
#print axioms FlashVerify.Lane.Batch.K4FrontP.FrontP.degL
#print axioms FlashVerify.Lane.Batch.K4FrontP.sizedB_filledBy
#print axioms FlashVerify.Lane.Batch.K4FrontP.keeps_k4RunG
#print axioms FlashVerify.Lane.Batch.K4FrontP.frontOrderG_keeps
#print axioms FlashVerify.Lane.Batch.K4FrontP.skeleton_of_storedP
#print axioms FlashVerify.Lane.Batch.K4FrontP.skeleton_of_storedP_front

-- K13PadRep: built for the FIRST time on 13 Nov (lane-batch-5). Note from the repair, already in the
-- file's docstring: if the plan puts a pad place inside W's laid vector (a "hit" place) the circuit
-- cannot be satisfied. That costs COMPLETENESS for such a plan, never soundness.
#print axioms FlashVerify.Lane.Batch.K13PadRep.padCircuit
#print axioms FlashVerify.Lane.Batch.K13PadRep.rowL_of
#print axioms FlashVerify.Lane.Batch.K13PadRep.padClause_of
#print axioms FlashVerify.Lane.Batch.K13PadRep.padMain_length
#print axioms FlashVerify.Lane.Batch.K13PadRep.coef_pad
#print axioms FlashVerify.Lane.Batch.K13PadRep.padClause_erasedEq
#print axioms FlashVerify.Lane.Batch.K13PadRep.pads_stErase

-- DoorClosed: built for the FIRST time on 13 Nov; all 41 theorems audited, standard axioms only.
#print axioms FlashVerify.Lane.Batch.DoorClosed.prodW_split
#print axioms FlashVerify.Lane.Batch.DoorClosed.tieAcc_eq

-- RecipeV, LinkHWrite: both built 13 Nov after single-token repairs.
#print axioms FlashVerify.Lane.Batch.RecipeV.horner_split_at
#print axioms FlashVerify.Lane.Batch.LinkHWrite.arrayN_length

-- Triage 13 Nov (docs/lane-notes/axiom-triage.md): category (c) rows. Each theorem below is NOT
-- reachable from any soundness root (tools/soundness_roots/batch.txt) or any other audited theorem,
-- so it is audited by nothing else; no category (a) or (b) row lacked a line. #print axioms is
-- transitive, so the 97 other unaudited-by-name theorems in the changed modules are covered by the
-- lines above and are deliberately not repeated here.

-- (c) BatchIdx: 45 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.at_carried
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.at_door
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.at_gen
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.at_old
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.at_sample
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.length_rows
#print axioms FlashVerify.Lane.Batch.BatchIdx.Laid.pre_length
#print axioms FlashVerify.Lane.Batch.BatchIdx.addTerms_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.admit_fit
#print axioms FlashVerify.Lane.Batch.BatchIdx.filter_layout
#print axioms FlashVerify.Lane.Batch.BatchIdx.flatten_getElem?
#print axioms FlashVerify.Lane.Batch.BatchIdx.flatten_length
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldOutput_keptRows
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldOutput_layout
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldOutput_masks
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldlM_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldl_append_size
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldl_if_sum
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldl_inv
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldl_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.foldl_len
#print axioms FlashVerify.Lane.Batch.BatchIdx.form_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.kind_addKept
#print axioms FlashVerify.Lane.Batch.BatchIdx.kind_switchAddKept
#print axioms FlashVerify.Lane.Batch.BatchIdx.kind_switchAddRestE
#print axioms FlashVerify.Lane.Batch.BatchIdx.kind_switchAddRestF
#print axioms FlashVerify.Lane.Batch.BatchIdx.link_indices
#print axioms FlashVerify.Lane.Batch.BatchIdx.link_layout
#print axioms FlashVerify.Lane.Batch.BatchIdx.mapM_mem
#print axioms FlashVerify.Lane.Batch.BatchIdx.mapM_sum
#print axioms FlashVerify.Lane.Batch.BatchIdx.memberSamples_size
#print axioms FlashVerify.Lane.Batch.BatchIdx.nOf_eq
#print axioms FlashVerify.Lane.Batch.BatchIdx.olds_length
#print axioms FlashVerify.Lane.Batch.BatchIdx.range_sum_zip
#print axioms FlashVerify.Lane.Batch.BatchIdx.reqRow_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.runRows_eq
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchCarried_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchFrame_kept
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchFrame_keptSum
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchGenerators_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchGenerators_length
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchOldSamples_kind
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchOldSamples_length
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchRows_kindsOk
#print axioms FlashVerify.Lane.Batch.BatchIdx.switchRows_layout

-- (c) ClaimPlanShape: 2 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.plan_of_segment
#print axioms FlashVerify.Lane.Batch.ClaimPlanShape.runFrame_idle

-- (c) ClaimPsi: 44 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Lin.add4
#print axioms FlashVerify.Lane.Batch.ClaimPsi.addW_assoc
#print axioms FlashVerify.Lane.Batch.ClaimPsi.addW_zeroW
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Lin.add_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.carriedOf_split
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claimRunAt_congr
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claimRunAt_eq
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claimRun_end
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Inst.claimRun_end_Z
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claim_end
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claim_end_hist
#print axioms FlashVerify.Lane.Batch.ClaimPsi.claim_start
#print axioms FlashVerify.Lane.Batch.ClaimPsi.close_step
#print axioms FlashVerify.Lane.Batch.ClaimPsi.close_step_hist
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Inst.layZ_ok
#print axioms FlashVerify.Lane.Batch.ClaimPsi.lay_adds
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Inst.lay_adds_Z
#print axioms FlashVerify.Lane.Batch.ClaimPsi.lay_adds_hist
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Inst.partsZ_affine
#print axioms FlashVerify.Lane.Batch.ClaimPsi.Inst.partsZ_local
#print axioms FlashVerify.Lane.Batch.ClaimPsi.pendingDoor_append
#print axioms FlashVerify.Lane.Batch.ClaimPsi.pendingDoor_one_link
#print axioms FlashVerify.Lane.Batch.ClaimPsi.post_add
#print axioms FlashVerify.Lane.Batch.ClaimPsi.post_step
#print axioms FlashVerify.Lane.Batch.ClaimPsi.post_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.psi_add
#print axioms FlashVerify.Lane.Batch.ClaimPsi.psi_congr
#print axioms FlashVerify.Lane.Batch.ClaimPsi.psi_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.runFrom_ge
#print axioms FlashVerify.Lane.Batch.ClaimPsi.runFrom_succ
#print axioms FlashVerify.Lane.Batch.ClaimPsi.runK_add
#print axioms FlashVerify.Lane.Batch.ClaimPsi.runK_congr
#print axioms FlashVerify.Lane.Batch.ClaimPsi.runK_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.stepD_add
#print axioms FlashVerify.Lane.Batch.ClaimPsi.stepD_ge
#print axioms FlashVerify.Lane.Batch.ClaimPsi.stepD_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.stepW_add
#print axioms FlashVerify.Lane.Batch.ClaimPsi.stepW_zero
#print axioms FlashVerify.Lane.Batch.ClaimPsi.tieP_add_all
#print axioms FlashVerify.Lane.Batch.ClaimPsi.tieP_add_pending
#print axioms FlashVerify.Lane.Batch.ClaimPsi.tieP_lay_now
#print axioms FlashVerify.Lane.Batch.ClaimPsi.tieP_lay_pending
#print axioms FlashVerify.Lane.Batch.ClaimPsi.tieP_nil
#print axioms FlashVerify.Lane.Batch.ClaimPsi.zeroW_addW

-- (c) ClaimSplit: 2 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.ClaimSplit.canonVL_of_canonCls
#print axioms FlashVerify.Lane.Batch.ClaimSplit.eqF_skel

-- (c) DoorClosed: 39 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.DoorClosed.bzEq_window
#print axioms FlashVerify.Lane.Batch.DoorClosed.bzOnes_entry
#print axioms FlashVerify.Lane.Batch.DoorClosed.bzOnes_window
#print axioms FlashVerify.Lane.Batch.DoorClosed.eqRun_piece
#print axioms FlashVerify.Lane.Batch.DoorClosed.eqRun_window
#print axioms FlashVerify.Lane.Batch.DoorClosed.eqTab_entry_prod
#print axioms FlashVerify.Lane.Batch.DoorClosed.eqW_eq_prodW
#print axioms FlashVerify.Lane.Batch.DoorClosed.eqW_split
#print axioms FlashVerify.Lane.Batch.DoorClosed.le_iff_mul_add
#print axioms FlashVerify.Lane.Batch.DoorClosed.leadF_weight
#print axioms FlashVerify.Lane.Batch.DoorClosed.lt_iff_mul_add
#print axioms FlashVerify.Lane.Batch.DoorClosed.pW_toNat
#print axioms FlashVerify.Lane.Batch.DoorClosed.pow_eq_prodW
#print axioms FlashVerify.Lane.Batch.DoorClosed.powersLoop_old
#print axioms FlashVerify.Lane.Batch.DoorClosed.powersLoop_size
#print axioms FlashVerify.Lane.Batch.DoorClosed.powersLoop_val
#print axioms FlashVerify.Lane.Batch.DoorClosed.powers_size
#print axioms FlashVerify.Lane.Batch.DoorClosed.prodW_mul
#print axioms FlashVerify.Lane.Batch.DoorClosed.readE_highDigit
#print axioms FlashVerify.Lane.Batch.DoorClosed.readE_ofNat
#print axioms FlashVerify.Lane.Batch.DoorClosed.readE_scaleNat
#print axioms FlashVerify.Lane.Batch.DoorClosed.readV_powers
#print axioms FlashVerify.Lane.Batch.DoorClosed.readV_runLoop
#print axioms FlashVerify.Lane.Batch.DoorClosed.readV_runLoop0
#print axioms FlashVerify.Lane.Batch.DoorClosed.readV_step
#print axioms FlashVerify.Lane.Batch.DoorClosed.reads_window
#print axioms FlashVerify.Lane.Batch.DoorClosed.reads_window_full
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_mul_prodW_split
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_pow_mul_prodW
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_prodW
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_prodW_mul
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_range_mul
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_rank1
#print axioms FlashVerify.Lane.Batch.DoorClosed.sum_runVal_segments
#print axioms FlashVerify.Lane.Batch.DoorClosed.tieLeft_entry
#print axioms FlashVerify.Lane.Batch.DoorClosed.tie_entry_running
#print axioms FlashVerify.Lane.Batch.DoorClosed.toF_fOfNat
#print axioms FlashVerify.Lane.Batch.DoorClosed.toF_radixPower
#print axioms FlashVerify.Lane.Batch.DoorClosed.two_pow_mod32_eq_prodW

-- (c) FormTieDoor: 1 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.FormTieDoor.closedAt_setDoor

-- (c) K10StepRow: 3 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.K10StepRow.ell
#print axioms FlashVerify.Lane.Batch.K10StepRow.eval_fst
#print axioms FlashVerify.Lane.Batch.K10StepRow.eval_snd

-- (c) K4FrontP: 2 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.K4FrontP.backG_sized
#print axioms FlashVerify.Lane.Batch.K4FrontP.keeps_back

-- (c) LinkHWrite: 17 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.LinkHWrite.closeDraws_of_coins
#print axioms FlashVerify.Lane.Batch.LinkHWrite.closingCoins_of_close
#print axioms FlashVerify.Lane.Batch.LinkHWrite.drawOne_of_heard
#print axioms FlashVerify.Lane.Batch.LinkHWrite.draws_of_guards
#print axioms FlashVerify.Lane.Batch.LinkHWrite.forall₂_get?_left
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkBytes_inj
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkBytes_size
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkC_length
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkH_coins_of_write
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkH_delta_of_write
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkH_of_write
#print axioms FlashVerify.Lane.Batch.LinkHWrite.linkH_read
#print axioms FlashVerify.Lane.Batch.LinkHWrite.listE_length
#print axioms FlashVerify.Lane.Batch.LinkHWrite.lookup_keptIdx
#print axioms FlashVerify.Lane.Batch.LinkHWrite.lookup_keptIdxFrom
#print axioms FlashVerify.Lane.Batch.LinkHWrite.mapM_of_rounds
#print axioms FlashVerify.Lane.Batch.LinkHWrite.posC_length

-- (c) RecipeV: 13 theorem(s) unreachable from any audited root
#print axioms FlashVerify.Lane.Batch.RecipeV.batch_split_kept
#print axioms FlashVerify.Lane.Batch.RecipeV.batch_split_val
#print axioms FlashVerify.Lane.Batch.RecipeV.carriedOf_close_val
#print axioms FlashVerify.Lane.Batch.RecipeV.close_kept_of_split
#print axioms FlashVerify.Lane.Batch.RecipeV.close_val_of_split
#print axioms FlashVerify.Lane.Batch.RecipeV.keptSum_only
#print axioms FlashVerify.Lane.Batch.RecipeV.keptSum_only_list
#print axioms FlashVerify.Lane.Batch.RecipeV.keptSum_zero
#print axioms FlashVerify.Lane.Batch.RecipeV.lowV_formVal
#print axioms FlashVerify.Lane.Batch.RecipeV.pastOf_congr
#print axioms FlashVerify.Lane.Batch.RecipeV.recipeV_close_val
#print axioms FlashVerify.Lane.Batch.RecipeV.recipeV_close_val_kept
#print axioms FlashVerify.Lane.Batch.RecipeV.recipeV_local

-- FKeep348: the F layout at place 348 -- `onRow` (half B's only writer) touches only `F.trees`,
-- so every field place 352 reads survives half B. Decision for Head's frame348-cuts.md.
-- NOT here, and NOT proved: whole-of-`coefBody` confinement (needs a loop invariant; Batch owes it).
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.refl
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.onRow
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.trans
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.foldl
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.nClaim_eq
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.planClaimsF_eq
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.kapMapF_eq
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.LS_eq
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.theta_eq
#print axioms FlashVerify.Lane.Batch.FKeep348.OnlyTrees.weightsOut_eq

-- K10TieRight: tieRight's entry-by-entry closed form -- the weights of linTie's THIRD tie run
-- (gtTree[mu] row 0), which DoorClosed does not cover. Q1b: docs/lane-notes/q1b-third-tie-run.md.
#print axioms FlashVerify.Lane.Batch.K10TieRight.tieRight_isSome
#print axioms FlashVerify.Lane.Batch.K10TieRight.tieRight_entry
#print axioms FlashVerify.Lane.Batch.K10TieRight.tieRight_size
-- the orientation control: a positive refutation of the swapped reading, since a must-fail
-- control on this definition cannot be distinguished from a whnf timeout
#print axioms FlashVerify.Lane.Batch.K10TieRight.ctlValue
#print axioms FlashVerify.Lane.Batch.K10TieRight.ctlDiffer
#print axioms FlashVerify.Lane.Batch.K10TieRight.ctlRefute

-- K10TieRightRun: the Psi adder for linTie's THIRD tie run. The adder itself was already proved
-- (DoorClosed.readV_runLoop0, general in kc/w/first/count/L); these two are the composition with
-- tieRight_entry, so the column value is stated in gam and lo rather than an opaque wr.
#print axioms FlashVerify.Lane.Batch.K10TieRightRun.readV_tieRight
#print axioms FlashVerify.Lane.Batch.K10TieRightRun.thirdRun_col

-- K10PushRuns: Fork.pushRuns changes only trees, with NO loop induction -- upstream takes the
-- arrays out of the state and puts them back, so confinement is syntactic in the reassembly.
#print axioms FlashVerify.Lane.Batch.K10PushRuns.onlyTrees_pushRuns

-- K10LsCanon: LS stays canonical through BOTH slot installers -- read (i)'s remaining content
-- (docs/lane-notes/LSOK-B-READ-I.md). pushSlot and addSlot have identical bodies and differ only
-- in the monad, so canon_modify_add is the whole arithmetic content; the folds reuse
-- K10Seq.foldlM_keep and K9Sums.foldlM_steps. ctlCanonNotVacuous is the vacuity control.
#print axioms FlashVerify.Lane.Batch.K10LsCanon.canon_modify_add
#print axioms FlashVerify.Lane.Batch.K10LsCanon.canon_pushSlot
#print axioms FlashVerify.Lane.Batch.K10LsCanon.canon_addSlot
#print axioms FlashVerify.Lane.Batch.K10LsCanon.canon_push
#print axioms FlashVerify.Lane.Batch.K10LsCanon.canon_addForm
#print axioms FlashVerify.Lane.Batch.K10LsCanon.ctlCanonNotVacuous
