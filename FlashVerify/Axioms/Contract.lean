import FlashVerify.Contract.Ledger
import FlashVerify.Contract.Statement
import FlashVerify.Contract.Blob
import FlashVerify.Contract.BlobW
import FlashVerify.Contract.LaneDutyK3
import FlashVerify.Contract.LaneBnd
import FlashVerify.Census.StepCost
import FlashVerify.Contract.LaneFrame
import FlashVerify.Contract.LaneFrameLift
import FlashVerify.Contract.LaneFrameConv
import FlashVerify.Contract.LensDownStep
import FlashVerify.Contract.MainBCore
import FlashVerify.Contract.MeetsSpans
import FlashVerify.Contract.ChainSeqDuty
import FlashVerify.Contract.ChainSeqBlock

/-! Axiom audit, step 4.1 contract (`FlashVerify.Contract.*`). -/

#print axioms FlashVerify.Contract.soundSpec_of_mainB
#print axioms FlashVerify.Contract.HashCollision.toBlake2b
#print axioms FlashVerify.Contract.Blake2bCollision.blake2b

/-! Step 4.1 contract (`FlashVerify.Contract.*`). -/
#print axioms FlashVerify.Contract.SeqSpec.completes_step
#print axioms FlashVerify.Contract.SeqSpec.completes_end
#print axioms FlashVerify.Contract.SeqSpec.runFrom_congr
#print axioms FlashVerify.Contract.step_lift
#print axioms FlashVerify.Contract.step_roundless
#print axioms FlashVerify.Contract.run_of_folds
#print axioms FlashVerify.Contract.stepsOf_some
#print axioms FlashVerify.Contract.stepsOf_of_ride
#print axioms FlashVerify.Contract.ride_of_stepsOf
#print axioms FlashVerify.Contract.tiePrem_of_facts_gen
#print axioms FlashVerify.Contract.accept_gen
#print axioms FlashVerify.Contract.steps_of_ride
#print axioms FlashVerify.Contract.ride_of_steps
#print axioms FlashVerify.Contract.accept_of_steps
#print axioms FlashVerify.Contract.yes_of_sides
#print axioms FlashVerify.Contract.steps_of_boundary
#print axioms FlashVerify.Contract.SeqRow.pushes
#print axioms FlashVerify.Contract.SeqRow.last
#print axioms FlashVerify.Contract.SeqRow.anchor
#print axioms FlashVerify.Contract.Ledger.tiePrem_of_facts
#print axioms FlashVerify.Contract.soundSpec_of_honest

/-! Step 4.1 contract, form B composition (`FlashVerify.Contract.Compose`, `Ledger` J). -/
#print axioms FlashVerify.Contract.SeqSpec.segment_refl
#print axioms FlashVerify.Contract.SeqSpec.runFrom_add
#print axioms FlashVerify.Contract.SeqSpec.segment_trans
#print axioms FlashVerify.Contract.eq_or_collision
#print axioms FlashVerify.Contract.size_stateHash
#print axioms FlashVerify.Contract.size_logDigest
#print axioms FlashVerify.Contract.append_cancel
#print axioms FlashVerify.Contract.foldl_logStep_inj_or_collision
#print axioms FlashVerify.Contract.logDigest_inj_or_collision
#print axioms FlashVerify.Contract.logRel_unique
#print axioms FlashVerify.Contract.ChunkSpec.toR
#print axioms FlashVerify.Contract.prefix_of_chunksR
#print axioms FlashVerify.Contract.runs_of_chunksR
#print axioms FlashVerify.Contract.mainB_of_chunksR
#print axioms FlashVerify.Contract.mainB_of_chunks
#print axioms FlashVerify.Contract.Ledger.mainB_of_ledgerR
#print axioms FlashVerify.Contract.Ledger.mainB_of_ledger

/-! Contract 16.6 item 1: blobs and the swappable cut/blob hash (`FlashVerify.Contract.Blob`). -/
#print axioms FlashVerify.Contract.CutHashI.eq_or_collision
#print axioms FlashVerify.Contract.stateHashI_hash
#print axioms FlashVerify.Contract.stateHashI_collision
#print axioms FlashVerify.Contract.stateHashI_inStatement
#print axioms FlashVerify.Contract.Ledger.cellListBytes_size
#print axioms FlashVerify.Contract.Ledger.cellListBytes_inj
#print axioms FlashVerify.Contract.Ledger.BlobFor.bytes_size
#print axioms FlashVerify.Contract.Ledger.BlobFor.bytes_inj
#print axioms FlashVerify.Contract.Ledger.BlobFor.handle_size
#print axioms FlashVerify.Contract.Ledger.BlobFor.eq_or_collision
#print axioms FlashVerify.Contract.Ledger.BlobFor.eq_or_hashCollision
#print axioms FlashVerify.Contract.Ledger.BlobFor.ofProvable
#print axioms FlashVerify.Contract.partRel_unique
#print axioms FlashVerify.Contract.StateRelR.ofParts
#print axioms FlashVerify.Contract.ofParts_toParts
#print axioms FlashVerify.Contract.Ledger.LogStateFor.toBlobs_rel
#print axioms FlashVerify.Contract.partRel_iff
#print axioms FlashVerify.Contract.partRel_frame
#print axioms FlashVerify.Contract.partRel_read
#print axioms FlashVerify.Contract.PartSplit.ofComponents
#print axioms FlashVerify.Contract.ofComponents_read

/-! Contract 16.6 item 5: the per-step compression table (`FlashVerify.Census.StepCost`). -/
#print axioms FlashVerify.Census.stepCost_length
#print axioms FlashVerify.Census.stepCost_totals
#print axioms FlashVerify.Census.stepCost_rounds
#print axioms FlashVerify.Contract.Ledger.stepCompressions_census

/-! Value law r2 section 4: witnessed blob split (`FlashVerify.Contract.BlobW`). -/

#print axioms FlashVerify.Contract.WitSplit.pins_unique
#print axioms FlashVerify.Contract.partRelW_unique
#print axioms FlashVerify.Contract.partRelW_read
#print axioms FlashVerify.Contract.StateRelR.ofPartsW
#print axioms FlashVerify.Contract.StateRelR.withWit
#print axioms FlashVerify.Contract.PartSplit.toW
#print axioms FlashVerify.Contract.partRelW_toW

/-! Value law r2b section 4: one handle over a witness's blobs (`FlashVerify.Contract.BlobW`). -/

#print axioms FlashVerify.Contract.cat_fixed_append_inj
#print axioms FlashVerify.Contract.WitSplit.handle_eq
#print axioms FlashVerify.Contract.WitSplit.handleC_open
#print axioms FlashVerify.Contract.WitSplit.handleC_inj
#print axioms FlashVerify.Contract.WitSplit.handle_inj
#print axioms FlashVerify.Contract.WitSplit.handleC_unique
#print axioms FlashVerify.Contract.StateRelR.withWitH
#print axioms FlashVerify.Contract.StateRelR.withWitH_wit_unique
#print axioms FlashVerify.Contract.StateRelR.withWitH_read
/-! DRAFT join table (`FlashVerify.Contract.LaneDuty`, `LaneDutyK3`; branch draft/laneduty). -/
#print axioms FlashVerify.Contract.Join.span_run
#print axioms FlashVerify.Contract.Join.mainB_of_duties
#print axioms FlashVerify.Contract.Join.laneOfChunks
/-! DRAFT boundary record (`FlashVerify.Contract.LaneBnd`, `LaneLens`; branch draft/laneduty). -/
#print axioms FlashVerify.Contract.Join.chunkFwd_lift
#print axioms FlashVerify.Contract.Join.Handover.posInv_of_liftB
#print axioms FlashVerify.Contract.JoinB.Facts.carry
#print axioms FlashVerify.Contract.JoinB.Span.comp
#print axioms FlashVerify.Contract.JoinB.Duty.sound
#print axioms FlashVerify.Contract.JoinB.mainB
#print axioms FlashVerify.Contract.JoinB.mainB_list
#print axioms FlashVerify.Contract.JoinB.mainStatementB
#print axioms FlashVerify.Contract.JoinB.Meets.sound
#print axioms FlashVerify.Contract.JoinB.mainStatementB_ofList
#print axioms FlashVerify.Contract.JoinB.Duty.ofLane
#print axioms FlashVerify.Contract.JoinB.Duty.lift
#print axioms FlashVerify.Contract.JoinB.recFixed_of_lenses
#print axioms FlashVerify.Contract.Join.Handover.posInv_of_bnd
#print axioms FlashVerify.Contract.Join.Handover.made_of_liftB

-- Contract/LaneFrame
#print axioms FlashVerify.Contract.Join.withFrame_runFrom
#print axioms FlashVerify.Contract.Join.withFrame_segment
#print axioms FlashVerify.Contract.Join.frameSb_enc
#print axioms FlashVerify.Contract.Join.shiftCuts_succ
#print axioms FlashVerify.Contract.Join.frameCuts_succ

-- Contract/LaneFrameLift
#print axioms FlashVerify.Contract.Join.liftAt_self
#print axioms FlashVerify.Contract.Join.chunkFwd_liftAt
#print axioms FlashVerify.Contract.Join.Duty.ofFramed_ens
-- Contract/LaneFrameConv
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConv
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConv_ens
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConv_ens_zero
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConv_ens_last
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConv_M
#print axioms FlashVerify.Contract.Join.convPos_eq
#print axioms FlashVerify.Contract.Join.convEns_zero
#print axioms FlashVerify.Contract.Join.convEns_succ
#print axioms FlashVerify.Contract.Join.convEns_last
#print axioms FlashVerify.Contract.Join.chunkFwd_congr

/-! ## 4.4: `LensDown` reduced to a per-step obligation (`Contract/LensDownStep.lean`).

`LensDown` is an instantiation obligation with no closer in the tree; this reduces it from a
statement about segments to one about a single step, which a lane can discharge from its block's
semantics. -/
#print axioms FlashVerify.Contract.JoinB.runFrom_one'
#print axioms FlashVerify.Contract.JoinB.StepDown
#print axioms FlashVerify.Contract.JoinB.lensDown_of_step

-- Contract/MainBCore (ruling 101): the PROVED part of the end-to-end claim. The `sorry` leaves
-- live in Contract/MainB.lean, which nothing imports and which is therefore absent from this
-- audit by design.
-- (MainBCore.mainStatementB_ofList_or: deleted, ruling 217; its line went with it)
#print axioms FlashVerify.Contract.MainBCore.family_nonempty
#print axioms FlashVerify.Contract.MainBCore.theChunks
#print axioms FlashVerify.Contract.MainBCore.ArmLemmaOr

-- Contract/MeetsSpans (ruling 166): the join table from per-duty span equations, the generic half
-- of the `meets` plan of record.
#print axioms FlashVerify.Contract.JoinB.Meets.ofSpans
/-! ## front44 carry: the `ChainSeqBlock` import chain (8 modules).

Axiom lines for the declarations this carry brings onto `main`. The chain is the import closure of
`FlashVerify.Contract.ChainSeqBlock` intersected with the files `lane/front44` changed:

  new      Contract/ChainSeq, Contract/ChainSeqDuty, Contract/ChainSeqBlock
  modified Arm/Step, Contract/LaneBnd, Contract/LaneDuty, Contract/LaneDutyK3, Contract/LaneLens

Every one of the eight is this lane's own work: the diff merge-base -> main is empty on all of them.
-/

-- ChainSeq
#print axioms FlashVerify.Contract.ChainSeq.Lc₁_eq_Lk
#print axioms FlashVerify.Contract.ChainSeq.Lc₁_σ
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.cut_start
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_end
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_endW
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_mid
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_whole
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_wholeW
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStepW_of_step
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStepW_of_wholeStep
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStep_of_wholeStepW
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStep_of_wholeStepW_forall
#print axioms FlashVerify.Contract.ChainSeq.blocksInOrder_split
#print axioms FlashVerify.Contract.ChainSeq.blocks_at_link
#print axioms FlashVerify.Contract.ChainSeq.blocks_at_post
#print axioms FlashVerify.Contract.ChainSeq.blocks_at_pre
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_len
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_step_at_link
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_step_iff
#print axioms FlashVerify.Contract.ChainSeq.getElem?_flatMap_append
#print axioms FlashVerify.Contract.ChainSeq.linkOff_succ
#print axioms FlashVerify.Contract.ChainSeq.linkOff_uniform
#print axioms FlashVerify.Contract.ChainSeq.link_length
#print axioms FlashVerify.Contract.ChainSeq.link_slot_batch
#print axioms FlashVerify.Contract.ChainSeq.link_slot_behind
#print axioms FlashVerify.Contract.ChainSeq.link_slot_cleared
#print axioms FlashVerify.Contract.ChainSeq.link_slot_close
#print axioms FlashVerify.Contract.ChainSeq.link_slot_hear
#print axioms FlashVerify.Contract.ChainSeq.segment_of_step
#print axioms FlashVerify.Contract.ChainSeq.segment_of_stepQ

-- ChainSeqBlock
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.cut_owes
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_endW_carry
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_endW_owes
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_end_carry
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_end_owes
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_mid_slice
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.owesAt_and
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.owesAt_of_local
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.owesAt_trans
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.rel_put
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStepW_carry
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStepW_mono
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStep_carry
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.wholeStep_mono
#print axioms FlashVerify.Contract.ChainSeq.blockDutyL
#print axioms FlashVerify.Contract.ChainSeq.blockDutyPlaced
#print axioms FlashVerify.Contract.ChainSeq.carryRec_out
#print axioms FlashVerify.Contract.ChainSeq.dcutL_inner
#print axioms FlashVerify.Contract.ChainSeq.dcutL_last
#print axioms FlashVerify.Contract.ChainSeq.dcutL_zero
#print axioms FlashVerify.Contract.ChainSeq.ensL_mid
#print axioms FlashVerify.Contract.ChainSeq.makes_ofList
#print axioms FlashVerify.Contract.ChainSeq.makes_ofRec
#print axioms FlashVerify.Contract.ChainSeq.placed_cuts_le
#print axioms FlashVerify.Contract.ChainSeq.posL_ge
#print axioms FlashVerify.Contract.ChainSeq.posL_lt

-- ChainSeqDuty
#print axioms FlashVerify.Contract.ChainSeq.blockDuty
#print axioms FlashVerify.Contract.ChainSeq.blockDutyLc₁_sound
#print axioms FlashVerify.Contract.ChainSeq.blockDuty_fwd_of_local

-- Contract/LaneBnd (new on main with this carry)
#print axioms FlashVerify.Contract.JoinB.chunkFwd_monoC

/-! ## front44 carry: the audit gap `branch-check` found (14 Nov).

`branch-check` on `edab0c8f` reported "22 changed theorem(s) have NO '#print axioms' line anywhere --
they were never audited, so the axiom count below says nothing about them", plus one BARE-NAME
collision: `LaneBnd`'s `chunkFwd_mono` was being counted as audited by the line for the DIFFERENT
theorem `chunkFwd_monoC`. None of these 23 was audited on `main` or on `lane/front44`.

Namespaces resolved by `namespace`/`section`/`end` nesting and cross-checked two ways: the three
`Placed.*` names appear verbatim in `lane/front44`'s own `Axioms/Contract.lean`, and `chunkFwd_mono`
and `segment_split` are confirmed by `LaneFrameLift.lean:26`'s
`open FlashVerify.Contract.JoinB (... chunkFwd_mono segment_split ...)`. -/

-- Contract/ChainSeqBlock
#print axioms FlashVerify.Contract.ChainSeq.Placed.down
#print axioms FlashVerify.Contract.ChainSeq.Placed.owes_local
#print axioms FlashVerify.Contract.ChainSeq.Placed.up

-- Contract/LaneBnd (namespace JoinB)
#print axioms FlashVerify.Contract.JoinB.ChainL.append
#print axioms FlashVerify.Contract.JoinB.ChainL.cons
#print axioms FlashVerify.Contract.JoinB.Duty.acc_of_chainL
#print axioms FlashVerify.Contract.JoinB.Duty.acc_of_flat
#print axioms FlashVerify.Contract.JoinB.Duty.lift_ens
#print axioms FlashVerify.Contract.JoinB.Fact.frame_seg
#print axioms FlashVerify.Contract.JoinB.FlatB.off_le
#print axioms FlashVerify.Contract.JoinB.ListAcc.of_chainL
#print axioms FlashVerify.Contract.JoinB.SpanSound.fold
#print axioms FlashVerify.Contract.JoinB.SpanSound.refl
#print axioms FlashVerify.Contract.JoinB.chunkFwd_mono
#print axioms FlashVerify.Contract.JoinB.segment_self
#print axioms FlashVerify.Contract.JoinB.segment_split

-- Contract/LaneBnd (namespace Join)
#print axioms FlashVerify.Contract.Join.Handover.makes_of_out

-- Contract/LaneDuty
#print axioms FlashVerify.Contract.Join.Flat.off_mono

-- Contract/LaneDutyK3
#print axioms FlashVerify.Contract.Join.Cuts.mono'
#print axioms FlashVerify.Contract.Join.chunkFwd_of_chunkSpecR
#print axioms FlashVerify.Contract.Join.cutP_frameOfR

-- Contract/LaneLens
#print axioms FlashVerify.Contract.Join.Handover.posInv_of_owes
#print axioms FlashVerify.Contract.Join.Lens.partRel_put
