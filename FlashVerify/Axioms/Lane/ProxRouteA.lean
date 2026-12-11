import FlashVerify.Lane.Prox.K12ChunkSeqG
import FlashVerify.Lane.Prox.K12ArmLift
import FlashVerify.Lane.Prox.K12DutyGen
import FlashVerify.Lane.Prox.K12Duty
import FlashVerify.Lane.Prox.K12DutyEns
import FlashVerify.Lane.Prox.K12ChunkBaseReadG
import FlashVerify.Lane.Prox.K12OpensBridge
import FlashVerify.Lane.Prox.K12PathHalf

/-! Axiom audit: Prox route (A) and the K12 duty, RE-TYPED onto the run stack (Gate C; rulings
134/184; route (i) for the run value, 188 Q2 / 231). Static `K : Arm.BCfg`, per-proof `Arm.RunCtx`
in the state; no `BCtx` and no run value is a family parameter. Full names, so the gate's tail match
cannot credit them from another namespace. Every `theorem` of the 8 modules (59), plus the defs
`k12Duty₁` and `withCtx` (they carry proofs). State: `docs/lane-notes/PROX-GATEC-STATE.md`. -/

#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.readPart_some'
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.guard
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.readPartG_some
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.readPartG_of
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.runPartsG_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.seqGR_step_some
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.seqGR_runFrom_ctx
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.seqGR_ctx_const
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.runPartsG_of_runFromR
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.runPartsG_of_segmentR
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.flatten_cons'
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.words_append
#print axioms FlashVerify.Lane.Prox.K12ChunkSeqG.opensTie_of_runPartsG
#print axioms FlashVerify.Lane.Prox.K12ArmLift.composed_rounds
#print axioms FlashVerify.Lane.Prox.K12ArmLift.kind_rounds_eq
#print axioms FlashVerify.Lane.Prox.K12ArmLift.kind_rounds_parts
#print axioms FlashVerify.Lane.Prox.K12ArmLift.readPart_some
#print axioms FlashVerify.Lane.Prox.K12ArmLift.flatten_cons
#print axioms FlashVerify.Lane.Prox.K12ArmLift.runParts_reads
#print axioms FlashVerify.Lane.Prox.K12ArmLift.runParts_of_runFrom
#print axioms FlashVerify.Lane.Prox.K12ArmLift.runParts_of_segment
#print axioms FlashVerify.Lane.Prox.K12ArmLift.seatShape_inside
#print axioms FlashVerify.Lane.Prox.K12ArmLift.seatShape_inside_unit
#print axioms FlashVerify.Lane.Prox.K12ArmLift.seatInit_chain
#print axioms FlashVerify.Lane.Prox.K12ArmLift.seatInitR_chain
#print axioms FlashVerify.Lane.Prox.K12ArmLift.seatInitR_ctx
#print axioms FlashVerify.Lane.Prox.K12ArmLift.armLift
#print axioms FlashVerify.Lane.Prox.K12DutyGen.wholeStepS_of_wholeStep
#print axioms FlashVerify.Lane.Prox.K12DutyGen.soundness_mono
#print axioms FlashVerify.Lane.Prox.K12DutyGen.soundness_and
#print axioms FlashVerify.Lane.Prox.K12DutyGen.chunkFwd_of_loc
#print axioms FlashVerify.Lane.Prox.K12Duty.chainSeq_segment_at_post
#print axioms FlashVerify.Lane.Prox.K12Duty.makes_of_posFact
#print axioms FlashVerify.Lane.Prox.K12Duty.withCtx
#print axioms FlashVerify.Lane.Prox.K12Duty.relERctx
#print axioms FlashVerify.Lane.Prox.K12Duty.relERctx_rel_iff
#print axioms FlashVerify.Lane.Prox.K12Duty.fwdR_of_chunkSpecR
#print axioms FlashVerify.Lane.Prox.K12Duty.locFwd_of_fwdR
#print axioms FlashVerify.Lane.Prox.K12Duty.wholeStepS_of_lift
#print axioms FlashVerify.Lane.Prox.K12Duty.k12Duty₁
#print axioms FlashVerify.Lane.Prox.K12Duty.k12Duty₁_sound
#print axioms FlashVerify.Lane.Prox.K12DutyEns.k12ArmLift_of
#print axioms FlashVerify.Lane.Prox.K12DutyEns.k12ArmLift_seatInitR
#print axioms FlashVerify.Lane.Prox.K12DutyEns.chainPost_back
#print axioms FlashVerify.Lane.Prox.K12DutyEns.seat_of_back
#print axioms FlashVerify.Lane.Prox.K12DutyEns.soundness_of_indep
#print axioms FlashVerify.Lane.Prox.K12DutyEns.assembly_indep
#print axioms FlashVerify.Lane.Prox.K12DutyEns.viewSound_uniform
#print axioms FlashVerify.Lane.Prox.K12DutyEns.hK_of_family
#print axioms FlashVerify.Lane.Prox.K12DutyEns.fwdR_of_forward
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseReadG.valsBelow_filter
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseReadG.colsOf_below
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseReadG.words_of_cells
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseReadG.commit_readG
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.nm_nm
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.vhT_nm_right
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.vhT_nm_left
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.pathOK_of_opened
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.toList_eq_map_finRange
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.forall₂_const
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.cols_leavesOf
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.opens_of_open
#print axioms FlashVerify.Lane.Prox.K12OpensBridge.hroot_of_cut
#print axioms FlashVerify.Lane.Prox.K12PathHalf.basePart_guarded
