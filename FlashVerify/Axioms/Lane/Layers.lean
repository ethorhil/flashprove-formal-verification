import FlashVerify.Lane.Layers.ForkSized
import FlashVerify.Lane.Layers.K4Claims
import FlashVerify.Lane.Layers.K4ClaimFacts
import FlashVerify.Lane.Layers.K4Decide
import FlashVerify.Lane.Layers.K4Hear
import FlashVerify.Lane.Layers.K4Rounds
import FlashVerify.Lane.Layers.K5Tables
import FlashVerify.Lane.Layers.K5Plan
import FlashVerify.Lane.Layers.K5PlanStored
import FlashVerify.Lane.Layers.K5Stored
import FlashVerify.Lane.Layers.K5Seat
import FlashVerify.Lane.Layers.K5Rounds
import FlashVerify.Lane.Layers.K5Sum
import FlashVerify.Lane.Layers.K5Claims
import FlashVerify.Lane.Layers.K5ClaimFacts
import FlashVerify.Lane.Layers.K5HearOk
import FlashVerify.Lane.Layers.K5Chain
import FlashVerify.Lane.Layers.K5RunExport
import FlashVerify.Lane.Layers.K4ChunkExport
import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.ChunkVmMEx
import FlashVerify.Pilot.ChunkVmMPubEx
import FlashVerify.Lane.Layers.HA.LogWrite
import FlashVerify.Lane.Layers.HA.PullN
import FlashVerify.Lane.Layers.HA.Begin
import FlashVerify.Lane.Layers.HA.Bridge
import FlashVerify.Lane.Layers.HA.FormValue
import FlashVerify.Lane.Layers.HA.Counter
import FlashVerify.Lane.Layers.HA.Powers
import FlashVerify.Lane.Layers.HA.Heard
import FlashVerify.Lane.Layers.HA.K5Use
import FlashVerify.Lane.Layers.HA.Walk
import FlashVerify.Lane.Layers.HA.Row
import FlashVerify.Lane.Layers.HA.StepDown
import FlashVerify.Lane.Layers.HA.EqTab
import FlashVerify.Lane.Layers.HA.EndTerm
import FlashVerify.Lane.Layers.HA.NonZero
import FlashVerify.Lane.Layers.K4LayerFacts
import FlashVerify.Lane.Layers.K4LayerExport
import FlashVerify.Lane.Layers.K4PlanStored
import FlashVerify.Lane.Layers.K5GroupHear
import FlashVerify.Lane.Layers.K5GroupEns
import FlashVerify.Lane.Layers.K5GroupFrame
import FlashVerify.Lane.Layers.K5GroupMid
import FlashVerify.Lane.Layers.K5GroupStep
import FlashVerify.Lane.Layers.K5ViewTie
import FlashVerify.Lane.Layers.K5ViewTie2
import FlashVerify.Lane.Layers.K5GroupExport
import FlashVerify.Lane.Layers.K5GroupIff
import FlashVerify.Lane.Layers.K5GroupWords
import FlashVerify.Lane.Layers.K5GroupStored
import FlashVerify.Lane.Layers.K5SeatStored
import FlashVerify.Lane.Layers.K4Skel
import FlashVerify.Lane.Layers.K4SkelK3
import FlashVerify.Lane.Layers.K5GroupB
import FlashVerify.Lane.Layers.K5GroupDutyB
import FlashVerify.Lane.Layers.K5GroupDutyT
import FlashVerify.Lane.Layers.K5GroupGuar
import FlashVerify.Lane.Layers.K5GroupMK
import FlashVerify.Lane.Layers.K5GroupT
import FlashVerify.Lane.Layers.HA.SumOps
import FlashVerify.Lane.Layers.HA.LevelOps
import FlashVerify.Lane.Layers.K5Erase
import FlashVerify.Lane.Layers.K5GroupEntry
import FlashVerify.Lane.Layers.K5LawKeep
import FlashVerify.Lane.Layers.K5GroupExit
/-! Axiom audit, lane Layers (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

#print axioms FlashVerify.Lane.Layers.K5.cfg
#print axioms FlashVerify.Lane.Layers.K5.tableKR
#print axioms FlashVerify.Lane.Layers.K5.tableWH
#print axioms FlashVerify.Lane.Layers.K5.tableKFD
#print axioms FlashVerify.Lane.Layers.K5.tableR16
#print axioms FlashVerify.Lane.Layers.K5.scales_stored
#print axioms FlashVerify.Lane.Layers.K5.yFull_ldh
#print axioms FlashVerify.Lane.Layers.K5.yFull_Lam
#print axioms FlashVerify.Lane.Layers.K5.AttAt.ofStored
#print axioms FlashVerify.Lane.Layers.K5.y_eq
#print axioms FlashVerify.Lane.Layers.K5.s_eq
#print axioms FlashVerify.Lane.Layers.K5.ldh_eq
#print axioms FlashVerify.Lane.Layers.K5.smOf_eq

#print axioms FlashVerify.Lane.Layers.K4.decide_keeps
#print axioms FlashVerify.Lane.Layers.K4.decide_reads
#print axioms FlashVerify.Lane.Layers.K4.freeSlot_seat_ok
#print axioms FlashVerify.Lane.Layers.K4.block_after
#print axioms FlashVerify.Lane.Layers.K4.hearAt_iff
#print axioms FlashVerify.Lane.Layers.K4.decide_seat_iff
#print axioms FlashVerify.Lane.Layers.K4.seatOwn_lawful
#print axioms FlashVerify.Lane.Layers.K4.owed_isNone_iff
#print axioms FlashVerify.Lane.Layers.K4.decide_iff
#print axioms FlashVerify.Lane.Layers.K4.decideC_iff
#print axioms FlashVerify.Lane.Layers.K4.decide_frame
#print axioms FlashVerify.Lane.Layers.K4.decideC_frame
#print axioms FlashVerify.Lane.Layers.K4.blockAtS_after
#print axioms FlashVerify.Lane.Layers.K4.blockAtC_after
#print axioms FlashVerify.Lane.Layers.K4.freeSlot_frame
#print axioms FlashVerify.Lane.Layers.K4.onTape_some
#print axioms FlashVerify.Lane.Layers.K4.pscRound_out
#print axioms FlashVerify.Lane.Layers.K4.weightT_fixedInv
#print axioms FlashVerify.Lane.Layers.K4.roundIn_out
#print axioms FlashVerify.Lane.Layers.K4.roundIn_tie
#print axioms FlashVerify.Lane.Layers.K4.runFrom_pscSeq
#print axioms FlashVerify.Lane.Layers.K4.pscSeq_runs
#print axioms FlashVerify.Lane.Layers.K4.fit_cons
#print axioms FlashVerify.Lane.Layers.K4.tscLoop_out
#print axioms FlashVerify.Lane.Layers.K4.levelRounds_out
#print axioms FlashVerify.Lane.Layers.K4.foldRounds_out
#print axioms FlashVerify.Lane.Layers.K4.tscLoop_runs
#print axioms FlashVerify.Lane.Layers.K4.levelR_size
#print axioms FlashVerify.Lane.Layers.K4.levelR_other
#print axioms FlashVerify.Lane.Layers.K4.levelR_at
#print axioms FlashVerify.Lane.Layers.K4.levelRounds_lt
#print axioms FlashVerify.Lane.Layers.K4.levelRounds_r
#print axioms FlashVerify.Lane.Layers.K4.pscRow_out
#print axioms FlashVerify.Lane.Layers.K4.pscBegin_out
#print axioms FlashVerify.Lane.Layers.K5.products_shapeOk
#print axioms FlashVerify.Lane.Layers.K5.keyStage_shapeOk
#print axioms FlashVerify.Lane.Layers.K5.planOk_eq
#print axioms FlashVerify.Lane.Layers.K5.script_all
#print axioms FlashVerify.Lane.Layers.K5.planOk_iff
#print axioms FlashVerify.Lane.Layers.K5.planOk_sum_degrees
#print axioms FlashVerify.Lane.Layers.K5.k5AtN_planOk
#print axioms FlashVerify.Lane.Layers.K5.planOk_ownW
#print axioms FlashVerify.Lane.Layers.K5.planOk_stored
#print axioms FlashVerify.Lane.Layers.K5.planOk_stored'
#print axioms FlashVerify.Lane.Layers.K5.owed_none_iff
#print axioms FlashVerify.Lane.Layers.K5.ledger_some_iff
#print axioms FlashVerify.Lane.Layers.K5.lay_some_iff
#print axioms FlashVerify.Lane.Layers.K5.decide_iff
#print axioms FlashVerify.Lane.Layers.K5.decide_frame
#print axioms FlashVerify.Lane.Layers.K5.left_over_never
#print axioms FlashVerify.Lane.Layers.K5.claimsOkAtO_iff
#print axioms FlashVerify.Lane.Layers.K5.entriesOf_append
#print axioms FlashVerify.Lane.Layers.K5.cons_bind
#print axioms FlashVerify.Lane.Layers.K5.cons_listMapM
#print axioms FlashVerify.Lane.Layers.K5.cons_take
#print axioms FlashVerify.Lane.Layers.K5.cons_sum
#print axioms FlashVerify.Lane.Layers.K5.cons_close
#print axioms FlashVerify.Lane.Layers.K5.cons_batch
#print axioms FlashVerify.Lane.Layers.K5.readAll_fits
#print axioms FlashVerify.Lane.Layers.K5.cons_drive
#print axioms FlashVerify.Lane.Layers.K5.hear_cons
#print axioms FlashVerify.Lane.Layers.K5.hear_rest
#print axioms FlashVerify.Lane.Layers.K5.decide_fits

#print axioms FlashVerify.Lane.Layers.K5.sum_of_whole
#print axioms FlashVerify.Lane.Layers.K5.sum_eq
#print axioms FlashVerify.Lane.Layers.K5.batch_eq
#print axioms FlashVerify.Lane.Layers.K5.batch_vals
#print axioms FlashVerify.Lane.Layers.K5.batch_of
#print axioms FlashVerify.Lane.Layers.K5.batch_iff
#print axioms FlashVerify.Lane.Layers.K5.batch_nil
#print axioms FlashVerify.Lane.Layers.K5.powersFrom_getD
#print axioms FlashVerify.Lane.Layers.K5.powersFrom_length
#print axioms FlashVerify.Lane.Layers.K5.batched_eq
#print axioms FlashVerify.Lane.Layers.K5.batched_zero
#print axioms FlashVerify.Lane.Layers.K5.batched_succ
#print axioms FlashVerify.Lane.Layers.K4.front_lookup
#print axioms FlashVerify.Lane.Layers.K4.back_lookup
#print axioms FlashVerify.Lane.Layers.K4.freeSlot_lookup
#print axioms FlashVerify.Lane.Layers.K4.front_count_free
#print axioms FlashVerify.Lane.Layers.K4.back_count_free
#print axioms FlashVerify.Lane.Layers.K4.liftRun_ok
#print axioms FlashVerify.Lane.Layers.K4.liftRun_runOf_ok
#print axioms FlashVerify.Lane.Layers.K4.front_ok
#print axioms FlashVerify.Lane.Layers.K4.back_ok
#print axioms FlashVerify.Lane.Layers.K4.freeSlot_ok
#print axioms FlashVerify.Lane.Layers.K4.claims_are_forms

#print axioms FlashVerify.Lane.Layers.K5Claims.claims_eq
#print axioms FlashVerify.Lane.Layers.K5Claims.lookup_first
#print axioms FlashVerify.Lane.Layers.K5Claims.lookup_keys
#print axioms FlashVerify.Lane.Layers.K5Claims.lookup_join
#print axioms FlashVerify.Lane.Layers.K5Claims.lookup_second
#print axioms FlashVerify.Lane.Layers.K5Claims.runN_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.named_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.firstK_some_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.secondK_some_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.keysK_some_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.joinRun_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.first_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.keys_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.second_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.join_ok_iff
#print axioms FlashVerify.Lane.Layers.K5Claims.site_spec
#print axioms FlashVerify.Lane.Layers.K5Claims.run_base

#print axioms FlashVerify.Lane.Layers.K4.k4_front_runFact
#print axioms FlashVerify.Lane.Layers.K4.k4_back_runFact
#print axioms FlashVerify.Lane.Layers.K4.k4_front_fact
#print axioms FlashVerify.Lane.Layers.K4.k4_back_fact
#print axioms FlashVerify.Lane.Layers.K4.k4_after_fact

#print axioms FlashVerify.Lane.Layers.K5Claims.k5_runFact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_fact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_first_runFact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_keys_runFact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_join_runFact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_second_runFact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_first_fact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_keys_fact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_join_fact
#print axioms FlashVerify.Lane.Layers.K5Claims.k5_second_fact

#print axioms FlashVerify.Lane.Layers.K4.rsOf_snd
#print axioms FlashVerify.Lane.Layers.K4.claimAfter_pscAfter
#print axioms FlashVerify.Lane.Layers.K4.fit_rsOf
#print axioms FlashVerify.Lane.Layers.K4.pscRun_of
#print axioms FlashVerify.Lane.Layers.K4.pscRun_ms
#print axioms FlashVerify.Lane.Layers.K4.equality_fixedInv
#print axioms FlashVerify.Lane.Layers.K4.plain_fixedInv
#print axioms FlashVerify.Lane.Layers.K4.runP_started
#print axioms FlashVerify.Lane.Layers.K4.endedP_same
#print axioms FlashVerify.Lane.Layers.K4.sc_endP
#print axioms FlashVerify.Lane.Layers.K4.levelIn_run
#print axioms FlashVerify.Lane.Layers.K4.tscIn_run
#print axioms FlashVerify.Lane.Layers.K4.hearStack_run
#print axioms FlashVerify.Lane.Layers.K4.hearGated_run
#print axioms FlashVerify.Lane.Layers.K4.roundIn_sum2
#print axioms FlashVerify.Lane.Layers.K4.wsForkRounds_spec
#print axioms FlashVerify.Lane.Layers.K4.flatForkEnd_run
#print axioms FlashVerify.Lane.Layers.K4.hearFl_runs
#print axioms FlashVerify.Lane.Layers.K4.hearFl_some_runs
#print axioms FlashVerify.Lane.Layers.K4.decide_runs
#print axioms FlashVerify.Lane.Layers.K5.hear_succeeds
#print axioms FlashVerify.Lane.Layers.K5.hear_some_iff
#print axioms FlashVerify.Lane.Layers.K5.decide_succeeds
#print axioms FlashVerify.Lane.Layers.K5.decide_ok_iff_fits
#print axioms FlashVerify.Lane.Layers.K5.groupsOf_rounds
#print axioms FlashVerify.Lane.Layers.K5.blockStep_iff
#print axioms FlashVerify.Lane.Layers.K5.fits_noDigest
#print axioms FlashVerify.Lane.Layers.K5.blockStep_seat_iff
#print axioms FlashVerify.Lane.Layers.K5.script_ownC_slots
#print axioms FlashVerify.Lane.Layers.K5.rounds_ownC_length
#print axioms FlashVerify.Lane.Layers.K5.planS_length
#print axioms FlashVerify.Lane.Layers.K5.planS_lt
#print axioms FlashVerify.Lane.Layers.K5.rounds_entries
#print axioms FlashVerify.Lane.Layers.K5.plan_msg
#print axioms FlashVerify.Lane.Layers.K5.plan_drawE
#print axioms FlashVerify.Lane.Layers.K5.plan_kind

#print axioms FlashVerify.Lane.Layers.K5C.k5Cut_size
#print axioms FlashVerify.Lane.Layers.K5C.runFrom_claim
#print axioms FlashVerify.Lane.Layers.K5C.ElemW.soundness
#print axioms FlashVerify.Lane.Layers.K5C.ElemW.completeness
#print axioms FlashVerify.Lane.Layers.K5C.eval_t3
#print axioms FlashVerify.Lane.Layers.K5C.eval_shiftZ
#print axioms FlashVerify.Lane.Layers.K5C.Rnd3.soundness
#print axioms FlashVerify.Lane.Layers.K5C.Rnd3.completeness
#print axioms FlashVerify.Lane.Layers.K5C.toE_momP
#print axioms FlashVerify.Lane.Layers.K5C.claim_eq
#print axioms FlashVerify.Lane.Layers.K5C.segment_of_spec
#print axioms FlashVerify.Lane.Layers.K5C.stepSoundness
#print axioms FlashVerify.Lane.Layers.K5C.stepCompleteness
#print axioms FlashVerify.Lane.Layers.K5C.step_ok
#print axioms FlashVerify.Lane.Layers.K5C.step_guar
#print axioms FlashVerify.Lane.Layers.K5C.stepN
#print axioms FlashVerify.Lane.Layers.K5C.gChans
#print axioms FlashVerify.Lane.Layers.K5C.rowR_guar
#print axioms FlashVerify.Lane.Layers.K5C.fresh
#print axioms FlashVerify.Lane.Layers.K5C.ensemble_soundness
#print axioms FlashVerify.Lane.Layers.K5C.ensemble_indep
#print axioms FlashVerify.Lane.Layers.K5C.ensemble_soundness'
#print axioms FlashVerify.Lane.Layers.K5C.Export.exported_soundness
#print axioms FlashVerify.Lane.Layers.K4C.k4Cut_size
#print axioms FlashVerify.Lane.Layers.K4C.canonE_polyAt
#print axioms FlashVerify.Lane.Layers.K4C.eOfExt_zero
#print axioms FlashVerify.Lane.Layers.K4C.shiftZ_toList
#print axioms FlashVerify.Lane.Layers.K4C.headD_map
#print axioms FlashVerify.Lane.Layers.K4C.wOf_d
#print axioms FlashVerify.Lane.Layers.K4C.wOf_fixedInv
#print axioms FlashVerify.Lane.Layers.K4C.weightT_wOf
#print axioms FlashVerify.Lane.Layers.K4C.fit_wOf
#print axioms FlashVerify.Lane.Layers.K4C.elems3_length
#print axioms FlashVerify.Lane.Layers.K4C.runFrom_claim
#print axioms FlashVerify.Lane.Layers.K4C.ElemW.soundness
#print axioms FlashVerify.Lane.Layers.K4C.ElemW.completeness
#print axioms FlashVerify.Lane.Layers.K4C.ElemW.ofTriple_eq
#print axioms FlashVerify.Lane.Layers.K4C.fx_le
#print axioms FlashVerify.Lane.Layers.K4C.wOf_fixed
#print axioms FlashVerify.Lane.Layers.K4C.vec6_toList
#print axioms FlashVerify.Lane.Layers.K4C.vec2_toList
#print axioms FlashVerify.Lane.Layers.K4C.vec1_toList
#print axioms FlashVerify.Lane.Layers.K4C.elems3_six
#print axioms FlashVerify.Lane.Layers.K4C.toE_one3
#print axioms FlashVerify.Lane.Layers.K4C.toE_two3
#print axioms FlashVerify.Lane.Layers.K4C.toE_momOf
#print axioms FlashVerify.Lane.Layers.K4C.eval_w3
#print axioms FlashVerify.Lane.Layers.K4C.eval_momOf
#print axioms FlashVerify.Lane.Layers.K4C.eval_sent
#print axioms FlashVerify.Lane.Layers.K4C.eval_shiftZ
#print axioms FlashVerify.Lane.Layers.K4C.Rnd2.soundness
#print axioms FlashVerify.Lane.Layers.K4C.Rnd2.completeness
#print axioms FlashVerify.Lane.Layers.K4C.ofTriple_w3
#print axioms FlashVerify.Lane.Layers.K4C.claim_eq
#print axioms FlashVerify.Lane.Layers.K4C.pos1
#print axioms FlashVerify.Lane.Layers.K4C.drawn_elems
#print axioms FlashVerify.Lane.Layers.K4C.rOf_val
#print axioms FlashVerify.Lane.Layers.K4C.segment_of_spec
#print axioms FlashVerify.Lane.Layers.K4C.stepSoundness
#print axioms FlashVerify.Lane.Layers.K4C.stepCompleteness
#print axioms FlashVerify.Lane.Layers.K4C.step_ok
#print axioms FlashVerify.Lane.Layers.K4C.round_ne
#print axioms FlashVerify.Lane.Layers.K4C.round_ne_of
#print axioms FlashVerify.Lane.Layers.K4C.hd_ne
#print axioms FlashVerify.Lane.Layers.K4C.rname_ok
#print axioms FlashVerify.Lane.Layers.K4C.step_guar
#print axioms FlashVerify.Lane.Layers.K4C.step_req
#print axioms FlashVerify.Lane.Layers.K4C.stepN
#print axioms FlashVerify.Lane.Layers.K4C.hsb
#print axioms FlashVerify.Lane.Layers.K4C.kind
#print axioms FlashVerify.Lane.Layers.K4C.size_ne
#print axioms FlashVerify.Lane.Layers.K4C.size2
#print axioms FlashVerify.Lane.Layers.K4C.sizeL
#print axioms FlashVerify.Lane.Layers.K4C.gChans
#print axioms FlashVerify.Lane.Layers.K4C.gadget_names
#print axioms FlashVerify.Lane.Layers.K4C.hK'
#print axioms FlashVerify.Lane.Layers.K4C.hle
#print axioms FlashVerify.Lane.Layers.K4C.rowR_guar
#print axioms FlashVerify.Lane.Layers.K4C.rcR_fresh
#print axioms FlashVerify.Lane.Layers.K4C.fresh
#print axioms FlashVerify.Lane.Layers.K4C.notFin
#print axioms FlashVerify.Lane.Layers.K4C.gFin
#print axioms FlashVerify.Lane.Layers.K4C.tables_eq
#print axioms FlashVerify.Lane.Layers.K4C.ensemble_soundness
#print axioms FlashVerify.Lane.Layers.K4C.ensemble_indep
#print axioms FlashVerify.Lane.Layers.K4C.chunkSoundR
#print axioms FlashVerify.Lane.Layers.K4C.Export.exported_soundness

/-! MS-1: multi-shape chunk kinds (`Pilot/ChunkVmM.lean`) and the two-shape example. -/
#print axioms FlashVerify.Pilot.ChunkVmM.planL_readback
#print axioms FlashVerify.Pilot.ChunkVmM.planReadBack
#print axioms FlashVerify.Pilot.ChunkVmM.slice_get
#print axioms FlashVerify.Pilot.ChunkVmM.tableCirc_sound
#print axioms FlashVerify.Pilot.ChunkVmM.tableCheck
#print axioms FlashVerify.Pilot.ChunkVmM.tableAt_slice
#print axioms FlashVerify.Pilot.ChunkVmM.planL_contains
#print axioms FlashVerify.Pilot.ChunkVmM.progOf_succ
#print axioms FlashVerify.Pilot.ChunkVmM.progOf_mono
#print axioms FlashVerify.Pilot.ChunkVmM.reachR_step
#print axioms FlashVerify.Pilot.ChunkVmM.stepOK_of_posDuty
#print axioms FlashVerify.Pilot.ChunkVmM.posDuty_of_stepOK
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.plain
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.prog
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.progStd
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.mkPub
#print axioms FlashVerify.Pilot.ChunkVmM.pubGuar_state
#print axioms FlashVerify.Pilot.ChunkVmM.pubGuar_lin
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind_verifier
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind_chain
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind_G
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.mid
#print axioms FlashVerify.Pilot.ChunkVmM.ofPubKind
#print axioms FlashVerify.Pilot.ChunkVmM.ofPubKind_names
#print axioms FlashVerify.Pilot.ChunkVmM.ofPubKind_verifier
#print axioms FlashVerify.Pilot.ChunkVmM.ofPubKind_chain
#print axioms FlashVerify.Pilot.ChunkVmM.chunkSpecR_mid
#print axioms FlashVerify.Pilot.ChunkVmM.rowSound
#print axioms FlashVerify.Pilot.ChunkVmM.rowComplete
#print axioms FlashVerify.Pilot.ChunkVmM.stepCompM_ok
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.vm
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.vm_assumptions
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.soundness
#print axioms FlashVerify.Pilot.ChunkVmM.vmStmt
#print axioms FlashVerify.Pilot.ChunkVmM.liftKX_N
#print axioms FlashVerify.Pilot.ChunkVmM.ofKind
#print axioms FlashVerify.Pilot.ChunkVmM.ofKind_verifier
#print axioms FlashVerify.Pilot.ChunkVmMEx.duty0
#print axioms FlashVerify.Pilot.ChunkVmMEx.duty1
#print axioms FlashVerify.Pilot.ChunkVmMEx.kind
#print axioms FlashVerify.Pilot.ChunkVmMEx.ensemble_soundness
#print axioms FlashVerify.Pilot.ChunkVmMEx.demo_total
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.pubKind
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.mkind
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.mkind_verifier
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.mkind_chain
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.mkind_soundness
#print axioms FlashVerify.Lane.Layers.HA.LogWrite.soundness
#print axioms FlashVerify.Lane.Layers.HA.LogWrite.completeness
#print axioms FlashVerify.Lane.Layers.HA.LogWrite
#print axioms FlashVerify.Lane.Layers.HA.LogWriteTail.soundness
#print axioms FlashVerify.Lane.Layers.HA.LogWriteTail.completeness
#print axioms FlashVerify.Lane.Layers.HA.LogWriteTail
#print axioms FlashVerify.Lane.Layers.HA.view_append
#print axioms FlashVerify.Lane.Layers.HA.evF_enc
#print axioms FlashVerify.Lane.Layers.HA.writesOf_enc
#print axioms FlashVerify.Lane.Layers.HA.spec_chain
#print axioms FlashVerify.Lane.Layers.HA.soundness
#print axioms FlashVerify.Lane.Layers.HA.completeness
#print axioms FlashVerify.Lane.Layers.HA.PullN
#print axioms FlashVerify.Lane.Layers.HA.Begin
#print axioms FlashVerify.Lane.Layers.HA.begin_tie
#print axioms FlashVerify.Lane.Layers.HA.begin_localLength
#print axioms FlashVerify.Lane.Layers.HA.plain_soundness
#print axioms FlashVerify.Lane.Layers.HA.plain_completeness
#print axioms FlashVerify.Lane.Layers.HA.Plain
#print axioms FlashVerify.Lane.Layers.HA.plain_tie
#print axioms FlashVerify.Lane.Layers.HA.end_soundness
#print axioms FlashVerify.Lane.Layers.HA.end_completeness
#print axioms FlashVerify.Lane.Layers.HA.EndRound
#print axioms FlashVerify.Lane.Layers.HA.endRound_tie
#print axioms FlashVerify.Lane.Layers.HA.endRound_tie_ms
#print axioms FlashVerify.Lane.Layers.HA.gl_val
#print axioms FlashVerify.Lane.Layers.HA.tw_complete
#print axioms FlashVerify.Lane.Layers.HA.tw_round
#print axioms FlashVerify.Lane.Layers.HA.tw_after
#print axioms FlashVerify.Lane.Layers.HA.powersFrom_eq
#print axioms FlashVerify.Lane.Layers.HA.tw_powersFrom
#print axioms FlashVerify.Lane.Layers.HA.tw_modelPowers
#print axioms FlashVerify.Lane.Layers.HA.modelPowers_size
#print axioms FlashVerify.Lane.Layers.HA.tw_hidingAt
#print axioms FlashVerify.Lane.Layers.HA.form_soundness
#print axioms FlashVerify.Lane.Layers.HA.form_completeness
#print axioms FlashVerify.Lane.Layers.HA.FormValue
#print axioms FlashVerify.Lane.Layers.HA.publicPart_eq
#print axioms FlashVerify.Lane.Layers.HA.formValue_tie
#print axioms FlashVerify.Lane.Layers.HA.batched_slots
#print axioms FlashVerify.Lane.Layers.HA.batched_const
#print axioms FlashVerify.Lane.Layers.HA.batched_value
#print axioms FlashVerify.Lane.Layers.HA.CounterAt
#print axioms FlashVerify.Lane.Layers.HA.next_val
#print axioms FlashVerify.Lane.Layers.HA.freeIn_next
#print axioms FlashVerify.Lane.Layers.HA.freeIn_runW
#print axioms FlashVerify.Lane.Layers.HA.take_eq
#print axioms FlashVerify.Lane.Layers.HA.MulAssert
#print axioms FlashVerify.Lane.Layers.HA.pow_soundness
#print axioms FlashVerify.Lane.Layers.HA.pow_completeness
#print axioms FlashVerify.Lane.Layers.HA.Powers
#print axioms FlashVerify.Lane.Layers.HA.powers_tie
#print axioms FlashVerify.Lane.Layers.HA.batch_tie
#print axioms FlashVerify.Lane.Layers.HA.LogStep.soundness
#print axioms FlashVerify.Lane.Layers.HA.LogStep.completeness
#print axioms FlashVerify.Lane.Layers.HA.LogStep
#print axioms FlashVerify.Lane.Layers.HA.evH_enc
#print axioms FlashVerify.Lane.Layers.HA.step_enc
#print axioms FlashVerify.Lane.Layers.HA.step_readback
#print axioms FlashVerify.Lane.Layers.HA.heardOf_fields
#print axioms FlashVerify.Lane.Layers.HA.laid_fields
#print axioms FlashVerify.Lane.Layers.HA.K5Use.opsOf_length
#print axioms FlashVerify.Lane.Layers.HA.K5Use.moves_eq
#print axioms FlashVerify.Lane.Layers.HA.K5Use.moves_ownC
#print axioms FlashVerify.Lane.Layers.HA.K5Use.opsOf_ownC_length
#print axioms FlashVerify.Lane.Layers.HA.K5Use.tail_lt
#print axioms FlashVerify.Lane.Layers.HA.Geo
#print axioms FlashVerify.Lane.Layers.HA.geo_soundness
#print axioms FlashVerify.Lane.Layers.HA.geo_completeness
#print axioms FlashVerify.Lane.Layers.HA.WalkVar
#print axioms FlashVerify.Lane.Layers.HA.walk_soundness
#print axioms FlashVerify.Lane.Layers.HA.walk_completeness
#print axioms FlashVerify.Lane.Layers.HA.tw_powersFrom_map
#print axioms FlashVerify.Lane.Layers.HA.tw_psiAt
#print axioms FlashVerify.Lane.Layers.HA.tw_hidingAt_walk
#print axioms FlashVerify.Lane.Layers.HA.walkM_points
#print axioms FlashVerify.Lane.Layers.HA.unit_tie
#print axioms FlashVerify.Lane.Layers.HA.unitVar_tie
#print axioms FlashVerify.Lane.Layers.HA.walkVar_tie
#print axioms FlashVerify.Lane.Layers.HA.last_tie
#print axioms FlashVerify.Lane.Layers.HA.slotsOf_tw
#print axioms FlashVerify.Lane.Layers.HA.rowForm_tw
#print axioms FlashVerify.Lane.Layers.HA.row_recipe
#print axioms FlashVerify.Lane.Layers.HA.row_soundness
#print axioms FlashVerify.Lane.Layers.HA.row_completeness
#print axioms FlashVerify.Lane.Layers.HA.RowConst
#print axioms FlashVerify.Lane.Layers.HA.rowConst_tie
#print axioms FlashVerify.Lane.Layers.HA.stepDown_point
#print axioms FlashVerify.Lane.Layers.HA.stepDown_form
#print axioms FlashVerify.Lane.Layers.HA.stepDown_publicPart
#print axioms FlashVerify.Lane.Layers.HA.stepDown_tie
#print axioms FlashVerify.Lane.Layers.HA.EqTab
#print axioms FlashVerify.Lane.Layers.HA.eqW_congr'
#print axioms FlashVerify.Lane.Layers.HA.eqTab_tie
#print axioms FlashVerify.Lane.Layers.HA.eqTab_draws_tie
#print axioms FlashVerify.Lane.Layers.HA.endAB_tw
#print axioms FlashVerify.Lane.Layers.HA.endSq_tw
#print axioms FlashVerify.Lane.Layers.HA.tieEnd_tw
#print axioms FlashVerify.Lane.Layers.HA.endBits_tw
#print axioms FlashVerify.Lane.Layers.HA.mul3_soundness
#print axioms FlashVerify.Lane.Layers.HA.mul3_completeness
#print axioms FlashVerify.Lane.Layers.HA.Mul3
#print axioms FlashVerify.Lane.Layers.HA.tie_soundness
#print axioms FlashVerify.Lane.Layers.HA.tie_completeness
#print axioms FlashVerify.Lane.Layers.HA.EndTie
#print axioms FlashVerify.Lane.Layers.HA.bits_soundness
#print axioms FlashVerify.Lane.Layers.HA.bits_completeness
#print axioms FlashVerify.Lane.Layers.HA.EndBits
#print axioms FlashVerify.Lane.Layers.HA.mul_end_tie
#print axioms FlashVerify.Lane.Layers.HA.sq_end_tie
#print axioms FlashVerify.Lane.Layers.HA.endTie_tie
#print axioms FlashVerify.Lane.Layers.HA.endBits_tie
#print axioms FlashVerify.Lane.Layers.HA.drawNZ_ne
#print axioms FlashVerify.Lane.Layers.HA.times_spec
#print axioms FlashVerify.Lane.Layers.HA.drawRound_elems
#print axioms FlashVerify.Lane.Layers.HA.toE_ne_of_words
#print axioms FlashVerify.Lane.Layers.HA.isZeroE_ofTriple
#print axioms FlashVerify.Lane.Layers.HA.nz_of_roundOK
#print axioms FlashVerify.Lane.Layers.HA.beta_ne_zero
#print axioms FlashVerify.Lane.Layers.HA.nzInv_soundness
#print axioms FlashVerify.Lane.Layers.HA.NzInv
#print axioms FlashVerify.Lane.Layers.HA.nzInv_gsoundness
#print axioms FlashVerify.Lane.Layers.HA.nzInv_gcompleteness
#print axioms FlashVerify.Lane.Layers.HA.isZeroE_of_tw
#print axioms FlashVerify.Lane.Layers.HA.inv_tie
#print axioms FlashVerify.Lane.Layers.HA.scale_soundness
#print axioms FlashVerify.Lane.Layers.HA.scale_completeness
#print axioms FlashVerify.Lane.Layers.HA.ScaleBy
#print axioms FlashVerify.Lane.Layers.HA.scale_tw
#print axioms FlashVerify.Lane.Layers.HA.kt_tie
#print axioms FlashVerify.Lane.Layers.K4L.run_vrun
#print axioms FlashVerify.Lane.Layers.K4L.vrun_views
#print axioms FlashVerify.Lane.Layers.K4L.fitsAll_views
#print axioms FlashVerify.Lane.Layers.K4L.plain_views
#print axioms FlashVerify.Lane.Layers.K4L.tapeOf_views
#print axioms FlashVerify.Lane.Layers.K4L.coin_views
#print axioms FlashVerify.Lane.Layers.K4L.decide_of_run
#print axioms FlashVerify.Lane.Layers.K4L.coinB_views
#print axioms FlashVerify.Lane.Layers.K4.PlanB
#print axioms FlashVerify.Lane.Layers.K4.planB_tokv
#print axioms FlashVerify.Lane.Layers.K4.planB_of
#print axioms FlashVerify.Lane.Layers.K4.planB_parts
#print axioms FlashVerify.Lane.Layers.K4.mergedB
#print axioms FlashVerify.Lane.Layers.K4.FromK3Look
#print axioms FlashVerify.Lane.Layers.K4.FromK3Merged
#print axioms FlashVerify.Lane.Layers.K4.merged_all
#print axioms FlashVerify.Lane.Layers.K4.hear_returns_checked
#print axioms FlashVerify.Lane.Layers.K4.rowsTerms_cons
#print axioms FlashVerify.Lane.Layers.K4.slotsNorms_le
#print axioms FlashVerify.Lane.Layers.K4.coinB_of_hear
#print axioms FlashVerify.Lane.Layers.K4.hear_iff
#print axioms FlashVerify.Lane.Layers.K4.decide_iff_checks
#print axioms FlashVerify.Lane.Layers.K4L.rounds_zero
#print axioms FlashVerify.Lane.Layers.K4L.kcOf_zero
#print axioms FlashVerify.Lane.Layers.K4L.stored_closed
#print axioms FlashVerify.Lane.Layers.K4L.stored_shapes
#print axioms FlashVerify.Lane.Layers.K4L.stored_length
#print axioms FlashVerify.Lane.Layers.K4L.shape_at
#print axioms FlashVerify.Lane.Layers.K4L.drawRound_congr
#print axioms FlashVerify.Lane.Layers.K4L.kOf_congr
#print axioms FlashVerify.Lane.Layers.K4L.isZeroE_false
#print axioms FlashVerify.Lane.Layers.K4L.plainStep
#print axioms FlashVerify.Lane.Layers.K4L.coinStep
#print axioms FlashVerify.Lane.Layers.K4L.seg_core
#print axioms FlashVerify.Lane.Layers.K4L.duty_core
#print axioms FlashVerify.Lane.Layers.K4L.plainDuty
#print axioms FlashVerify.Lane.Layers.K4L.coinDuty
#print axioms FlashVerify.Lane.Layers.K4L.stepF_duty
#print axioms FlashVerify.Lane.Layers.K4L.kind
#print axioms FlashVerify.Lane.Layers.K4L.addRs
#print axioms FlashVerify.Lane.Layers.K4L.addRs_lists
#print axioms FlashVerify.Lane.Layers.K4L.ensemble
#print axioms FlashVerify.Lane.Layers.K4L.ensemble_soundness
#print axioms FlashVerify.Lane.Layers.K4L.addR_ensemble
#print axioms FlashVerify.Lane.Layers.K4L.addRs_ensemble
#print axioms FlashVerify.Lane.Layers.K4L.ensemble_indep
#print axioms FlashVerify.Lane.Layers.K4L.ensemble_soundness'
#print axioms FlashVerify.Lane.Layers.K4L.kc_stored
#print axioms FlashVerify.Lane.Layers.K4L.decide_of_chunk
#print axioms FlashVerify.Lane.Layers.K4L.part_laid
#print axioms FlashVerify.Lane.Layers.K4L.front_fact_laid
#print axioms FlashVerify.Lane.Layers.K4L.back_fact_laid
#print axioms FlashVerify.Lane.Layers.K4L.after_fact_laid
#print axioms FlashVerify.Lane.Layers.K4L.Export.exported_soundness
#print axioms FlashVerify.Lane.Layers.K4L.stored_of_B
#print axioms FlashVerify.Lane.Layers.K4L.closedStored
#print axioms FlashVerify.Lane.Layers.K4L.freeStored
#print axioms FlashVerify.Lane.Layers.K4L.storedS
#print axioms FlashVerify.Lane.Layers.K4L.planS
#print axioms FlashVerify.Lane.Layers.K4L.lightS
#print axioms FlashVerify.Lane.Layers.K4L.laidKeysS
#print axioms FlashVerify.Lane.Layers.K4L.joinBS
#print axioms FlashVerify.Lane.Layers.K4L.pansBS
#print axioms FlashVerify.Lane.Layers.K4L.claimsBS
#print axioms FlashVerify.Lane.Layers.K4L.planBS
#print axioms FlashVerify.Lane.Layers.K4L.g_stored
#print axioms FlashVerify.Lane.Layers.K4L.planB_stored
#print axioms FlashVerify.Lane.Layers.K4L.stored_stored
#print axioms FlashVerify.Lane.Layers.K4L.atStored_exists
#print axioms FlashVerify.Lane.Layers.K4L.atStored_some
#print axioms FlashVerify.Lane.Layers.K4L.decide_of_chunk_stored

-- K5-C group step (K5Group*)
#print axioms FlashVerify.Lane.Layers.K5G.drawRound_rename
#print axioms FlashVerify.Lane.Layers.K5G.cells_mod
#print axioms FlashVerify.Lane.Layers.K5G.gCompact_inj
#print axioms FlashVerify.Lane.Layers.K5G.runFrom_hrun
#print axioms FlashVerify.Lane.Layers.K5G.hear_of_hrun
#print axioms FlashVerify.Lane.Layers.K5G.group_hear
#print axioms FlashVerify.Lane.Layers.K5G.entries_shape
#print axioms FlashVerify.Lane.Layers.K5G.hrun_of_hear
#print axioms FlashVerify.Lane.Layers.K5G.hear_iff_hrun
#print axioms FlashVerify.Lane.Layers.K5G.group_of_hear
#print axioms FlashVerify.Lane.Layers.K5G.group_iff
#print axioms FlashVerify.Lane.Layers.K5G.decide_iff_hrun
#print axioms FlashVerify.Lane.Layers.K5G.group_decide
#print axioms FlashVerify.Lane.Layers.K5G.blockStep_of_hrun
-- K5GroupStored (15 Nov): D7 cited at the stored files; the three tops above moved there, restated
#print axioms FlashVerify.Lane.Layers.K5.own_stored
-- K5SeatStored (15 Nov, ruling 145): D8 closed at the stored files (seat_stored) and wired (seated_stored).
-- Shape-3 rule: the closer, each lemma it calls, and the upstream lemmas they call, printed separately.
#print axioms FlashVerify.Lane.Layers.K5.seat_stored
#print axioms FlashVerify.Lane.Layers.K5G.blockStep_some_iff
#print axioms FlashVerify.Lane.Layers.K5G.blockStep_congr
#print axioms FlashVerify.Lane.Layers.K5G.k5AtN_decide
#print axioms FlashVerify.Lane.Layers.K5G.k5AtN_rounds
#print axioms FlashVerify.Lane.Layers.K5G.seated_decide
#print axioms FlashVerify.Lane.Layers.K5G.blockStep_seated
#print axioms FlashVerify.Lane.Layers.K5G.laid_guards
#print axioms FlashVerify.Lane.Layers.K5G.seated_stored
#print axioms FlashVerify.Front.proofPlanOk
#print axioms VerifierAndGoals.filesRead
#print axioms IM.seat_open
#print axioms IM.Open.publicO
#print axioms IM.k5_of
#print axioms IM.k5_yes
#print axioms IM.alone_rounds
#print axioms FlashVerify.Lane.Layers.K5G.rel_step
#print axioms FlashVerify.Lane.Layers.K5G.elems_eq
#print axioms FlashVerify.Lane.Layers.K5G.chain_of_round
#print axioms FlashVerify.Lane.Layers.K5G.rSoundness
#print axioms FlashVerify.Lane.Layers.K5G.rCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.rDuty
#print axioms FlashVerify.Lane.Layers.K5G.vSoundness
#print axioms FlashVerify.Lane.Layers.K5G.vCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.vDuty
#print axioms FlashVerify.Lane.Layers.K5G.bSoundness
#print axioms FlashVerify.Lane.Layers.K5G.bCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.bDuty
#print axioms FlashVerify.Lane.Layers.K5G.gSoundness
#print axioms FlashVerify.Lane.Layers.K5G.gCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.gDuty
#print axioms FlashVerify.Lane.Layers.K5G.kSoundness
#print axioms FlashVerify.Lane.Layers.K5G.kCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.kDuty
#print axioms FlashVerify.Lane.Layers.K5G.jSoundness
#print axioms FlashVerify.Lane.Layers.K5G.jCompleteness
#print axioms FlashVerify.Lane.Layers.K5G.jDuty
#print axioms FlashVerify.Lane.Layers.K5G.stepS
#print axioms FlashVerify.Lane.Layers.K5G.addAux_finished
#print axioms FlashVerify.Lane.Layers.K5G.ensemble_soundness
#print axioms FlashVerify.Lane.Layers.K5G.ensemble_indep
#print axioms FlashVerify.Lane.Layers.K5G.ensemble_soundness'
#print axioms FlashVerify.Lane.Layers.K5G.planFrom_bd
#print axioms FlashVerify.Lane.Layers.K5G.hA_of
#print axioms FlashVerify.Lane.Layers.K5G.ensemble_soundness_stored
#print axioms FlashVerify.Lane.Layers.K5G.Export.exported_soundness

-- Lane/Layers/K4Skel
#print axioms FlashVerify.Lane.Layers.K4Skel.walk_len
#print axioms FlashVerify.Lane.Layers.K4Skel.ownClaim_open
#print axioms FlashVerify.Lane.Layers.K4Skel.sizedB_of
#print axioms FlashVerify.Lane.Layers.K4Skel.openB_of_open
#print axioms FlashVerify.Lane.Layers.K4Skel.openB_of_ownClaim
#print axioms FlashVerify.Lane.Layers.K4Skel.shownB_of
#print axioms FlashVerify.Lane.Layers.K4Skel.optRel_of_left
#print axioms FlashVerify.Lane.Layers.K4Skel.mapM_some_mem
#print axioms FlashVerify.Lane.Layers.K4Skel.frontG_of_forms
#print axioms FlashVerify.Lane.Layers.K4Skel.frontOf_eq
#print axioms FlashVerify.Lane.Layers.K4Skel.part_lay
#print axioms FlashVerify.Lane.Layers.K4Skel.frontRun_own
#print axioms FlashVerify.Lane.Layers.K4Skel.frontRun_strong
#print axioms FlashVerify.Lane.Layers.K4Skel.k4front_skelLawP
#print axioms FlashVerify.Lane.Layers.K4Skel.k4front_pres

-- Lane/Layers/K4SkelK3
#print axioms FlashVerify.Lane.Layers.K4SkelK3.own?_putFork
#print axioms FlashVerify.Lane.Layers.K4SkelK3.planEnv_putFork
#print axioms FlashVerify.Lane.Layers.K4SkelK3.seatOf_mark
#print axioms FlashVerify.Lane.Layers.K4SkelK3.objectsRun_planEnv_of_mark
#print axioms FlashVerify.Lane.Layers.K4SkelK3.objectsRun_planEnv
#print axioms FlashVerify.Lane.Layers.K4SkelK3.objectsRun_ofForm_planEnv
#print axioms FlashVerify.Lane.Layers.K4SkelK3.guestsRun_same
#print axioms FlashVerify.Lane.Layers.K4SkelK3.guestsRun_planEnv

/-! Added: previously unaudited theorems. -/
#print axioms FlashVerify.Lane.Layers.K5G.eval_elemAt
#print axioms FlashVerify.Lane.Layers.K5G.eval_firstL
#print axioms FlashVerify.Lane.Layers.K5G.eval_mapFinRange_get
#print axioms FlashVerify.Lane.Layers.K5G.eval_tOf
#print axioms FlashVerify.Lane.Layers.K5G.eval_tsOf
#print axioms FlashVerify.Lane.Layers.K5G.map_v2
#print axioms FlashVerify.Lane.Layers.K5G.bL_lt
#print axioms FlashVerify.Lane.Layers.K5G.begS_eq
#print axioms FlashVerify.Lane.Layers.K5G.begT_eq
#print axioms FlashVerify.Lane.Layers.K5G.chain_of_round'
#print axioms FlashVerify.Lane.Layers.K5G.firstL_map
#print axioms FlashVerify.Lane.Layers.K5G.hstep_beg
#print axioms FlashVerify.Lane.Layers.K5G.slotT_eq
#print axioms FlashVerify.Lane.Layers.K5G.toE_one1
#print axioms FlashVerify.Lane.Layers.K5G.chal2_enc
#print axioms FlashVerify.Lane.Layers.K5G.form_sum
#print axioms FlashVerify.Lane.Layers.K5G.hstep_bat
#print axioms FlashVerify.Lane.Layers.K5G.hstep_pt
#print axioms FlashVerify.Lane.Layers.K5G.msg0
#print axioms FlashVerify.Lane.Layers.K5G.padEv_10
#print axioms FlashVerify.Lane.Layers.K5G.padEv_150
#print axioms FlashVerify.Lane.Layers.K5G.padEv_170
#print axioms FlashVerify.Lane.Layers.K5G.auxG_ch_names
#print axioms FlashVerify.Lane.Layers.K5G.auxG_comp_names
#print axioms FlashVerify.Lane.Layers.K5G.auxNames_nodup
#print axioms FlashVerify.Lane.Layers.K5G.aux_fresh
#print axioms FlashVerify.Lane.Layers.K5G.baseG1_channels
#print axioms FlashVerify.Lane.Layers.K5G.baseG1_finished
#print axioms FlashVerify.Lane.Layers.K5G.baseNames
#print axioms FlashVerify.Lane.Layers.K5G.baseTNames
#print axioms FlashVerify.Lane.Layers.K5G.chipsG1
#print axioms FlashVerify.Lane.Layers.K5G.fin_of_aux
#print axioms FlashVerify.Lane.Layers.K5G.fin_of_base
#print axioms FlashVerify.Lane.Layers.K5G.freshG
#print axioms FlashVerify.Lane.Layers.K5G.gadG_fin
#print axioms FlashVerify.Lane.Layers.K5G.k_ok
#print axioms FlashVerify.Lane.Layers.K5G.logCh_mem
#print axioms FlashVerify.Lane.Layers.K5G.nW_ok
#print axioms FlashVerify.Lane.Layers.K5G.namesG
#print axioms FlashVerify.Lane.Layers.K5G.notFinG
#print axioms FlashVerify.Lane.Layers.K5G.nothing_ok
#print axioms FlashVerify.Lane.Layers.K5G.nz_ok
#print axioms FlashVerify.Lane.Layers.K5G.tables_guarG
#print axioms FlashVerify.Lane.Layers.K5G.tables_reqG
#print axioms FlashVerify.Lane.Layers.K5G.ver_guarG
#print axioms FlashVerify.Lane.Layers.K5G.ver_reqG
#print axioms FlashVerify.Lane.Layers.K5G.vm_name
#print axioms FlashVerify.Lane.Layers.K5G.work_ok
#print axioms FlashVerify.Lane.Layers.K5G.bStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.gStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.jStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.kStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.lt_guar
#print axioms FlashVerify.Lane.Layers.K5G.madd_nil
#print axioms FlashVerify.Lane.Layers.K5G.rStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.rf_guar
#print axioms FlashVerify.Lane.Layers.K5G.vStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.chainStep_eq
#print axioms FlashVerify.Lane.Layers.K5G.crun_of_runFrom
#print axioms FlashVerify.Lane.Layers.K5G.decide_of_hrun
#print axioms FlashVerify.Lane.Layers.K5G.drop_planG
#print axioms FlashVerify.Lane.Layers.K5G.fits_of_hear
#print axioms FlashVerify.Lane.Layers.K5G.hrun_noDigest
#print axioms FlashVerify.Lane.Layers.K5G.hrun_of_fits
#print axioms FlashVerify.Lane.Layers.K5G.hrun_some
#print axioms FlashVerify.Lane.Layers.K5G.hstepV_some
#print axioms FlashVerify.Lane.Layers.K5G.hstepV_view
#print axioms FlashVerify.Lane.Layers.K5G.hstep_some
#print axioms FlashVerify.Lane.Layers.K5G.planFrom_codes
#print axioms FlashVerify.Lane.Layers.K5G.planG_shape
#print axioms FlashVerify.Lane.Layers.K5G.runFrom_of_crun
#print axioms FlashVerify.Lane.Layers.K5G.gNeZ
#print axioms FlashVerify.Lane.Layers.K5G.gadG_chans
#print axioms FlashVerify.Lane.Layers.K5G.gadG_names
#print axioms FlashVerify.Lane.Layers.K5G.h0G
#print axioms FlashVerify.Lane.Layers.K5G.hnG
#print axioms FlashVerify.Lane.Layers.K5G.hsbG
#print axioms FlashVerify.Lane.Layers.K5G.logChK_eq
#print axioms FlashVerify.Lane.Layers.K5G.name_logL
#print axioms FlashVerify.Lane.Layers.K5G.name_round
#print axioms FlashVerify.Lane.Layers.K5G.pBig
#print axioms FlashVerify.Lane.Layers.K5G.pBig2
#print axioms FlashVerify.Lane.Layers.K5G.planL_ch
#print axioms FlashVerify.Lane.Layers.K5G.start_vac
#print axioms FlashVerify.Lane.Layers.K5G.stepK_guar
#print axioms FlashVerify.Lane.Layers.K5G.stepK_names
#print axioms FlashVerify.Lane.Layers.K5G.stepK_req
#print axioms FlashVerify.Lane.Layers.K5G.canon_foldl
#print axioms FlashVerify.Lane.Layers.K5G.canon_pubT_batched
#print axioms FlashVerify.Lane.Layers.K5G.eval_termsV
#print axioms FlashVerify.Lane.Layers.K5G.tw_pubT_batched
#print axioms FlashVerify.Lane.Layers.ForkSized.slots_sized'
#print axioms FlashVerify.Lane.Layers.ForkSized.emptySlots_sized
#print axioms FlashVerify.Lane.Layers.K5.fill_shape_stored
#print axioms FlashVerify.Lane.Layers.K5.AttAt.stored
#print axioms FlashVerify.Lane.Layers.K5.AttAt.ofLines
#print axioms FlashVerify.Lane.Layers.K5.A_stored
#print axioms FlashVerify.Lane.Layers.K5.k5AtN_stored

-- HA-1 Sum composite (lead ruling 181, shape A): `HA/SumOps.lean`
#print axioms FlashVerify.Lane.Layers.HA.SumOps.begS_claim
#print axioms FlashVerify.Lane.Layers.HA.SumOps.begS_beta
#print axioms FlashVerify.Lane.Layers.HA.SumOps.begS_tp
#print axioms FlashVerify.Lane.Layers.HA.SumOps.begS_ev
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepP_claim
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepP_beta
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepP_tp
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepP_ev
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepY_claim
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepY_beta
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepY_tp
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepY_ev
#print axioms FlashVerify.Lane.Layers.HA.SumOps.valS_claim
#print axioms FlashVerify.Lane.Layers.HA.SumOps.valS_beta
#print axioms FlashVerify.Lane.Layers.HA.SumOps.valS_tp
#print axioms FlashVerify.Lane.Layers.HA.SumOps.valS_ev
#print axioms FlashVerify.Lane.Layers.HA.SumOps.srun_cons
#print axioms FlashVerify.Lane.Layers.HA.SumOps.srun_nil
#print axioms FlashVerify.Lane.Layers.HA.SumOps.srun_append
#print axioms FlashVerify.Lane.Layers.HA.SumOps.drawn_len
#print axioms FlashVerify.Lane.Layers.HA.SumOps.roundOf_of
#print axioms FlashVerify.Lane.Layers.HA.SumOps.sstepV_inv
#print axioms FlashVerify.Lane.Layers.HA.SumOps.inv_beg
#print axioms FlashVerify.Lane.Layers.HA.SumOps.inv_rnd
#print axioms FlashVerify.Lane.Layers.HA.SumOps.inv_yr
#print axioms FlashVerify.Lane.Layers.HA.SumOps.inv_val
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_nil
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_nil'
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_cons
#print axioms FlashVerify.Lane.Layers.HA.SumOps.after_nil
#print axioms FlashVerify.Lane.Layers.HA.SumOps.after_nil'
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsR_nil
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsR_nil'
#print axioms FlashVerify.Lane.Layers.HA.SumOps.ptVars_cons
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_claim
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_beta
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_tp
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_ev
#print axioms FlashVerify.Lane.Layers.HA.SumOps.runP_fields
#print axioms FlashVerify.Lane.Layers.HA.SumOps.srun_vars
#print axioms FlashVerify.Lane.Layers.HA.SumOps.varRounds_app
#print axioms FlashVerify.Lane.Layers.HA.SumOps.varRounds_len
#print axioms FlashVerify.Lane.Layers.HA.SumOps.rounds_len
#print axioms FlashVerify.Lane.Layers.HA.SumOps.after_app
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsR_app
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsOf_writes
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsOf_chals
#print axioms FlashVerify.Lane.Layers.HA.SumOps.writesOf_sumLog
#print axioms FlashVerify.Lane.Layers.HA.SumOps.chalsOf_sumLog
#print axioms FlashVerify.Lane.Layers.HA.SumOps.claim_heard
#print axioms FlashVerify.Lane.Layers.HA.SumOps.getLastD_snoc
#print axioms FlashVerify.Lane.Layers.HA.SumOps.sum_of_ops
#print axioms FlashVerify.Lane.Layers.HA.SumOps.sumOk_of
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepOf_read
#print axioms FlashVerify.Lane.Layers.HA.SumOps.stepOk_of
#print axioms FlashVerify.Lane.Layers.HA.SumOps.bitsOk_of
#print axioms FlashVerify.Lane.Layers.HA.SumOps.noVar_eq
#print axioms FlashVerify.Lane.Layers.HA.SumOps.bitsCall_eq
#print axioms FlashVerify.Lane.Layers.HA.SumOps.levelCall_eq
-- upstream / K5 / Pilot lemmas `sum_of_ops` and the adapters call (shape-3 rule)
#print axioms FlashVerify.Lane.Layers.K5G.readAll_of
#print axioms FlashVerify.Lane.Layers.K5G.hid_len
#print axioms FlashVerify.Lane.Layers.K5G.writesOf_padEv
#print axioms FlashVerify.Lane.Layers.K5G.writesOf_chals
#print axioms FlashVerify.Lane.Layers.K5G.chalsOf_padEv
#print axioms FlashVerify.Lane.Layers.HA.chalsOf_append
#print axioms FlashVerify.Pilot.K3Log.writesOf_append
#print axioms FlashVerify.Pilot.K3Log.writesOf_map

-- HA-1 Level composite (lead rulings 181/183): `HA/LevelOps.lean`
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.levelCall_eq'
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.sumPlan_split
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lrun_cons
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lrun_nil
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lrun_append
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lstepV_toLE
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lrun_map
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.srun_snoc
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.lstepV_inv
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.inv_lval
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.inv_line
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.varRounds_suffix
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.readAll_values
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.roundsOf_level
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.level_of_ops
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.downT_pubT
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.level_shown
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.nextT_of
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.nextT_tw
#print axioms FlashVerify.Lane.Layers.HA.LevelOps.levelOk_of
-- lemmas LevelOps calls that had no line yet (the SumOps/K3Prod/HA ones it calls are listed above)
#print axioms FlashVerify.Lane.Layers.K5G.shown_in2
#print axioms FlashVerify.Lane.Layers.K5G.pub_of_look

-- K5 group Duty P1 (K5GroupFrame, ruling 260): the framed K5 group kind, ensemble, soundness
#print axioms FlashVerify.Lane.Layers.K5G.cuts_ext
#print axioms FlashVerify.Lane.Layers.K5G.cutsG_eq_shift
#print axioms FlashVerify.Lane.Layers.K5G.start_vacS
#print axioms FlashVerify.Lane.Layers.K5G.endsP
#print axioms FlashVerify.Lane.Layers.K5G.kindS
#print axioms FlashVerify.Lane.Layers.K5G.kindS_step
#print axioms FlashVerify.Lane.Layers.K5G.kindS_check
#print axioms FlashVerify.Lane.Layers.K5G.frameG_chans
#print axioms FlashVerify.Lane.Layers.K5G.frameG_names
#print axioms FlashVerify.Lane.Layers.K5G.kindF
#print axioms FlashVerify.Lane.Layers.K5G.frameEntry_guar
#print axioms FlashVerify.Lane.Layers.K5G.frameExit_guar
#print axioms FlashVerify.Lane.Layers.K5G.frameStep_guar
#print axioms FlashVerify.Lane.Layers.K5G.frameG_fin
#print axioms FlashVerify.Lane.Layers.K5G.vm_nameF
#print axioms FlashVerify.Lane.Layers.K5G.freshF
#print axioms FlashVerify.Lane.Layers.K5G.notFinF
#print axioms FlashVerify.Lane.Layers.K5G.tables_guarF
#print axioms FlashVerify.Lane.Layers.K5G.tables_reqF
#print axioms FlashVerify.Lane.Layers.K5G.ver_guarF
#print axioms FlashVerify.Lane.Layers.K5G.ver_reqF
#print axioms FlashVerify.Lane.Layers.K5G.namesF
#print axioms FlashVerify.Lane.Layers.K5G.ensembleF
#print axioms FlashVerify.Lane.Layers.K5G.ensembleF_soundness
#print axioms FlashVerify.Lane.Layers.K5G.ensembleF_indep
#print axioms FlashVerify.Lane.Layers.K5G.ensembleF_soundness'
-- upstream / K5 lemmas ensembleF_soundness calls
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.frame_soundness
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.soundness
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameEntryOK
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameExitOK
#print axioms FlashVerify.Pilot.ChunkVm.Std.entryOK
#print axioms FlashVerify.Pilot.ChunkVm.Std.exitOK
#print axioms FlashVerify.Lane.Layers.K5G.kindG
#print axioms FlashVerify.Lane.Layers.K5G.freshG
#print axioms FlashVerify.Lane.Layers.K5G.gadG_fin
-- K5 group Duty P2 (K5GroupMid, ruling 260): the mid record over Q and the framed-chunk adapter
#print axioms FlashVerify.Lane.Layers.K5G.wrF
#print axioms FlashVerify.Lane.Layers.K5G.relF
#print axioms FlashVerify.Lane.Layers.K5G.midF
#print axioms FlashVerify.Lane.Layers.K5G.chunkFwd_midF
#print axioms FlashVerify.Lane.Layers.K5G.soundness_midF
#print axioms FlashVerify.Lane.Layers.K5G.bfG
#print axioms FlashVerify.Lane.Layers.K5G.initG
#print axioms FlashVerify.Lane.Layers.K5G.initG_ev
#print axioms FlashVerify.Lane.Layers.K5G.initG_rho
#print axioms FlashVerify.Lane.Layers.K5G.mfG
#print axioms FlashVerify.Lane.Layers.K5G.emG
#print axioms FlashVerify.Lane.Layers.K5G.midSound
#print axioms FlashVerify.Lane.Layers.K5G.hmPlacedG
#print axioms FlashVerify.Lane.Layers.K5G.dutyG
-- lemmas the P2 adapter and duty call
#print axioms FlashVerify.Contract.ChainSeq.MidFrame.fwd_mid
#print axioms FlashVerify.Contract.Join.withFrame_segment
#print axioms FlashVerify.Contract.HashCollision.toBlake2b
#print axioms FlashVerify.Contract.ChainSeq.blockDutyPlaced
#print axioms FlashVerify.Front.RunSt.QBlock.midQ
-- K5 P3 (whole-step glue at Q): K5GroupStep
#print axioms FlashVerify.Lane.Layers.K5G.stepG_of_run
#print axioms FlashVerify.Lane.Layers.K5G.seatStep_stored
#print axioms FlashVerify.Lane.Layers.K5G.wholeStepG
-- lemmas the P3 glue calls
#print axioms FlashVerify.Lane.Layers.K5G.crun_of_runFrom
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_step_at_link
#print axioms FlashVerify.Contract.ChainSeq.link_slot_hear
#print axioms FlashVerify.Lane.Layers.K5G.stepSeg
#print axioms FlashVerify.Front.RunSt.QBlock.wholeStepQ
-- K5 ViewTie part 1: stored K5 blocks' rounds exposed (K5ViewTie)
#print axioms FlashVerify.Lane.Layers.K5G.rounds_stored
#print axioms FlashVerify.Lane.Layers.K5G.rounds_plain
#print axioms FlashVerify.Lane.Layers.K5G.opensOK_rounds
#print axioms FlashVerify.Lane.Layers.K5G.rounds_counted
#print axioms FlashVerify.Lane.Layers.K5G.roundsFit_of_read
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsOfRead
#print axioms FlashVerify.Arm.slotPlan_plain

-- K5 ViewTie part 2: crun = readRounds at K5 declared rounds, ViewTie discharged (K5ViewTie2)
#print axioms FlashVerify.Lane.Layers.K5G.tableOk_true
#print axioms FlashVerify.Lane.Layers.K5G.entries_length
#print axioms FlashVerify.Lane.Layers.K5G.rowOk_at
#print axioms FlashVerify.Lane.Layers.K5G.planG_codes
#print axioms FlashVerify.Lane.Layers.K5G.codes_at
#print axioms FlashVerify.Lane.Layers.K5G.round_tie
#print axioms FlashVerify.Lane.Layers.K5G.drawRound_key
#print axioms FlashVerify.Lane.Layers.K5G.wordsAtMost_key
#print axioms FlashVerify.Lane.Layers.K5G.itemsOf_map
#print axioms FlashVerify.Lane.Layers.K5G.messageBytesOf_itemsOf
#print axioms FlashVerify.Lane.Layers.K5G.itemsOf_noRoot
#print axioms FlashVerify.Lane.Layers.K5G.roundViewOf_itemsOf
#print axioms FlashVerify.Lane.Layers.K5G.rootsOf_itemsOf
#print axioms FlashVerify.Lane.Layers.K5G.queryW_round
#print axioms FlashVerify.Lane.Layers.K5G.readRound_tie
#print axioms FlashVerify.Lane.Layers.K5G.readRounds_tie
#print axioms FlashVerify.Lane.Layers.K5G.viewTie_rounds
#print axioms FlashVerify.Lane.Layers.K5G.viewTie_stored
#print axioms FlashVerify.Lane.Layers.K5G.wholeStepG_rounds
#print axioms FlashVerify.Lane.Layers.K5.eraseHere_eq_att
#print axioms FlashVerify.Lane.Layers.K5.seatOk_erased
#print axioms FlashVerify.Lane.Layers.K5.seatOk_of_erased
#print axioms FlashVerify.Lane.Layers.K5.ledger_of_erased
#print axioms FlashVerify.Lane.Layers.K5.exists_seatOk_erased_iff
#print axioms FlashVerify.Lane.Layers.K5.eraseForms_laid
#print axioms FlashVerify.Lane.Layers.K5.firstCore_eraseForms_laid
#print axioms FlashVerify.Lane.Layers.K5.firstCore_eraseForms_laid_of
#print axioms FlashVerify.Lane.Layers.K5.firstRest_laid

-- K5 group Duty P4: the entry converter e₀ at spec level (K5GroupEntry)
#print axioms FlashVerify.Lane.Layers.K5G.rd_cutOf
#print axioms FlashVerify.Lane.Layers.K5G.entry_pt
#print axioms FlashVerify.Lane.Layers.K5G.entry_fwd

-- K5 group, ruling 291(4): LawKeepK5, chain 1's value law across K5's lay (K5LawKeep)
#print axioms FlashVerify.Lane.Layers.K5.formAt_laid
#print axioms FlashVerify.Lane.Layers.K5.slotOf_laid
#print axioms FlashVerify.Lane.Layers.K5.orderAll_laid
#print axioms FlashVerify.Lane.Layers.K5.formTie_laid
#print axioms FlashVerify.Lane.Layers.K5.shapeKeepK5_of_st
#print axioms FlashVerify.Lane.Layers.K5.rowsKeepK5_of_st
#print axioms FlashVerify.Lane.Layers.K5.claimKeepK5_of_unchanged
#print axioms FlashVerify.Lane.Layers.K5.claimTie_laid
#print axioms FlashVerify.Lane.Layers.K5.lawKeepK5
#print axioms FlashVerify.Lane.Layers.K5.claimRelD_laid

-- K5 WordsAt spec-side fix (ruling 297, 15 Nov): `stepAt` asks every sent word `< P`.
#print axioms FlashVerify.Lane.Layers.K5G.elemsW_lt
#print axioms FlashVerify.Lane.Layers.K5G.msg0_lt
#print axioms FlashVerify.Lane.Layers.K5G.stepAt_none
#print axioms FlashVerify.Lane.Layers.K5G.stepAt_refuses_max
#print axioms FlashVerify.Lane.Layers.K5G.stepAt_lt
#print axioms FlashVerify.Lane.Layers.K5G.runFrom_lt
#print axioms FlashVerify.Lane.Layers.K5G.mem_itemsOf
#print axioms FlashVerify.Lane.Layers.K5G.chainD_drawn
#print axioms FlashVerify.Lane.Layers.K5G.fpw_two
#print axioms FlashVerify.Lane.Layers.K5G.wordsOK_viewOf
#print axioms FlashVerify.Lane.Layers.K5G.wordsOK_of_crun
#print axioms FlashVerify.Lane.Layers.K5G.wordsAt

-- K5 group helper lemmas in files changed by the WordsAt fix (ruling 297); audited here so the gate's changed set is covered
#print axioms FlashVerify.Lane.Layers.K5G.chal_small
#print axioms FlashVerify.Lane.Layers.K5G.chals_small
#print axioms FlashVerify.Lane.Layers.K5G.seg_of
#print axioms FlashVerify.Lane.Layers.K5G.stepAt_of
#print axioms FlashVerify.Lane.Layers.K5G.cnt_succ
#print axioms FlashVerify.Lane.Layers.K5G.drawn1
#print axioms FlashVerify.Lane.Layers.K5G.momPl_toE
#print axioms FlashVerify.Lane.Layers.K5G.momY_toE
#print axioms FlashVerify.Lane.Layers.K5G.toE_zero3
#print axioms FlashVerify.Lane.Layers.K5G.compact_of
#print axioms FlashVerify.Lane.Layers.K5G.compact_parts
#print axioms FlashVerify.Lane.Layers.K5G.elems3_cons
#print axioms FlashVerify.Lane.Layers.K5G.elems3_get
#print axioms FlashVerify.Lane.Layers.K5G.eval_tri
#print axioms FlashVerify.Lane.Layers.K5G.rel_core
#print axioms FlashVerify.Lane.Layers.K5G.codesG_length
#print axioms FlashVerify.Lane.Layers.K5G.codesG_lt
#print axioms FlashVerify.Lane.Layers.K5G.codes_shapes
#print axioms FlashVerify.Lane.Layers.K5G.gCut_size
#print axioms FlashVerify.Lane.Layers.K5G.rowPad_enc
#print axioms FlashVerify.Lane.Layers.K5G.rowPad_len
#print axioms FlashVerify.Lane.Layers.K5G.eval_oddV
#print axioms FlashVerify.Lane.Layers.K5G.eval_zeros10
#print axioms FlashVerify.Lane.Layers.K5G.oddF_eq
#print axioms FlashVerify.Lane.Layers.K5G.padLen_le
#print axioms FlashVerify.Lane.Layers.K5G.vL_lt

-- K5Erase rfl/simp field lemmas (held-stack gate 1 unaudited list)
#print axioms FlashVerify.Lane.Layers.K5.eraseAtt_F
#print axioms FlashVerify.Lane.Layers.K5.eraseAtt_g
#print axioms FlashVerify.Lane.Layers.K5.eraseAtt_heard5
#print axioms FlashVerify.Lane.Layers.K5.eraseForms_failed
#print axioms FlashVerify.Lane.Layers.K5.eraseForms_here
#print axioms FlashVerify.Lane.Layers.K5.eraseForms_noneWaits
#print axioms FlashVerify.Lane.Layers.K5.eraseForms_rowsOwed
#print axioms FlashVerify.Lane.Layers.K5.eraseHere_att

-- K5 group Duty P5: the exit converter e₁ at spec level (K5GroupExit); first citer of
-- wholeStepG_rounds, claimRelD_laid / lawKeepK5 and (through stepG_of_run) wordsAt
#print axioms FlashVerify.Lane.Layers.K5G.exit_pt
#print axioms FlashVerify.Lane.Layers.K5G.exit_fwd
#print axioms FlashVerify.Lane.Layers.K5G.dutyK5
