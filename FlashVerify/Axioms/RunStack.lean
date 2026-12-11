import FlashVerify.Arm.StepR
import FlashVerify.Contract.ChainSeq
import FlashVerify.Contract.PosFact
import FlashVerify.Contract.QLens
import FlashVerify.Front.RunSt
import FlashVerify.Serial.ClaimTie
import FlashVerify.Front.PosInv
import FlashVerify.Front.ReqFit
import FlashVerify.Contract.ArmCut
import FlashVerify.Contract.Q
import FlashVerify.Contract.QFrame
import FlashVerify.Contract.QFrameConv
import FlashVerify.Front.BndSteps
import FlashVerify.Contract.QBlock
import FlashVerify.Front.FrontQ
import FlashVerify.Pilot.FrontQVm
import FlashVerify.Front.InitRun
import FlashVerify.Front.QChains
import FlashVerify.Arm.StoredTypes
import FlashVerify.Front.QChainsStored
import FlashVerify.Front.BlocksStored
import FlashVerify.Front.KeyStored
import FlashVerify.Front.LbFacts
import FlashVerify.Front.LbStored
import FlashVerify.Front.ZpStored
import FlashVerify.Front.LinkStored

/-!
# Axiom audit: the run stack's BCtx split (Front run stack seat, ruling 134)

Focused audit file (the `Cut353` pattern), so the run stack's new theorems are audited without
editing `Axioms/Contract.lean`. Every theorem below must list only `propext`, `Classical.choice`,
`Quot.sound`. `ChainSeq`'s re-typed theorems keep their audit lines in `Axioms/Contract.lean`
(names unchanged). The transplanted run-stack files (from `lane/front44` 14ef7473) are audited here
by full name, one line per `theorem` (generated from the source, private theorems none).
-/

-- Arm/StepR.lean
#print axioms FlashVerify.Arm.Sent.taken_eq_some
#print axioms FlashVerify.Arm.RunCtx.takenFn_eq_some
#print axioms FlashVerify.Arm.BCtx.of_cfg
#print axioms FlashVerify.Arm.BCtx.of_run
#print axioms FlashVerify.Arm.BCtx.of_statement
#print axioms FlashVerify.Arm.BCtx.of_taken
#print axioms FlashVerify.Arm.BCtx.of_saltB
#print axioms FlashVerify.Arm.armStepR_eq_some
#print axioms FlashVerify.Arm.armStepR_ctx

-- Contract/ChainSeq.lean (new in the split)
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_σ
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_runFrom_ctx
#print axioms FlashVerify.Contract.ChainSeq.chainSeq_ctx_const

-- FlashVerify/Contract/PosFact.lean (25)
#print axioms FlashVerify.Contract.JoinB.posFact_live
#print axioms FlashVerify.Contract.JoinB.Facts.inv_pos
#print axioms FlashVerify.Contract.JoinB.Facts.inv_ofList_posFact
#print axioms FlashVerify.Contract.JoinB.Facts.inv_sum
#print axioms FlashVerify.Contract.JoinB.Facts.inv_ofList
#print axioms FlashVerify.Contract.JoinB.Facts.inv_withPos
#print axioms FlashVerify.Contract.JoinB.Facts.inv_ofList_withPos
#print axioms FlashVerify.Contract.JoinB.Duty.makes_eq
#print axioms FlashVerify.Contract.JoinB.MakesFor.entry_mono
#print axioms FlashVerify.Contract.JoinB.makesFor_sum_iff
#print axioms FlashVerify.Contract.JoinB.makesFor_pos_iff
#print axioms FlashVerify.Contract.JoinB.makesFor_withPos_iff
#print axioms FlashVerify.Contract.JoinB.Bnd.pos
#print axioms FlashVerify.Contract.JoinB.Bnd.of_withPos
#print axioms FlashVerify.Contract.JoinB.dcut_withPos_le
#print axioms FlashVerify.Contract.JoinB.dcut_withPos_succ
#print axioms FlashVerify.Contract.JoinB.Duty.addPos_acc
#print axioms FlashVerify.Contract.JoinB.accComp_refl_left
#print axioms FlashVerify.Contract.JoinB.accComp_refl_right
#print axioms FlashVerify.Contract.JoinB.SpanSound.comp_refl_iff
#print axioms FlashVerify.Contract.JoinB.makesFor_zero
#print axioms FlashVerify.Contract.JoinB.SpanSound.zero_same
#print axioms FlashVerify.Contract.JoinB.dcut_zero
#print axioms FlashVerify.Contract.JoinB.dcut_one
#print axioms FlashVerify.Contract.JoinB.keeps_of_idStep
-- FlashVerify/Contract/QLens.lean (10)
#print axioms FlashVerify.Contract.JoinB.QLens.lpos_add
#print axioms FlashVerify.Contract.JoinB.QLens.runFrom_lift
#print axioms FlashVerify.Contract.JoinB.QLens.law
#print axioms FlashVerify.Contract.JoinB.chunkFwd_liftQ
#print axioms FlashVerify.Contract.JoinB.Duty.liftQ_ens
#print axioms FlashVerify.Contract.JoinB.posFact_lift_P
#print axioms FlashVerify.Contract.JoinB.posFact_lift_made
#print axioms FlashVerify.Contract.JoinB.posFact_lift_used
#print axioms FlashVerify.Contract.JoinB.Facts.inv_posLift
#print axioms FlashVerify.Contract.JoinB.idStep_of_refuse
-- FlashVerify/Front/RunSt.lean (23)
#print axioms FlashVerify.Front.RunSt.Layout.boundary_order
#print axioms FlashVerify.Front.RunSt.Layout.idx_lt_total
#print axioms FlashVerify.Front.RunSt.Layout.armAt_link
#print axioms FlashVerify.Front.RunSt.Layout.armAt_proof
#print axioms FlashVerify.Front.RunSt.Sent₁.taken_eq_some
#print axioms FlashVerify.Front.RunSt.fin_iff_three
#print axioms FlashVerify.Front.RunSt.finFacts_of
#print axioms FlashVerify.Front.RunSt.finAskedFacts_of
#print axioms FlashVerify.Front.RunSt.FinAskedFacts.finFacts
#print axioms FlashVerify.Front.RunSt.RunSt.getT_putT
#print axioms FlashVerify.Front.RunSt.RunSt.getL_putL
#print axioms FlashVerify.Front.RunSt.RunSt.getB_putB
#print axioms FlashVerify.Front.RunSt.RunSt.frameT_putT
#print axioms FlashVerify.Front.RunSt.RunSt.frameL_putL
#print axioms FlashVerify.Front.RunSt.RunSt.frameB_putB
#print axioms FlashVerify.Front.RunSt.RunSt.injT
#print axioms FlashVerify.Front.RunSt.RunSt.injL
#print axioms FlashVerify.Front.RunSt.RunSt.injB
#print axioms FlashVerify.Front.RunSt.RunSt.front_putT
#print axioms FlashVerify.Front.RunSt.RunSt.front_putL
#print axioms FlashVerify.Front.RunSt.RunSt.front_putB
#print axioms FlashVerify.Front.RunSt.RunSt.leafOf_eq
#print axioms FlashVerify.Front.RunSt.RunSt.built_each
-- FlashVerify/Serial/ClaimTie.lean (26)
#print axioms FlashVerify.Serial.ValueLaw.Hist.closedAt_of_closed
#print axioms FlashVerify.Serial.ValueLaw.linkAgree_close
#print axioms FlashVerify.Serial.ValueLaw.stageAgree_push
#print axioms FlashVerify.Serial.ValueLaw.linkAgree_of_closed
#print axioms FlashVerify.Serial.ValueLaw.stageAgree_of_stages
#print axioms FlashVerify.Serial.ValueLaw.ClaimIface.vadd_right_comm
#print axioms FlashVerify.Serial.ValueLaw.claimTie_lay
#print axioms FlashVerify.Serial.ValueLaw.claimTie_layPend
#print axioms FlashVerify.Serial.ValueLaw.claimTie_movePend
#print axioms FlashVerify.Serial.ValueLaw.claimTie_movePendAll
#print axioms FlashVerify.Serial.ValueLaw.claimTie_addAhead
#print axioms FlashVerify.Serial.ValueLaw.claimTie_layAhead
#print axioms FlashVerify.Serial.ValueLaw.claimTie_close
#print axioms FlashVerify.Serial.ValueLaw.claimTie_stage
#print axioms FlashVerify.Serial.ValueLaw.claimTie_sameCoins
#print axioms FlashVerify.Serial.ValueLaw.claimTie_base
#print axioms FlashVerify.Serial.ValueLaw.claimTie_base_none
#print axioms FlashVerify.Serial.ValueLaw.claimTie_link_coins
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_rel_iff
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_unique
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_core
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_inv
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_read
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_step
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_step_id
#print axioms FlashVerify.Serial.ValueLaw.claimRelW_step_open
-- FlashVerify/Front/PosInv.lean (11)
#print axioms FlashVerify.Front.PosInv.orderAll_start
#print axioms FlashVerify.Front.PosInv.start_groups
#print axioms FlashVerify.Front.PosInv.start_oracles
#print axioms FlashVerify.Front.PosInv.posInv₁_start
#print axioms FlashVerify.Front.PosInv.posInv₁_startReqP
#print axioms FlashVerify.Front.PosInv.posInv₁_noFormsPrem
#print axioms FlashVerify.Front.PosInv.posInv₁_noForms
#print axioms FlashVerify.Front.PosInv.posInv₁_keep
#print axioms FlashVerify.Front.PosInv.reqFitKeeper_of_stays
#print axioms FlashVerify.Front.PosInv.failedKeeper_of_exit
#print axioms FlashVerify.Front.PosInv.posInv₁_iff_split
-- FlashVerify/Front/ReqFit.lean (11)
#print axioms FlashVerify.Front.tokv_of_req
#print axioms FlashVerify.Front.reqFit_of_req
#print axioms FlashVerify.Front.reqFit_of_stays
#print axioms FlashVerify.Front.reqFit_of_reqOk
#print axioms FlashVerify.Front.reqT_of_req
#print axioms FlashVerify.Front.rowR_of_req
#print axioms FlashVerify.Front.rowE_of_req
#print axioms FlashVerify.Front.reqOk_of_req
#print axioms FlashVerify.Front.reqOk_of_stays
#print axioms FlashVerify.Front.rows_of_reqOk
#print axioms FlashVerify.Front.tokensFit_of_reqFit
-- FlashVerify/Contract/ArmCut.lean (18)
#print axioms FlashVerify.Contract.ArmCut.CarryCutH.holds_toC
#print axioms FlashVerify.Contract.ArmCut.RunCtxH.holds_inj
#print axioms FlashVerify.Contract.ArmCut.ChainCut.at_open
#print axioms FlashVerify.Contract.ArmCut.cutOf_rel_iff
#print axioms FlashVerify.Contract.ArmCut.cutOf_ctx_inj
#print axioms FlashVerify.Contract.ArmCut.claimRelWH_of_claimRelD
#print axioms FlashVerify.Contract.ArmCut.claimRelD_declC
#print axioms FlashVerify.Contract.ArmCut.claimRelD_same
#print axioms FlashVerify.Contract.ArmCut.armB_armCut
#print axioms FlashVerify.Contract.ArmCut.frameAt_copy
#print axioms FlashVerify.Contract.ArmCut.frameAt_open
#print axioms FlashVerify.Contract.ArmCut.step_of_segment1
#print axioms FlashVerify.Contract.ArmCut.segment1_iff_parts
#print axioms FlashVerify.Contract.ArmCut.entryTie_of_embedCtx
#print axioms FlashVerify.Contract.ArmCut.entryTie_of_embed
#print axioms FlashVerify.Contract.ArmCut.exitTie_of_proj
#print axioms FlashVerify.Contract.ArmCut.roundsBefore_succ
#print axioms FlashVerify.Contract.ArmCut.hmakes₁
#print axioms FlashVerify.Contract.ArmCut.hkeep₁
-- FlashVerify/Contract/Q.lean (29)
#print axioms FlashVerify.Front.RunSt.Layout.posAt_front
#print axioms FlashVerify.Front.RunSt.Layout.posAt_key_one
#print axioms FlashVerify.Front.RunSt.Layout.posAt_tc12
#print axioms FlashVerify.Front.RunSt.Layout.posAt_key_two
#print axioms FlashVerify.Front.RunSt.Layout.posAt_tc23
#print axioms FlashVerify.Front.RunSt.Layout.posAt_key_three
#print axioms FlashVerify.Front.RunSt.Layout.posAt_tl
#print axioms FlashVerify.Front.RunSt.Layout.posAt_link
#print axioms FlashVerify.Front.RunSt.Layout.posAt_lE
#print axioms FlashVerify.Front.RunSt.Layout.posAt_lb
#print axioms FlashVerify.Front.RunSt.Layout.posAt_proof_one
#print axioms FlashVerify.Front.RunSt.Layout.posAt_c12
#print axioms FlashVerify.Front.RunSt.Layout.posAt_proof_two
#print axioms FlashVerify.Front.RunSt.Layout.posAt_c23
#print axioms FlashVerify.Front.RunSt.Layout.posAt_proof_three
#print axioms FlashVerify.Front.RunSt.Layout.posAt_fin
#print axioms FlashVerify.Front.RunSt.Slot.get?_eq
#print axioms FlashVerify.Front.RunSt.Slot.val_mk
#print axioms FlashVerify.Front.RunSt.Slot.rest_mk
#print axioms FlashVerify.Front.RunSt.Slot.inPhase_mk
#print axioms FlashVerify.Front.RunSt.Slot.mk_val
#print axioms FlashVerify.Front.RunSt.Q_step_of_pos
#print axioms FlashVerify.Front.RunSt.Q_step_bnd
#print axioms FlashVerify.Front.RunSt.Q_step_lE
#print axioms FlashVerify.Front.RunSt.Q_step_fin
#print axioms FlashVerify.Front.RunSt.Q_σ
#print axioms FlashVerify.Front.RunSt.Q_len
#print axioms FlashVerify.Front.RunSt.inv_phaseFacts
#print axioms FlashVerify.Front.RunSt.cast_symm_cast

-- Contract/QFrame: the run-level boundary frame over Q (rulings 140, 166)
#print axioms FlashVerify.Front.RunSt.liftQ_iff_cutQ
#print axioms FlashVerify.Front.RunSt.hin_of_cut
#print axioms FlashVerify.Front.RunSt.hout_of_cut
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_armCut
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_front
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_keyOne
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_keyTwo
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_keyThree
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_link
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_lb
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_proofOne
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_proofTwo
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_proofThree
#print axioms FlashVerify.Front.RunSt.QFrameData.qCut_total
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_tc12
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_tc23
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_tl
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_lb
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_c12
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_bnd_c23
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_id_lE
#print axioms FlashVerify.Front.RunSt.QFrameData.qB_id_fin
#print axioms FlashVerify.Front.RunSt.QFrameData.hout_proof

-- Contract/QFrameConv: the framed route through Q's chain lenses (plan P4, hwrap answer)
#print axioms FlashVerify.Contract.Join.liftAtQ_self
#print axioms FlashVerify.Contract.Join.chunkFwd_liftAtQ
#print axioms FlashVerify.Contract.Join.Duty.ofFramedConvQ

-- Front/BndSteps: the concrete boundary steps c12, c23 (ruling 186)
#print axioms FlashVerify.Front.RunSt.Bnd.stepC23_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepC12_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepLb_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepFront_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepTc12_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepTc23_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepTl_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.stepFin_eq_some
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_front
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_tc12
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_tc23
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_tl
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_lE
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_lb
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_c12
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_c23
#print axioms FlashVerify.Front.RunSt.Bnd.bndAt_fin

-- Contract/QBlock: a lane's block duty directly over Q (ruling 213)
#print axioms FlashVerify.Front.RunSt.QBlock.frameQ_copy
#print axioms FlashVerify.Front.RunSt.QBlock.frameQ_of_cutQ
#print axioms FlashVerify.Front.RunSt.QBlock.wholeStepQ
#print axioms FlashVerify.Front.RunSt.QBlock.cutQ_put
#print axioms FlashVerify.Front.RunSt.QBlock.ph_of_phaseAt_proof
#print axioms FlashVerify.Front.RunSt.QBlock.cutQ_put_of_frame
#print axioms FlashVerify.Front.RunSt.QBlock.Duty.oneChunk
-- front_exported (Front run stack (3), ruling 235): the step-0 reduction at qB and the one-step front VM
#print axioms FlashVerify.Front.RunSt.FrontQ.q_step_zero
#print axioms FlashVerify.Front.RunSt.FrontQ.segment_front
#print axioms FlashVerify.Front.RunSt.FrontQ.qCut_one
#print axioms FlashVerify.Front.RunSt.FrontQ.bnd_one_iff
#print axioms FlashVerify.Front.RunSt.FrontQ.frontSpec_of_step
#print axioms FlashVerify.Front.RunSt.FrontQ.frontSpec_of_or
#print axioms FlashVerify.Pilot.FrontQVm.digest_eq
#print axioms FlashVerify.Pilot.FrontQVm.guar_begin
#print axioms FlashVerify.Pilot.FrontQVm.guar_push
#print axioms FlashVerify.Pilot.FrontQVm.guar_pulled
#print axioms FlashVerify.Pilot.FrontQVm.frontSoundness
#print axioms FlashVerify.Pilot.FrontQVm.frontCompleteness
#print axioms FlashVerify.Pilot.FrontQVm.frontRow
#print axioms FlashVerify.Pilot.FrontQVm.verifier_aux
#print axioms FlashVerify.Pilot.FrontQVm.verifier
#print axioms FlashVerify.Pilot.FrontQVm.Kind.vm
#print axioms FlashVerify.Pilot.FrontQVm.Kind.soundness
#print axioms FlashVerify.Pilot.FrontQVm.toFrontE
-- InitRun (Front run stack (3), ruling 257): the run's start state of a public input
#print axioms FlashVerify.Front.RunSt.InitRun.eq_init
#print axioms FlashVerify.Front.RunSt.InitRun.pubParts
#print axioms FlashVerify.Front.RunSt.InitRun.of_init
#print axioms FlashVerify.Front.RunSt.InitRun.front_init
-- qChains (Front run stack (3), rulings 257, 264): the seven chains, their slots, slot disjointness
#print axioms FlashVerify.Front.RunSt.slotT₁
#print axioms FlashVerify.Front.RunSt.slotT₂
#print axioms FlashVerify.Front.RunSt.slotT₃
#print axioms FlashVerify.Front.RunSt.slotL
#print axioms FlashVerify.Front.RunSt.slotB₁
#print axioms FlashVerify.Front.RunSt.slotB₂
#print axioms FlashVerify.Front.RunSt.slotB₃
#print axioms FlashVerify.Front.RunSt.qChains
#print axioms FlashVerify.Front.RunSt.qChains_LT_one
#print axioms FlashVerify.Front.RunSt.qChains_LL
#print axioms FlashVerify.Front.RunSt.qChains_LB_one
#print axioms FlashVerify.Front.RunSt.tagT_of_inPhase
#print axioms FlashVerify.Front.RunSt.tagB_of_inPhase
#print axioms FlashVerify.Front.RunSt.slotsDisjoint
-- Arm/StoredTypes (Front run stack (3), ruling 257 plan P1): the stored proof description's state types
#print axioms FlashVerify.Arm.Stored.afterTests_ok
#print axioms FlashVerify.Arm.Stored.fromPublicPart_ok
#print axioms FlashVerify.Arm.Stored.onlineDescription_types
#print axioms FlashVerify.Arm.Stored.FStored_types
-- QChainsStored (ruling 257 plan P2): proof file + link chain at the stored files
#print axioms FlashVerify.Front.RunSt.tyB₁
#print axioms FlashVerify.Front.RunSt.tyB₂
#print axioms FlashVerify.Front.RunSt.tyB₃
#print axioms FlashVerify.Front.RunSt.chainsStored
#print axioms FlashVerify.Front.RunSt.chainsStored_storedB
-- Chain 1's one record form (ruling 242 (3), composite 4; Composition (3)): the split and ClaimRelWH.
#print axioms FlashVerify.Serial.FirstSplit.firstRelHS_core
#print axioms FlashVerify.Serial.FirstSplit.cbF_inj
#print axioms FlashVerify.Serial.ValueLaw.claimRelWH_rel_iff
#print axioms FlashVerify.Serial.ValueLaw.claimRelWH_unique
#print axioms FlashVerify.Serial.ValueLaw.claimRelWH_core
#print axioms FlashVerify.Serial.ValueLaw.claimRelWH_inv
-- BlocksStored (plan P3, Front run stack (4)): BlocksDecomp for the stored chain 1, from the driver
#print axioms FlashVerify.Front.RunSt.afterTests_chain
#print axioms FlashVerify.Front.RunSt.fromPublicPart_chain
#print axioms FlashVerify.Front.RunSt.onlineDescription_chain
#print axioms FlashVerify.Front.RunSt.list_eq_range_getD
#print axioms FlashVerify.Front.RunSt.chain1_driver
#print axioms FlashVerify.Front.RunSt.blocksDecomp_stored
-- KeyStored (plan P4, Front run stack (4)): the stored key description and the key file's lists
#print axioms FlashVerify.Front.RunSt.KdStored_spec
#print axioms FlashVerify.Front.RunSt.chainsStoredK
#print axioms FlashVerify.Front.RunSt.chainsStoredK_T
#print axioms FlashVerify.Front.RunSt.chainsStoredK_B
#print axioms FlashVerify.Front.RunSt.chainsStoredK_cfg
#print axioms FlashVerify.Front.RunSt.chainsStoredK_stored
-- LbFacts (ruling 305, Front run stack (4)): chain 1's local fact 0, made at lb
#print axioms FlashVerify.Front.RunSt.Bnd.headOf_round
#print axioms FlashVerify.Front.RunSt.Bnd.roundsBefore_zero
#print axioms FlashVerify.Front.RunSt.Bnd.lb_makes_posR₁
-- LbStored (ruling 305, Front run stack (4)): lb's obligations from field equations at the stored files
#print axioms FlashVerify.Front.RunSt.Bnd.pubPlain_stored_ok
#print axioms FlashVerify.Front.RunSt.Bnd.ZStored
#print axioms FlashVerify.Front.RunSt.Bnd.ZStored_spec
#print axioms FlashVerify.Front.RunSt.Bnd.lbZ_stored
#print axioms FlashVerify.Front.RunSt.Bnd.lbOkReq_of_okBy
#print axioms FlashVerify.Front.RunSt.Bnd.lb_makes_posR₁_stored
-- ZpStored (Composition's PrefixReach I1, Front run stack (4))
#print axioms FlashVerify.Front.RunSt.Bnd.zp_eq_ZStored
#print axioms FlashVerify.Front.RunSt.Bnd.lbZ_eq_zp
-- LinkStored (plan P5, Front run stack (4)): the written link walks Census.linkBlocks
#print axioms FlashVerify.Front.RunSt.link_written_blocks
