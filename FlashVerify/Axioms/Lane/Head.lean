import FlashVerify.Lane.Head.K6Dense
import FlashVerify.Lane.Head.K11
import FlashVerify.Lane.Head.K6Step
import FlashVerify.Lane.Head.K6Chunk
import FlashVerify.Lane.Head.ExportK7
import FlashVerify.Lane.Head.RoundChannel.Spec
import FlashVerify.Lane.Head.RoundChannel.Facts
import FlashVerify.Lane.Head.RoundChannel.Check
import FlashVerify.Lane.Head.FirstCoreH
import FlashVerify.Lane.Head.InvFKeep
import FlashVerify.Lane.Head.Cut1Law
import FlashVerify.Lane.Head.K11Chunk
import FlashVerify.Lane.Head.K11MergeRun
import FlashVerify.Lane.Head.K11HaLocal
import FlashVerify.Lane.Head.K11MergeEps
import FlashVerify.Lane.Head.K11MergeEpsC
import FlashVerify.Lane.Head.K11Merge
import FlashVerify.Lane.Head.K6HaLocal
import FlashVerify.Lane.Head.K6HearRun
import FlashVerify.Lane.Head.K6Hear
import FlashVerify.Lane.Head.K6HearRow
import FlashVerify.Lane.Head.K6Pre
import FlashVerify.Lane.Head.K11WireSound
import FlashVerify.Lane.Head.K11Ensemble
import FlashVerify.Lane.Head.ExportK11
import FlashVerify.Lane.Head.K11Plan
import FlashVerify.Lane.Head.K6Wire
import FlashVerify.Lane.Head.K6WireTape
import FlashVerify.Lane.Head.K6WireLink
import FlashVerify.Lane.Head.K6WireSound
import FlashVerify.Lane.Head.MerkleGrid.Check
import FlashVerify.Lane.Head.MerkleGrid.Ensemble
import FlashVerify.Lane.Head.MerkleGrid.VertexBlake
import FlashVerify.Lane.Head.MerkleGrid.ForestExport
import FlashVerify.Lane.Head.MerkleGrid.ForestArm
import FlashVerify.Lane.Head.RoundChannel.RootsRead
import FlashVerify.Lane.Head.MerkleGrid.Gen
import FlashVerify.Lane.Head.MerkleGrid.GenSearch
import FlashVerify.Lane.Head.MerkleGrid.Harness
import FlashVerify.Lane.Head.MerkleGrid.Export
import FlashVerify.Lane.Head.K7Tie
import FlashVerify.Lane.Head.K7Lens
import FlashVerify.Lane.Head.K6Front
import FlashVerify.Lane.Head.K6Bounds
import FlashVerify.Lane.Head.K6Guard
import FlashVerify.Lane.Head.K6Stored
import FlashVerify.Lane.Head.K6Start
import FlashVerify.Lane.Head.K6FormOK
import FlashVerify.Lane.Head.K6HeardCoef
import FlashVerify.Lane.Head.HeadFrontTie
import FlashVerify.Lane.Head.K7FromFront
import FlashVerify.Lane.Head.HeadOpened
import FlashVerify.Lane.Head.TailHead352
import FlashVerify.Lane.Head.Behind348Tie
import FlashVerify.Lane.Head.Keep352
import FlashVerify.Lane.Head.OpenedFrame
import FlashVerify.Lane.Head.RoundChannel.DrawsCanonical
import FlashVerify.Lane.Head.K6HearRead
import FlashVerify.Contract.CanonicalWord
import FlashVerify.Lane.Head.RoundChannel.TreeCanon
import FlashVerify.Lane.Head.RoundChannel.SlotStart
/-! Axiom audit, lane Head (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

-- K2-hB: vertex collisions at the contract's BLAKE2b disjunct.
#print axioms FlashVerify.Lane.Head.MerkleGrid.vertexCollision_blake2b
#print axioms FlashVerify.Lane.Head.MerkleGrid.joinFB'
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens_opened'

-- K6-1 (K6Dense)
#print axioms FlashVerify.Lane.Head.K6Dense.laid_block
#print axioms FlashVerify.Lane.Head.K6Dense.piecesBelow_filter
#print axioms FlashVerify.Lane.Head.K6Dense.columnsOf_blockAt
#print axioms FlashVerify.Lane.Head.K6Dense.columnsOf_aligned
#print axioms FlashVerify.Lane.Head.K6Dense.logits_value
#print axioms FlashVerify.Lane.Head.K6Dense.weights_dense
#print axioms FlashVerify.Lane.Head.K6Dense.logits_dense
#print axioms FlashVerify.Lane.Head.K6Dense.logits_of_digest

-- K11-1 (K11)
#print axioms FlashVerify.Lane.Head.K11.wsForkRounds_out
#print axioms FlashVerify.Lane.Head.K11.wsForkRounds_runs
#print axioms FlashVerify.Lane.Head.K11.pscEnds_out
#print axioms FlashVerify.Lane.Head.K11.hear1_out
#print axioms FlashVerify.Lane.Head.K11.hear1_claim_tie
#print axioms FlashVerify.Lane.Head.K11.mergeHear_one
#print axioms FlashVerify.Lane.Head.K11.k11_decide
#print axioms FlashVerify.Lane.Head.K11.k11_claim
#print axioms FlashVerify.Lane.Head.K11.pscRow_out
#print axioms FlashVerify.Lane.Head.K11.k11_rounds_22
#print axioms FlashVerify.Lane.Head.K11.k11_planOk
#print axioms FlashVerify.Lane.Head.K11.k11_one_claim

-- K7-1 (K7Chunk, ExportK7)
#print axioms FlashVerify.Lane.Head.K7Chunk.segment_of_facts
#print axioms FlashVerify.Lane.Head.K7Chunk.step_ok
#print axioms FlashVerify.Lane.Head.K7Chunk.ensemble_soundness
#print axioms FlashVerify.Lane.Head.K7Chunk.chunkSoundR
#print axioms FlashVerify.Lane.Head.ExportK7.exported_soundness

-- K7-1b (the output binding in K7Chunk; ChunkVmPub itself is in Axioms/Pilot.lean)
#print axioms FlashVerify.Lane.Head.K7Chunk.reply_bound
#print axioms FlashVerify.Lane.Head.K7Chunk.hpv
#print axioms FlashVerify.Lane.Head.K7Chunk.eval_pv
#print axioms FlashVerify.Lane.Head.K7Chunk.hview

-- K6-2 (K6Step)
#print axioms FlashVerify.Lane.Head.K6Step.rounds_length
#print axioms FlashVerify.Lane.Head.K6Step.k6_rounds
#print axioms FlashVerify.Lane.Head.K6Step.k6_rounds_82
#print axioms FlashVerify.Lane.Head.K6Step.k6_claim_names
#print axioms FlashVerify.Lane.Head.K6Step.k6_after
#print axioms FlashVerify.Lane.Head.K6Step.k6_claims_eq
#print axioms FlashVerify.Lane.Head.K6Step.k6_decide
#print axioms FlashVerify.Lane.Head.K6Step.headRun_ok
#print axioms FlashVerify.Lane.Head.K6Step.norm_run
#print axioms FlashVerify.Lane.Head.K6Step.policy_run
#print axioms FlashVerify.Lane.Head.K6Step.logits_run
#print axioms FlashVerify.Lane.Head.K6Step.join_run
#print axioms FlashVerify.Lane.Head.K6Step.k6_factB
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_norm
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_policy
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_logits
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_join
#print axioms FlashVerify.Lane.Head.K6Step.k6_tokens_of_digest

-- RC-1 stage 1 (RoundChannel/Spec): defs and propositions only; imported so full builds check
-- the spec.
-- RC-1 stage 2a (RoundChannel/Facts): the value-level facts, one theorem per Fact
#print axioms FlashVerify.Lane.Head.RoundChannel.stepOfReady
#print axioms FlashVerify.Lane.Head.RoundChannel.readyOfStep
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsAppend
#print axioms FlashVerify.Lane.Head.RoundChannel.colsMatchAppend
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsCons
#print axioms FlashVerify.Lane.Head.RoundChannel.viewShape
#print axioms FlashVerify.Lane.Head.RoundChannel.drawCounts
#print axioms FlashVerify.Lane.Head.RoundChannel.fitOne
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsOne_drawRound
#print axioms FlashVerify.Lane.Head.RoundChannel.readOfSpec
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsOfRead
#print axioms FlashVerify.Lane.Head.RoundChannel.groupsCons
#print axioms FlashVerify.Lane.Head.RoundChannel.storedGroups
#print axioms FlashVerify.Lane.Head.RoundChannel.treeMatch
#print axioms FlashVerify.Lane.Head.RoundChannel.storedMatch
#print axioms FlashVerify.Lane.Head.RoundChannel.colsOf_shape_of_slots
#print axioms FlashVerify.Lane.Head.RoundChannel.slotsSplit
#print axioms FlashVerify.Lane.Head.RoundChannel.rangeAppend
#print axioms FlashVerify.Lane.Head.RoundChannel.rangeWhole
#print axioms FlashVerify.Lane.Head.RoundChannel.groupNodup
#print axioms FlashVerify.Lane.Head.RoundChannel.grouped
#print axioms FlashVerify.Lane.Head.RoundChannel.columnAt
#print axioms FlashVerify.Lane.Head.RoundChannel.openedIdx
#print axioms FlashVerify.Lane.Head.RoundChannel.storedIdx
#print axioms FlashVerify.Lane.Head.RoundChannel.openedLeaf
#print axioms FlashVerify.Lane.Head.RoundChannel.readyOfReads
#print axioms FlashVerify.Lane.Head.RoundChannel.carryCutUnique

#print axioms FlashVerify.Lane.Head.K6Dense.sum_av
#print axioms FlashVerify.Lane.Head.K6Dense.av_split
#print axioms FlashVerify.Lane.Head.K6Dense.logits_claim
#print axioms FlashVerify.Lane.Head.K6Dense.columnsOf_lt
#print axioms FlashVerify.Lane.Head.K6Dense.place_seg
#print axioms FlashVerify.Lane.Head.K6Dense.place_pos_lt
#print axioms FlashVerify.Lane.Head.K6Step.k6_dec
#print axioms FlashVerify.Lane.Head.K6Step.canonCl_asClaim
#print axioms FlashVerify.Lane.Head.K6Step.formOK_addMul
#print axioms FlashVerify.Lane.Head.K6Step.formOK_slot
#print axioms FlashVerify.Lane.Head.K6Step.formOK_ent
#print axioms FlashVerify.Lane.Head.K6Step.k6_dec_forms
#print axioms FlashVerify.Lane.Head.K6Step.k6_factB_ofDec
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_norm_ofDec
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_policy_ofDec
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_logits_ofDec
#print axioms FlashVerify.Lane.Head.K6Step.k6_fact_join_ofDec
#print axioms FlashVerify.Lane.Head.K6Step.k6_tokens_claim

-- K6-C (K6Chunk)
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_colsMatch
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_decided_iff
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_blockStep
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_seq_step
#print axioms FlashVerify.Lane.Head.K6Chunk.rel6
#print axioms FlashVerify.Lane.Head.K6Chunk.recH6First
#print axioms FlashVerify.Lane.Head.K6Chunk.step_ok
#print axioms FlashVerify.Lane.Head.K6Chunk.kind
#print axioms FlashVerify.Lane.Head.K6Chunk.chunkSoundR
#print axioms FlashVerify.Lane.Head.K6Chunk.pos_chunk_step
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_pos_step
-- K6-C2 (K6Chunk: rel6 on Blob.lean's part split, draws counted)
#print axioms FlashVerify.Lane.Head.K6Chunk.rounds_counted
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_drawsCounted
#print axioms FlashVerify.Lane.Head.K6Chunk.hi0_of_pos

-- Head's record form on firstRelHS (FirstCoreH, head-6)
#print axioms FlashVerify.Lane.Head.FirstCoreH.coreHdl_congr
#print axioms FlashVerify.Lane.Head.FirstCoreH.rel1_core
#print axioms FlashVerify.Lane.Head.FirstCoreH.rel1_inv
#print axioms FlashVerify.Lane.Head.FirstCoreH.rel1_unique
#print axioms FlashVerify.Lane.Head.FirstCoreH.rel1_frame
-- ChunkVmEx Generic, widened with {E} (head-6 composite; replaces the deleted Lane/Head/ChunkVmExE copy)
#print axioms FlashVerify.Pilot.ChunkVmEx.ver_guar
#print axioms FlashVerify.Pilot.ChunkVmEx.ver_req
#print axioms FlashVerify.Pilot.ChunkVmEx.tables_guar
#print axioms FlashVerify.Pilot.ChunkVmEx.tables_req
#print axioms FlashVerify.Pilot.ChunkVmEx.std_entry_guar
#print axioms FlashVerify.Pilot.ChunkVmEx.std_exit_guar
#print axioms FlashVerify.Lane.Head.InvFKeep.SameForms.refl
#print axioms FlashVerify.Lane.Head.InvFKeep.SameForms.trans
#print axioms FlashVerify.Lane.Head.InvFKeep.sameForms_of
#print axioms FlashVerify.Lane.Head.InvFKeep.invF_of_same
#print axioms FlashVerify.Lane.Head.InvFKeep.shapeStable_first
#print axioms FlashVerify.Lane.Head.InvFKeep.frameAt_erase
#print axioms FlashVerify.Lane.Head.InvFKeep.slotOf_same
#print axioms FlashVerify.Lane.Head.InvFKeep.formTie_same
#print axioms FlashVerify.Lane.Head.Cut1Law.claimRelD_k11
#print axioms FlashVerify.Lane.Head.Cut1Law.claimRelD_k6
-- K11-C (K11Chunk)
#print axioms FlashVerify.Lane.Head.K11Chunk.rounds_eq
#print axioms FlashVerify.Lane.Head.K11Chunk.cuts2_pos
#print axioms FlashVerify.Lane.Head.K11Chunk.cuts2_len
#print axioms FlashVerify.Lane.Head.K11Chunk.claims_lookup
#print axioms FlashVerify.Lane.Head.K11Wire.ev_el0
#print axioms FlashVerify.Lane.Head.K11Chunk.groupsOf_plain
#print axioms FlashVerify.Lane.Head.K11Chunk.blockStep_iff
#print axioms FlashVerify.Lane.Head.K11Chunk.drawsCounted
#print axioms FlashVerify.Lane.Head.K11Chunk.decide_iff
#print axioms FlashVerify.Lane.Head.K11Chunk.rest_of_decide
#print axioms FlashVerify.Lane.Head.K11Chunk.segment_decide
#print axioms FlashVerify.Lane.Head.K11Chunk.segment_of_decide
#print axioms FlashVerify.Lane.Head.K11Chunk.carry_unique
#print axioms FlashVerify.Lane.Head.K11Chunk.rel
#print axioms FlashVerify.Lane.Head.K11Chunk.step
#print axioms FlashVerify.Lane.Head.K11Chunk.step_ok
#print axioms FlashVerify.Lane.Head.K11Chunk.kind
#print axioms FlashVerify.Lane.Head.K11Chunk.soundness
#print axioms FlashVerify.Lane.Head.K11Chunk.accepted_decide
#print axioms FlashVerify.Lane.Head.K11Chunk.cuts2
#print axioms FlashVerify.Lane.Head.K11Chunk.gadget
#print axioms FlashVerify.Lane.Head.K11Chunk.soundness_today
#print axioms FlashVerify.Lane.Head.K11Chunk.k11_runFact
#print axioms FlashVerify.Lane.Head.K11Chunk.k11_factB
#print axioms FlashVerify.Lane.Head.K11Chunk.k11_factB_ofDec
#print axioms FlashVerify.Lane.Head.K11Chunk.claimPos_step
#print axioms FlashVerify.Lane.Head.K11Chunk.k11_claim_step
#print axioms FlashVerify.Lane.Head.K11Chunk.k11_claim_cross

-- RC-1 stage 2b (RoundChannel/Reader, Slot, Tree, Check): the round and tree readers
#print axioms FlashVerify.Lane.Head.RoundChannel.decodeItems_cut
#print axioms FlashVerify.Lane.Head.RoundChannel.spell_decodeItems
#print axioms FlashVerify.Lane.Head.RoundChannel.readerSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.readerCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.reader_sound
#print axioms FlashVerify.Lane.Head.RoundChannel.reader
#print axioms FlashVerify.Lane.Head.RoundChannel.readsOfChain
#print axioms FlashVerify.Lane.Head.RoundChannel.fitsOfChain
#print axioms FlashVerify.Lane.Head.RoundChannel.chain_cons
#print axioms FlashVerify.Lane.Head.RoundChannel.onehot
#print axioms FlashVerify.Lane.Head.RoundChannel.plN_mod
#print axioms FlashVerify.Lane.Head.RoundChannel.wordsBA_inj
#print axioms FlashVerify.Lane.Head.RoundChannel.digest_dBytes
#print axioms FlashVerify.Lane.Head.RoundChannel.dBytes_u
#print axioms FlashVerify.Lane.Head.RoundChannel.leaf_of
#print axioms FlashVerify.Lane.Head.RoundChannel.leaf_cmp
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.slotCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.permSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.permCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.perm_mem
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.tree_sound
#print axioms FlashVerify.Lane.Head.RoundChannel.tree
#print axioms FlashVerify.Lane.Head.RoundChannel.colsMatch3
#print axioms FlashVerify.Lane.Head.RoundChannel.ready_of_gadgets
#print axioms FlashVerify.Lane.Head.RoundChannel.k12Ready
#print axioms FlashVerify.Lane.Head.RoundChannel.storedRead_of_tree

-- K11-D (K11MergeRun, K11HaLocal, K11MergeEps, K11MergeEpsC, K11Merge)
#print axioms FlashVerify.Lane.Head.K11Merge.eval_rmV
#print axioms FlashVerify.Lane.Head.K11Merge.eval_v1
#print axioms FlashVerify.Lane.Head.K11Merge.ui_lt_of_fits
#print axioms FlashVerify.Lane.Head.K11Merge.length_of_fits
#print axioms FlashVerify.Lane.Head.K11Merge.ewc_append
#print axioms FlashVerify.Lane.Head.K11Merge.xOf_rmOf
#print axioms FlashVerify.Lane.Head.K11Merge.eps_value
#print axioms FlashVerify.Lane.Head.K11Merge.ePart_eq
#print axioms FlashVerify.Lane.Head.K11Merge.tPart_eq
#print axioms FlashVerify.Lane.Head.K11Merge.canonE_polyAt
#print axioms FlashVerify.Lane.Head.K11Merge.merge_sound
#print axioms FlashVerify.Lane.Head.K11Merge.soundness_today_merge
#print axioms FlashVerify.Lane.Head.K11Merge.fitsT_w2
#print axioms FlashVerify.Lane.Head.K11Merge.fitsT_wY
#print axioms FlashVerify.Lane.Head.K11Merge.roundIn_run
#print axioms FlashVerify.Lane.Head.K11Merge.wsForkRounds_run
#print axioms FlashVerify.Lane.Head.K11Merge.hideRun_one
#print axioms FlashVerify.Lane.Head.K11Merge.pscEnds_run
#print axioms FlashVerify.Lane.Head.K11Merge.publicPart_start
#print axioms FlashVerify.Lane.Head.K11Merge.tw_tOf
#print axioms FlashVerify.Lane.Head.K11Merge.hear1_run
#print axioms FlashVerify.Lane.Head.HaLocal.begin_tie
#print axioms FlashVerify.Lane.Head.HaLocal.eval_mom3
#print axioms FlashVerify.Lane.Head.HaLocal.plainM_take
#print axioms FlashVerify.Lane.Head.HaLocal.plain_soundness
#print axioms FlashVerify.Lane.Head.HaLocal.plain_completeness
#print axioms FlashVerify.Lane.Head.HaLocal.plain_tie
#print axioms FlashVerify.Lane.Head.HaLocal.eval_momZ
#print axioms FlashVerify.Lane.Head.HaLocal.end_soundness
#print axioms FlashVerify.Lane.Head.HaLocal.end_completeness
#print axioms FlashVerify.Lane.Head.HaLocal.end_tie_spec
#print axioms FlashVerify.Lane.Head.HaLocal.endRound_tie
#print axioms FlashVerify.Lane.Head.K11Merge.tw_foldl_mul
#print axioms FlashVerify.Lane.Head.K11Merge.tw_wsEq1
#print axioms FlashVerify.Lane.Head.K11Merge.eq1_zero
#print axioms FlashVerify.Lane.Head.K11Merge.tw_onColumns
#print axioms FlashVerify.Lane.Head.K11Merge.zip_map_range
#print axioms FlashVerify.Lane.Head.K11Merge.prod_ite_filter
#print axioms FlashVerify.Lane.Head.K11Merge.prod_flatMap
#print axioms FlashVerify.Lane.Head.K11Merge.tw_wsEpsT
#print axioms FlashVerify.Lane.Head.K11Merge.prod_range_zip
#print axioms FlashVerify.Lane.Head.K11Merge.eval_one
#print axioms FlashVerify.Lane.Head.K11Merge.eval_zero
#print axioms FlashVerify.Lane.Head.K11Merge.eval_avec
#print axioms FlashVerify.Lane.Head.K11Merge.eval_bvec
#print axioms FlashVerify.Lane.Head.K11Merge.zip_fin
#print axioms FlashVerify.Lane.Head.K11Merge.zip_rep
#print axioms FlashVerify.Lane.Head.K11Merge.toE_one
#print axioms FlashVerify.Lane.Head.K11Merge.toE_zero
#print axioms FlashVerify.Lane.Head.K11Merge.eps_soundness
#print axioms FlashVerify.Lane.Head.K11Merge.eps_completeness
#print axioms FlashVerify.Lane.Head.K11Merge.merge

-- K6-D (K6HaLocal, K6HearRun, K6Hear, K6HearRow)
#print axioms FlashVerify.Lane.Head.HaLocal.eval_momP
#print axioms FlashVerify.Lane.Head.HaLocal.point_soundness
#print axioms FlashVerify.Lane.Head.HaLocal.point_completeness
#print axioms FlashVerify.Lane.Head.HaLocal.PointRounds
#print axioms FlashVerify.Lane.Head.HaLocal.point_round
#print axioms FlashVerify.Lane.Head.HaLocal.point_tie
#print axioms FlashVerify.Lane.Head.HaLocal.after_tail
#print axioms FlashVerify.Lane.Head.HaLocal.sum_tie
#print axioms FlashVerify.Lane.Head.HaLocal.eval_zipP
#print axioms FlashVerify.Lane.Head.HaLocal.eval_cell
#print axioms FlashVerify.Lane.Head.HaLocal.psum_soundness
#print axioms FlashVerify.Lane.Head.HaLocal.psum_completeness
#print axioms FlashVerify.Lane.Head.HaLocal.PointSum
#print axioms FlashVerify.Lane.Head.K6Hear.varRounds_run
#print axioms FlashVerify.Lane.Head.K6Hear.heardBy_run
#print axioms FlashVerify.Lane.Head.K6Hear.readAll_run
#print axioms FlashVerify.Lane.Head.K6Hear.leadScalars_run
#print axioms FlashVerify.Lane.Head.K6Hear.sendThenBatch_of
#print axioms FlashVerify.Lane.Head.K6Hear.hide_shown
#print axioms FlashVerify.Lane.Head.K6Hear.later_shown
#print axioms FlashVerify.Lane.Head.K6Hear.publicPart_tw
#print axioms FlashVerify.Lane.Head.K6Hear.pval_sumTo
#print axioms FlashVerify.Lane.Head.K6Hear.tw_powE
#print axioms FlashVerify.Lane.Head.K6Hear.sumcheck_run
#print axioms FlashVerify.Lane.Head.K6Hear.level_run
#print axioms FlashVerify.Lane.Head.K6Hear.squares_pval
#print axioms FlashVerify.Lane.Head.K6Hear.hear_run
#print axioms FlashVerify.Lane.Head.K6Hear.ro_of_tapeT
#print axioms FlashVerify.Lane.Head.K6Hear.trOf_ok
#print axioms FlashVerify.Lane.Head.K6Hear.given_sizes
#print axioms FlashVerify.Lane.Head.K6Hear.zip_eq
#print axioms FlashVerify.Lane.Head.K6Hear.claim_agrees
#print axioms FlashVerify.Lane.Head.K6Hear.eval_zsS
#print axioms FlashVerify.Lane.Head.K6Hear.eval_zsL
#print axioms FlashVerify.Lane.Head.K6Hear.hearC
#print axioms FlashVerify.Lane.Head.K6Hear.tS_eq
#print axioms FlashVerify.Lane.Head.K6Hear.hear_sound
#print axioms FlashVerify.Lane.Head.K6Hear.hear_soundL
#print axioms FlashVerify.Lane.Head.K6Hear.dec
#print axioms FlashVerify.Lane.Head.K6Hear.step
#print axioms FlashVerify.Lane.Head.K6Hear.row
#print axioms FlashVerify.Lane.Head.K6Hear.chunkSoundR_hear
-- K6-W: TapeLink6 discharged (K6Wire, K6WireTape, K6WireLink, K6WireSound)
#print axioms FlashVerify.Lane.Head.K6Wire.wired6
#print axioms FlashVerify.Lane.Head.K6Wire.rounds_split6
#print axioms FlashVerify.Lane.Head.K6Wire.chain6
#print axioms FlashVerify.Lane.Head.K6Wire.rounds6Soundness
#print axioms FlashVerify.Lane.Head.K6Wire.sum_chain
#print axioms FlashVerify.Lane.Head.K6Wire.tape6_of
#print axioms FlashVerify.Lane.Head.K6Wire.tlC6
#print axioms FlashVerify.Lane.Head.K6Wire.tl6Soundness
#print axioms FlashVerify.Lane.Head.K6Wire.tl6Completeness
#print axioms FlashVerify.Lane.Head.K6Wire.tapeW6
#print axioms FlashVerify.Lane.Head.K6Wire.kind_rounds6
#print axioms FlashVerify.Lane.Head.K6Wire.chunkSoundR_wired6
-- K6-D premises: entry precondition (K6Pre)
#print axioms FlashVerify.Lane.Head.K6Pre.optRel
#print axioms FlashVerify.Lane.Head.K6Pre.preCuts
#print axioms FlashVerify.Lane.Head.K6Pre.pre_one
#print axioms FlashVerify.Lane.Head.K6Pre.pre_escape
#print axioms FlashVerify.Lane.Head.K6Pre.stepOK_pre
#print axioms FlashVerify.Lane.Head.K6Pre.fwdPre_of_spec
#print axioms FlashVerify.Lane.Head.K6Pre.step_okP
#print axioms FlashVerify.Lane.Head.K6Pre.kindP
#print axioms FlashVerify.Lane.Head.K6Pre.chunkSoundP
#print axioms FlashVerify.Lane.Head.K11Wire.plain_chain
#print axioms FlashVerify.Lane.Head.K11Wire.chain_of_rows
#print axioms FlashVerify.Lane.Head.K11Wire.roots_wsOf
#print axioms FlashVerify.Lane.Head.K11Wire.roundsSoundness
#print axioms FlashVerify.Lane.Head.K11Wire.roundsCompleteness
#print axioms FlashVerify.Lane.Head.K11Wire.wired
#print axioms FlashVerify.Lane.Head.K11Wire.tapeS_plain
#print axioms FlashVerify.Lane.Head.K11Wire.tape_of
#print axioms FlashVerify.Lane.Head.K11Wire.elSoundness
#print axioms FlashVerify.Lane.Head.K11Wire.elCompleteness
#print axioms FlashVerify.Lane.Head.K11Wire.eqSoundness
#print axioms FlashVerify.Lane.Head.K11Wire.eqCompleteness
#print axioms FlashVerify.Lane.Head.K11Wire.plSoundness
#print axioms FlashVerify.Lane.Head.K11Wire.plCompleteness
#print axioms FlashVerify.Lane.Head.K11Wire.tlSoundness
#print axioms FlashVerify.Lane.Head.K11Wire.tlCompleteness
#print axioms FlashVerify.Lane.Head.K11Wire.tapeW
#print axioms FlashVerify.Lane.Head.K11Wire.soundness_today_wired

-- K11-E (K11Ensemble, ExportK11): K11's chunk on its own ensemble (closes soundness_today_wired's ens/hv/hA)
#print axioms FlashVerify.Lane.Head.K11Ensemble.lt_P
#print axioms FlashVerify.Lane.Head.K11Ensemble.chips
#print axioms FlashVerify.Lane.Head.K11Ensemble.mem_chips
#print axioms FlashVerify.Lane.Head.K11Ensemble.names0
#print axioms FlashVerify.Lane.Head.K11Ensemble.names0_nodup
#print axioms FlashVerify.Lane.Head.K11Ensemble.names_nodup
#print axioms FlashVerify.Lane.Head.K11Ensemble.chain_head
#print axioms FlashVerify.Lane.Head.K11Ensemble.hnm_chain
#print axioms FlashVerify.Lane.Head.K11Ensemble.rch
#print axioms FlashVerify.Lane.Head.K11Ensemble.rch_eq
#print axioms FlashVerify.Lane.Head.K11Ensemble.rrow
#print axioms FlashVerify.Lane.Head.K11Ensemble.roundInputOf
#print axioms FlashVerify.Lane.Head.K11Ensemble.rcomp
#print axioms FlashVerify.Lane.Head.K11Ensemble.rrow_guar
#print axioms FlashVerify.Lane.Head.K11Ensemble.addR
#print axioms FlashVerify.Lane.Head.K11Ensemble.addR_chips
#print axioms FlashVerify.Lane.Head.K11Ensemble.okB
#print axioms FlashVerify.Lane.Head.K11Ensemble.okE
#print axioms FlashVerify.Lane.Head.K11Ensemble.okP
#print axioms FlashVerify.Lane.Head.K11Ensemble.okY
#print axioms FlashVerify.Lane.Head.K11Ensemble.okV
#print axioms FlashVerify.Lane.Head.K11Ensemble.sB
#print axioms FlashVerify.Lane.Head.K11Ensemble.sE
#print axioms FlashVerify.Lane.Head.K11Ensemble.sP
#print axioms FlashVerify.Lane.Head.K11Ensemble.sY
#print axioms FlashVerify.Lane.Head.K11Ensemble.sV
#print axioms FlashVerify.Lane.Head.K11Ensemble.b1
#print axioms FlashVerify.Lane.Head.K11Ensemble.b2
#print axioms FlashVerify.Lane.Head.K11Ensemble.b3
#print axioms FlashVerify.Lane.Head.K11Ensemble.b4
#print axioms FlashVerify.Lane.Head.K11Ensemble.below
#print axioms FlashVerify.Lane.Head.K11Ensemble.below_finished
#print axioms FlashVerify.Lane.Head.K11Ensemble.below_names
#print axioms FlashVerify.Lane.Head.K11Ensemble.below_tnames
#print axioms FlashVerify.Lane.Head.K11Ensemble.chips_below
#print axioms FlashVerify.Lane.Head.K11Ensemble.name_fresh
#print axioms FlashVerify.Lane.Head.K11Ensemble.gChansM
#print axioms FlashVerify.Lane.Head.K11Ensemble.gChansK
#print axioms FlashVerify.Lane.Head.K11Ensemble.step_guar_split
#print axioms FlashVerify.Lane.Head.K11Ensemble.reader_guar
#print axioms FlashVerify.Lane.Head.K11Ensemble.rounds_guar
#print axioms FlashVerify.Lane.Head.K11Ensemble.tl_guar
#print axioms FlashVerify.Lane.Head.K11Ensemble.begin_nil
#print axioms FlashVerify.Lane.Head.K11Ensemble.plain_nil
#print axioms FlashVerify.Lane.Head.K11Ensemble.end_nil
#print axioms FlashVerify.Lane.Head.K11Ensemble.eps_nil
#print axioms FlashVerify.Lane.Head.K11Ensemble.merge_guar
#print axioms FlashVerify.Lane.Head.K11Ensemble.step_fin
#print axioms FlashVerify.Lane.Head.K11Ensemble.step_req
#print axioms FlashVerify.Lane.Head.K11Ensemble.kindK
#print axioms FlashVerify.Lane.Head.K11Ensemble.ensemble
#print axioms FlashVerify.Lane.Head.K11Ensemble.ensemble_soundness
-- K11-E plan values (K11Plan): hwk and hlab closed at the public files' values (ruling 250 follow-up)
#print axioms FlashVerify.Lane.Head.K11Plan.work_parOf
#print axioms FlashVerify.Lane.Head.K11Plan.hwk_parOf
#print axioms FlashVerify.Lane.Head.K11Plan.hlab_first
#print axioms FlashVerify.Lane.Head.K11Plan.sameForms_decide
#print axioms FlashVerify.Lane.Head.K11Plan.invKept_invF
#print axioms FlashVerify.Lane.Head.K11Plan.chunkSoundR_plan
#print axioms FlashVerify.Lane.Head.K11Ensemble.ensemble_indep
#print axioms FlashVerify.Lane.Head.K11Ensemble.chunkSoundR
#print axioms FlashVerify.Lane.Head.ExportK11.printed
#print axioms FlashVerify.Lane.Head.ExportK11.exportK11
#print axioms FlashVerify.Lane.Head.ExportK11.exported_soundness

-- RC-2 stage 2a (MerkleGrid/Facts): value facts, one theorem per Fact; JoinFact by route B
#print axioms FlashVerify.Lane.Head.MerkleGrid.vhSized
#print axioms FlashVerify.Lane.Head.MerkleGrid.vtx_inj
#print axioms FlashVerify.Lane.Head.MerkleGrid.descend
#print axioms FlashVerify.Lane.Head.MerkleGrid.pair_of_paths
#print axioms FlashVerify.Lane.Head.MerkleGrid.hashed_of_pcons
#print axioms FlashVerify.Lane.Head.MerkleGrid.tree_hashed
#print axioms FlashVerify.Lane.Head.MerkleGrid.one_facts
#print axioms FlashVerify.Lane.Head.MerkleGrid.fold_of_path
#print axioms FlashVerify.Lane.Head.MerkleGrid.copy_all
#print axioms FlashVerify.Lane.Head.MerkleGrid.cross_all
#print axioms FlashVerify.Lane.Head.MerkleGrid.valW_cons
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestGTP_of_chain
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestGTP_of_slots
#print axioms FlashVerify.Lane.Head.MerkleGrid.push
#print axioms FlashVerify.Lane.Head.MerkleGrid.pushOne
#print axioms FlashVerify.Lane.Head.MerkleGrid.opensOfOne
#print axioms FlashVerify.Lane.Head.MerkleGrid.bind
#print axioms FlashVerify.Lane.Head.MerkleGrid.unique
#print axioms FlashVerify.Lane.Head.MerkleGrid.reads
#print axioms FlashVerify.Lane.Head.MerkleGrid.join
#print axioms FlashVerify.Lane.Head.MerkleGrid.joinB
-- RC-2 stage 2a (MerkleGrid/Row): the slot constraints' meaning and completeness, on values
#print axioms FlashVerify.Lane.Head.MerkleGrid.linkV_iff
#print axioms FlashVerify.Lane.Head.MerkleGrid.hashed_of_slotOK
#print axioms FlashVerify.Lane.Head.MerkleGrid.rooted_of_slotOK
#print axioms FlashVerify.Lane.Head.MerkleGrid.pair_of_slotOK
#print axioms FlashVerify.Lane.Head.MerkleGrid.rowOK_of
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotOK_of_honest
-- RC-2 stage 2a (MerkleGrid/RowCircuit): slotC, rowC, gadget : SlotRowGadget
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotSoundness
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotCompleteness
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotC
#print axioms FlashVerify.Lane.Head.MerkleGrid.eval_slotIn
#print axioms FlashVerify.Lane.Head.MerkleGrid.rowSoundness
#print axioms FlashVerify.Lane.Head.MerkleGrid.rowCompleteness
#print axioms FlashVerify.Lane.Head.MerkleGrid.rowC
#print axioms FlashVerify.Lane.Head.MerkleGrid.gadget
-- RC-2 stage 2a (MerkleGrid/Check): a grid row backs RC-1's tree reader; measured cells
#print axioms FlashVerify.Lane.Head.MerkleGrid.opened_of_row
#print axioms FlashVerify.Lane.Head.MerkleGrid.opened13
#print axioms FlashVerify.Lane.Head.MerkleGrid.opened23
#print axioms FlashVerify.Lane.Head.MerkleGrid.cells13
#print axioms FlashVerify.Lane.Head.MerkleGrid.cells23
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotCells13
#print axioms FlashVerify.Lane.Head.MerkleGrid.slotCells23
-- RC-2 stage 2b (MerkleGrid/Facts, ReaderB, Ensemble): no cursor; route-B reader; grid table and ensemble
#print axioms FlashVerify.Lane.Head.MerkleGrid.joinF
#print axioms FlashVerify.Lane.Head.MerkleGrid.joinFB
#print axioms FlashVerify.Lane.Head.MerkleGrid.ord_le
#print axioms FlashVerify.Lane.Head.MerkleGrid.ordSoundness
#print axioms FlashVerify.Lane.Head.MerkleGrid.ordCompleteness
#print axioms FlashVerify.Lane.Head.MerkleGrid.ordC
#print axioms FlashVerify.Lane.Head.MerkleGrid.joinVec_oneMsg
#print axioms FlashVerify.Lane.Head.MerkleGrid.treeBSoundness
#print axioms FlashVerify.Lane.Head.MerkleGrid.treeBCompleteness
#print axioms FlashVerify.Lane.Head.MerkleGrid.treeBC
#print axioms FlashVerify.Lane.Head.MerkleGrid.treeB_sound
#print axioms FlashVerify.Lane.Head.MerkleGrid.treeB
#print axioms FlashVerify.Lane.Head.MerkleGrid.grid_guar
#print axioms FlashVerify.Lane.Head.MerkleGrid.grid_req
#print axioms FlashVerify.Lane.Head.MerkleGrid.reader_guar
#print axioms FlashVerify.Lane.Head.MerkleGrid.ensV
#print axioms FlashVerify.Lane.Head.MerkleGrid.ensG
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens_opened
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens13
#print axioms FlashVerify.Lane.Head.MerkleGrid.opened13B
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens23
#print axioms FlashVerify.Lane.Head.MerkleGrid.opened23B
#print axioms FlashVerify.Lane.Head.MerkleGrid.k2_channel
#print axioms FlashVerify.Lane.Head.MerkleGrid.k2_opened
#print axioms FlashVerify.Lane.Head.MerkleGrid.gK2
#print axioms FlashVerify.Lane.Head.MerkleGrid.cellsK2

-- RC-2W (MerkleGrid GenInput: the grid row's witness program, wired into gridCompT)
#print axioms FlashVerify.Lane.Head.MerkleGrid.gridInput
#print axioms FlashVerify.Lane.Head.MerkleGrid.gridCompT

-- RC-2E (MerkleGrid/ForestExport: ForestSide, the export to ForestMatch for 4.7's arm ties)
#print axioms FlashVerify.Lane.Head.MerkleGrid.pathsOK_sub
#print axioms FlashVerify.Lane.Head.MerkleGrid.pathsOK_dig
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestMatch_of_gtp
#print axioms FlashVerify.Lane.Head.MerkleGrid.present_at
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestMatchFromGrid
#print axioms FlashVerify.Lane.Head.MerkleGrid.reader_forestMatch
#print axioms FlashVerify.Lane.Head.MerkleGrid.ens_forestMatch
#print axioms FlashVerify.Lane.Head.MerkleGrid.toBA_bytesF
#print axioms FlashVerify.Lane.Head.MerkleGrid.posN_posBits
#print axioms FlashVerify.Lane.Head.MerkleGrid.pathOK_spec
#print axioms FlashVerify.Lane.Head.MerkleGrid.climb_top
#print axioms FlashVerify.Lane.Head.MerkleGrid.pathCells_toList
#print axioms FlashVerify.Lane.Head.MerkleGrid.oneB_gtp
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestSide
#print axioms FlashVerify.Lane.Head.MerkleGrid.pathOKA_eq
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestSideL_of_head
#print axioms FlashVerify.Lane.Head.MerkleGrid.forestSideL_blake2b

#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.RootsLog.digest_inj
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.rootsCut_unique
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.roots_read
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.roots_read_b2
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.roots_read_walk
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.roots_read_own
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.holds0
#print axioms FlashVerify.Lane.Head.RoundChannel.RootsRead.read0

-- RC-2W: grid witness generation (completeness side) and the grid export
#print axioms FlashVerify.Lane.Head.MerkleGrid.gridRow_proverReq
#print axioms FlashVerify.Lane.Head.MerkleGrid.gridRow_par
#print axioms FlashVerify.Lane.Head.MerkleGrid.bs_eq
#print axioms FlashVerify.Lane.Head.MerkleGrid.search_spec
#print axioms FlashVerify.Lane.Head.MerkleGrid.gridInput_par
#print axioms FlashVerify.Lane.Head.MerkleGrid.ensR_opened
#print axioms FlashVerify.Lane.Head.MerkleGrid.Export.exported_opened
#print axioms FlashVerify.Lane.Head.K7Tie.entS_iff
#print axioms FlashVerify.Lane.Head.K7Tie.k7_stepW
#print axioms FlashVerify.Lane.Head.K7Tie.tie_step
#print axioms FlashVerify.Lane.Head.K7Tie.front_ent
#print axioms FlashVerify.Lane.Head.K7Tie.front_reply
#print axioms FlashVerify.Lane.Head.K7Tie.reply_out
#print axioms FlashVerify.Lane.Head.K7Tie.finAsked_reply
#print axioms FlashVerify.Lane.Head.K7Tie.cut_reply
#print axioms FlashVerify.Lane.Head.K7Tie.erasedEq_reply
#print axioms FlashVerify.Lane.Head.K7Tie.entS_eraseForms
#print axioms FlashVerify.Lane.Head.K7Tie.erasedEq_entS
#print axioms FlashVerify.Lane.Head.K7Tie.tie_congr
#print axioms FlashVerify.Lane.Head.K7Tie.tie_erased
#print axioms FlashVerify.Lane.Head.K7Tie.tie_get
#print axioms FlashVerify.Lane.Head.K7Tie.readsTie_of_get
#print axioms FlashVerify.Lane.Head.K7Tie.hempty_of_cut
#print axioms FlashVerify.Lane.Head.K7Tie.tie_step_of_cut

-- K6-C2 (K6Front): hi0 discharged
#print axioms FlashVerify.Lane.Head.K6Front.hi0_of_front
#print axioms FlashVerify.Lane.Head.K6Front.frontNotK6_firstChain
#print axioms FlashVerify.Lane.Head.K6Front.frontNotK6_link
#print axioms FlashVerify.Lane.Head.K6Front.chunkSoundR_wired6F

-- K6-C3: hb at the guarded block (Block.guarded (kindWithJoin …)), guard fact GuardK6
#print axioms FlashVerify.Lane.Head.K6Step.guarded_rounds
#print axioms FlashVerify.Lane.Head.K6Step.guarded_place
#print axioms FlashVerify.Lane.Head.K6Step.guarded_decide_ok
#print axioms FlashVerify.Lane.Head.K6Step.guarded_decide_fail
#print axioms FlashVerify.Lane.Head.K6Step.decide_of_guarded
#print axioms FlashVerify.Lane.Head.K6Step.lookup_map_snd
#print axioms FlashVerify.Lane.Head.K6Step.mem_of_lookup
#print axioms FlashVerify.Lane.Head.K6Step.guarded_lookup
#print axioms FlashVerify.Lane.Head.K6Step.guarded_run_ok
#print axioms FlashVerify.Lane.Head.K6Step.guardK6_run
#print axioms FlashVerify.Lane.Head.K6Step.guardK6_decide
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_blockStepB
#print axioms FlashVerify.Lane.Head.K6Front.frontNotK6_linkG
#print axioms FlashVerify.Lane.Head.K6Front.getElem?_of_mapM
#print axioms FlashVerify.Lane.Head.K6Front.guarded_hear_at
#print axioms FlashVerify.Lane.Head.K6Front.hb_stored
#print axioms FlashVerify.Lane.Head.K6Guard.guardK6_of_whole
#print axioms FlashVerify.Lane.Head.K6Guard.guardK6_stored

-- K6-C2 (K6Bounds): stored bounds
#print axioms FlashVerify.Lane.Head.K6Bounds.hd0_bounds
#print axioms FlashVerify.Lane.Head.K6Bounds.hd0_bounds_stored
#print axioms FlashVerify.Lane.Head.K6Bounds.zjOf_size
#print axioms FlashVerify.Lane.Head.K6Bounds.k6_tokens_claim_laid
-- K6-C3 at the stored files (K6Stored)
#print axioms FlashVerify.Lane.Head.K6Stored.hb_storedB
#print axioms FlashVerify.Lane.Head.K6Stored.hb_at_link
#print axioms FlashVerify.Lane.Head.K6Stored.tested_rounds
#print axioms FlashVerify.Lane.Head.K6Stored.tested_claims
#print axioms FlashVerify.Lane.Head.K6Stored.tested_place
#print axioms FlashVerify.Lane.Head.K6Stored.tested_decide_ok
#print axioms FlashVerify.Lane.Head.K6Stored.chunkSoundR_wired6S
#print axioms FlashVerify.Lane.Head.K6Stored.chunkSoundR_wired6C
-- head-6: lemmas the K6 gate (ab88af91) reported unaudited
#print axioms FlashVerify.Lane.Head.K6Chunk.groupsOf_noReads
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_grouped
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_groupsOf
#print axioms FlashVerify.Lane.Head.K6Chunk.k6_noOpens
#print axioms FlashVerify.Lane.Head.K6Front.frontNotK6_of_places
#print axioms FlashVerify.Lane.Head.K6Front.kindWithJoin_kind
#print axioms FlashVerify.Lane.Head.K6Hear.elemsOf_eq
#print axioms FlashVerify.Lane.Head.K6Hear.eval_cE
#print axioms FlashVerify.Lane.Head.K6Hear.peval_cE
#print axioms FlashVerify.Lane.Head.K6Hear.ro_of_roundT
#print axioms FlashVerify.Lane.Head.K6Hear.sent_two
#print axioms FlashVerify.Lane.Head.K6Hear.toE_cV
#print axioms FlashVerify.Lane.Head.K6Hear.zt_list
#print axioms FlashVerify.Lane.Head.K6Pre.preSeq_step_none
#print axioms FlashVerify.Lane.Head.K6Pre.preSeq_step_some
#print axioms FlashVerify.Lane.Head.K6Stored.rest_setLedger
#print axioms FlashVerify.Lane.Head.K6Stored.rest_setHeard
#print axioms FlashVerify.Lane.Head.K6Stored.rest_of_k6Decided
#print axioms FlashVerify.Lane.Head.K6Stored.keptBy6_stored
#print axioms FlashVerify.Lane.Head.K6Stored.sameForms_putFork
#print axioms FlashVerify.Lane.Head.K6Stored.sameForms_setLedger
#print axioms FlashVerify.Lane.Head.K6Stored.sameForms_setHeard
#print axioms FlashVerify.Lane.Head.K6Stored.sameForms_k6Decided
#print axioms FlashVerify.Lane.Head.K6Stored.invKept6_invF
-- K6-C3: hb names no wrapper (K6Block)
#print axioms FlashVerify.Lane.Head.K6Step.k6Block_bare
#print axioms FlashVerify.Lane.Head.K6Step.K6Block.guard
#print axioms FlashVerify.Lane.Head.K6Step.k6Block_guarded
#print axioms FlashVerify.Lane.Head.K6Step.K6Block.mono
#print axioms FlashVerify.Lane.Head.K6Pre.K6RowP.mono
#print axioms FlashVerify.Lane.Head.K6Stored.k6Block_tested
#print axioms FlashVerify.Lane.Head.K6Stored.k6Block_mark
#print axioms FlashVerify.Lane.Head.K6Stored.k6_decide_unmarked
#print axioms FlashVerify.Lane.Head.K6Stored.k6Block_stored
#print axioms FlashVerify.Lane.Head.K7Lens.hempty_tie
#print axioms FlashVerify.Lane.Head.K7Lens.tie_lens
#print axioms FlashVerify.Lane.Head.K7Lens.readsTie_lift
#print axioms FlashVerify.Lane.Head.K7Lens.readsTie_of_lens
#print axioms FlashVerify.Lane.Head.K7Lens.copies_of_wraps
#print axioms FlashVerify.Lane.Head.K7Lens.k7_sound_lens

-- HeadFront (the origin step at 338, «H:1»'s front half)
#print axioms FlashVerify.Lane.Head.HeadFront.stepOK
#print axioms FlashVerify.Lane.Head.HeadFront.ensemble_soundness
#print axioms FlashVerify.Lane.Head.HeadFront.chunkSoundR
#print axioms FlashVerify.Lane.Head.HeadFrontTie.stored_groupL
#print axioms FlashVerify.Lane.Head.HeadFrontTie.stored_links
#print axioms FlashVerify.Lane.Head.HeadFrontTie.firstFront_ok
#print axioms FlashVerify.Lane.Head.HeadFrontTie.tie_front
#print axioms FlashVerify.Lane.Head.HeadFrontTie.front_first
#print axioms FlashVerify.Lane.Head.HeadFrontTie.front_sound
#print axioms FlashVerify.Lane.Head.HeadFrontTie.chunkSoundR24
#print axioms FlashVerify.Lane.Head.HeadFrontTie.front_sound24
#print axioms FlashVerify.Lane.Head.HeadFrontTie.lay_ok
#print axioms FlashVerify.Lane.Head.HeadFrontTie.head_lay_ok
#print axioms FlashVerify.Lane.Head.HeadFrontTie.laid_ok
#print axioms FlashVerify.Lane.Head.HeadFrontTie.Hand336.of_read
#print axioms FlashVerify.Lane.Head.HeadFrontTie.Hand336.ready
#print axioms FlashVerify.Lane.Head.HeadFrontTie.Hand336.front
#print axioms FlashVerify.Lane.Head.HeadFrontTie.front_sound_laid
#print axioms FlashVerify.Lane.Head.K6Start.startOk_eq
#print axioms FlashVerify.Lane.Head.K6Start.reqOk_of_req
#print axioms FlashVerify.Lane.Head.K6Start.startOk_of_req
#print axioms FlashVerify.Lane.Head.K6Start.startIn6_of_req
#print axioms FlashVerify.Lane.Head.K6Start.startIn6_of_reqOk
#print axioms FlashVerify.Lane.Head.K6Start.reqFit_shape_not_startOk
#print axioms FlashVerify.Lane.Head.K7FromFront.hhead_of_front
#print axioms FlashVerify.Lane.Head.K7FromFront.tie_of_front
#print axioms FlashVerify.Lane.Head.K7FromFront.k7_step_of_front
#print axioms FlashVerify.Lane.Head.K7FromFront.front_sound_k7
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_decide
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_ok
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_ok_own
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_planOk
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_openings
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_claims
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_after
#print axioms FlashVerify.Lane.Head.HeadOpened.h1_decide
#print axioms FlashVerify.Lane.Head.HeadOpened.h1_opened_ok

-- K6-C2 FormOK ×35: index/slot part (K6FormOK)
#print axioms FlashVerify.Lane.Head.K6FormOK.formOK_of_parts
#print axioms FlashVerify.Lane.Head.K6FormOK.formOK_iff_parts
#print axioms FlashVerify.Lane.Head.K6FormOK.kept_coefC
#print axioms FlashVerify.Lane.Head.K6FormOK.coefC_ent
#print axioms FlashVerify.Lane.Head.K6FormOK.coefC_slot
#print axioms FlashVerify.Lane.Head.K6FormOK.const_addMul
#print axioms FlashVerify.Lane.Head.K6FormOK.const_sub
#print axioms FlashVerify.Lane.Head.K6FormOK.const_add
#print axioms FlashVerify.Lane.Head.K6FormOK.const_subE
#print axioms FlashVerify.Lane.Head.K6FormOK.const_subN
#print axioms FlashVerify.Lane.Head.K6FormOK.const_addN
#print axioms FlashVerify.Lane.Head.K6FormOK.const_addE
#print axioms FlashVerify.Lane.Head.K6FormOK.left_const
#print axioms FlashVerify.Lane.Head.K6FormOK.norm29_const
#print axioms FlashVerify.Lane.Head.K6FormOK.policy4_const
#print axioms FlashVerify.Lane.Head.K6FormOK.logits2_const
#print axioms FlashVerify.Lane.Head.K6FormOK.top35
#print axioms FlashVerify.Lane.Head.K6FormOK.heardHas_mono
#print axioms FlashVerify.Lane.Head.K6FormOK.formIdx35
#print axioms FlashVerify.Lane.Head.K6FormOK.idxOK_of
#print axioms FlashVerify.Lane.Head.K6FormOK.formIdx35_hear
#print axioms FlashVerify.Lane.Head.K6FormOK.entryAt_slots
#print axioms FlashVerify.Lane.Head.K6FormOK.reads_stored
#print axioms FlashVerify.Lane.Head.K6FormOK.lettersAt_reads
#print axioms FlashVerify.Lane.Head.K6FormOK.formOK35_stored
#print axioms FlashVerify.Lane.Head.K6FormOK.k6_fact_norm_stored
#print axioms FlashVerify.Lane.Head.K6FormOK.k6_fact_policy_stored
#print axioms FlashVerify.Lane.Head.K6FormOK.k6_fact_logits_stored

-- K6-C2 HeardCoef6 from hear; HearAt6 (a) from K6's decision (K6HeardCoef)
#print axioms FlashVerify.Lane.Head.K6HeardCoef.qc_slot
#print axioms FlashVerify.Lane.Head.K6HeardCoef.qc_empty
#print axioms FlashVerify.Lane.Head.K6HeardCoef.coefC_onSlots
#print axioms FlashVerify.Lane.Head.K6HeardCoef.qc_getD
#print axioms FlashVerify.Lane.Head.K6HeardCoef.hide_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.hiddenFrom_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.heardBy_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.sumcheck_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.level_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.batch_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.heard_qc
#print axioms FlashVerify.Lane.Head.K6HeardCoef.heardCoef6_of_hearAt
#print axioms FlashVerify.Lane.Head.K6HeardCoef.forms6_of
#print axioms FlashVerify.Lane.Head.K6HeardCoef.lettersAt_heard
#print axioms FlashVerify.Lane.Head.K6HeardCoef.hearAt6_decide
#print axioms FlashVerify.Lane.Head.K6HeardCoef.forms6_decide
#print axioms FlashVerify.Lane.Head.TailHead352.weightsOut_iff
#print axioms FlashVerify.Lane.Head.TailHead352.foldsOut_iff
#print axioms FlashVerify.Lane.Head.TailHead352.countsHead_iff
#print axioms FlashVerify.Lane.Head.TailHead352.leftHead_iff

-- Behind348 (place 348 half A: k9Tests 24 + K8.lsTail)
#print axioms FlashVerify.Lane.Head.Behind348.slotT
#print axioms FlashVerify.Lane.Head.Behind348.step
#print axioms FlashVerify.Lane.Head.Behind348.stepOK
#print axioms FlashVerify.Lane.Head.Behind348.ensemble_soundness
#print axioms FlashVerify.Lane.Head.Behind348.chunkSoundR
#print axioms FlashVerify.Lane.Head.Behind348Tie.whole_lsTail
#print axioms FlashVerify.Lane.Head.Behind348Tie.testsWhere24
#print axioms FlashVerify.Lane.Head.Behind348Tie.tests_ok
#print axioms FlashVerify.Lane.Head.Behind348Tie.lsTail_ok
#print axioms FlashVerify.Lane.Head.Behind348Tie.baGet_laid
#print axioms FlashVerify.Lane.Head.Behind348Tie.behindA_sound
#print axioms FlashVerify.Lane.Head.Behind348Tie.chunkSoundREx

/-! Place 352's two readings: what K11 pins at 346, and that 348 half A keeps them.
Each has its own line: they are consumed by Batch's closing chunk, and none is reachable from a
Head soundness root (the keeping lemmas are `rfl`-level, so nothing else cites them). -/
#print axioms FlashVerify.Lane.Head.Keep352.decided_pins
#print axioms FlashVerify.Lane.Head.Keep352.laid_keeps_wo
#print axioms FlashVerify.Lane.Head.Keep352.laid_keeps_F
#print axioms FlashVerify.Lane.Head.Keep352.laid_keeps_folds
#print axioms FlashVerify.Lane.Head.Keep352.keeps_through_348

-- OpenedFrame: the head's opened frame joined onto «H:1» changes no step (14 Nov)
#print axioms FlashVerify.Lane.Head.OpenedFrame.h1_opened_head
#print axioms FlashVerify.Lane.Head.OpenedFrame.opened_blockStep
#print axioms FlashVerify.Lane.Head.OpenedFrame.joined_decide_of_le
#print axioms FlashVerify.Lane.Head.OpenedFrame.openedHead_mem
#print axioms FlashVerify.Lane.Head.OpenedFrame.openedHead_rounds
#print axioms FlashVerify.Lane.Head.OpenedFrame.openedHead_id
#print axioms FlashVerify.Lane.Head.OpenedFrame.h1Own_eq
#print axioms FlashVerify.Lane.Head.OpenedFrame.h1Front_decide
#print axioms FlashVerify.Lane.Head.OpenedFrame.k7Core_eq
-- `sameReply_refl` gets its own line: it closes the long-standing "BEq reflexivity on the reply is
-- ASSUMED, not checked" item in docs/lanes/head/opened-frame.md, so it is a result other lanes may
-- cite directly rather than reach through our roots. The remaining OpenedFrame helpers
-- (seatSame_refl, guarded_id_decide, joined_decide, joined_step, joined_blockStep,
-- roundless_andThen_step, h1_opened_blockStep) need no line: all seven are REACHABLE from the lines
-- above (constant-dependency walk, 14 Nov, head-4; docs/lanes/head/unaudited-triage.md).
#print axioms FlashVerify.Lane.Head.OpenedFrame.sameReply_refl

-- Unaudited-triage (docs/lanes/head/unaudited-triage.md, 14 Nov): the only 11 of 108 changed theorems
-- that the transitive closure of the lines above does not cover (or that are listed roots).
-- Behind348: `slot_soundness` is a tools/soundness_roots/head.txt root; reachable via slotT, but a root gets its own line.
#print axioms FlashVerify.Lane.Head.Behind348.slot_soundness
-- Behind348Tie: sibling of the audited Hand336.of_read; no audited theorem reaches it.
#print axioms FlashVerify.Lane.Head.Behind348Tie.Hand347.of_read
-- HeadOpened: rfl facts about headFrame / joined; nothing audited uses them.
#print axioms FlashVerify.Lane.Head.HeadOpened.head_opened
#print axioms FlashVerify.Lane.Head.HeadOpened.head_plan
#print axioms FlashVerify.Lane.Head.HeadOpened.opened_place
-- K6Step: the FormOK closure lemmas of the K6-C2 premise (not yet threaded into any audited theorem);
-- `lNI_one` is only ever used as a simp/rfl lemma, which leaves no constant in the proof term.
#print axioms FlashVerify.Lane.Head.K6Step.formOK_empty
#print axioms FlashVerify.Lane.Head.K6Step.formOK_ofConst
#print axioms FlashVerify.Lane.Head.K6Step.formOK_scale
#print axioms FlashVerify.Lane.Head.K6Step.formOK_sub
#print axioms FlashVerify.Lane.Head.K6Step.idxOK_of_formOK
#print axioms FlashVerify.Lane.Head.K6Step.lNI_one

/-! A `tools/soundness_roots/head.txt` ROOT that had no line of its own: `K7Chunk` is a root module
and `stepSoundness` matches the closure tool's `isRootName`, so a line is required by the (a) rule
regardless of reachability. Found by the 108-triage worker outside the 108 (it is unchanged against
main, so the gate's changed-theorem warning could not surface it). A sweep of all 22 root modules
found this to be the ONLY such root. -/
#print axioms FlashVerify.Lane.Head.K7Chunk.stepSoundness

/-! The shared per-word identity, stated in `Contract/Repr.lean` for three lanes (lead's ruling). It
is consumed by Prox and arm-ties, so it needs its own line by the (b) rule. -/
#print axioms FlashVerify.Contract.okE_ofTriple_iff
#print axioms FlashVerify.Contract.pW_val

/-! `Canonical`'s draws half from the draw rules (14 Nov, head-4): no current consumer (nothing
instantiates `Canonical` yet), so each gets a line. Rests on upstream `Keeps.Pend.drawRound_ok`. -/
#print axioms FlashVerify.Lane.Head.RoundChannel.okE_ofTriple_of_fld
#print axioms FlashVerify.Lane.Head.RoundChannel.readRound_drawn_ok
#print axioms FlashVerify.Lane.Head.RoundChannel.readRounds_drawn_ok
#print axioms FlashVerify.Lane.Head.RoundChannel.canonical_of_readRounds
#print axioms FlashVerify.Lane.Head.RoundChannel.canonical_noDigest_of_readRounds

/-! `ent` constant along `q7` (4.4's draft, checked here): input to 4.4's `Join.Lens.ofDerived`,
which is not on this branch, so no consumer here yet. -/
#print axioms FlashVerify.Lane.Head.K7Tie.q7_runFrom_ent
#print axioms FlashVerify.Lane.Head.K7Tie.q7_segment_ent

/-! K6's hearing at READ rounds (14 Nov, head-4): `hearAt6_decide`/`forms6_decide` composed with K6's
read, draws half discharged. No consumer yet, so each gets a line. -/
#print axioms FlashVerify.Lane.Head.K6HearRead.hearAt6_read
#print axioms FlashVerify.Lane.Head.K6HearRead.forms6_read
#print axioms FlashVerify.Lane.Head.K6HearRead.hearAt6_room

/-! The `canonicalWord` gadget (`Contract/CanonicalWord.lean`, lead's assignment 14 Nov): body and
soundness for Head's reader and Prox's open circuits. No instance yet, so each gets a line. -/
#print axioms FlashVerify.Contract.isFieldWord_iff
#print axioms FlashVerify.Contract.isFieldWord_of_drawL
#print axioms FlashVerify.Contract.colOk_of_drawL
#print axioms FlashVerify.Contract.CanonicalWord
#print axioms FlashVerify.Contract.CanonicalWordL

/-! Opt-in tree reader with `CanonicalWordL` on each opened column word (`RoundChannel/TreeCanon.lean`, 14 Nov); no consumer yet, so each gets a line. -/
#print axioms FlashVerify.Lane.Head.RoundChannel.SlotWords
#print axioms FlashVerify.Lane.Head.RoundChannel.slotCanonMain
#print axioms FlashVerify.Lane.Head.RoundChannel.slotCanonSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.slotCanonCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.slotCanonC
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCanonMain
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCanonSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCanonCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCanonC
#print axioms FlashVerify.Lane.Head.RoundChannel.treeCanon_words
-- RC-1 start from cells (RoundChannel/SlotStart): slot, tree and route-B rows with the leaf start in cells, bridges, meaning
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSMain
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSElaborated
#print axioms FlashVerify.Lane.Head.RoundChannel.SlotSpecS
#print axioms FlashVerify.Lane.Head.RoundChannel.SlotPAS
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSC
#print axioms FlashVerify.Lane.Head.RoundChannel.slotSpecS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.slotPAS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.slotsPAS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.eval_slotInS
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSMain
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSElaborated
#print axioms FlashVerify.Lane.Head.RoundChannel.TreeSpecS
#print axioms FlashVerify.Lane.Head.RoundChannel.TreePAS
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSC
#print axioms FlashVerify.Lane.Head.RoundChannel.treeSpecS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.treePAS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.eval_slotInB
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSMain
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSElaborated
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSSoundness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSCompleteness
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSC
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBSpecS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBPAS_iff
#print axioms FlashVerify.Lane.Head.RoundChannel.treeS_sound
#print axioms FlashVerify.Lane.Head.RoundChannel.treeBS_sound
#print axioms FlashVerify.Lane.Head.RoundChannel.leaf_ofS
#print axioms FlashVerify.Lane.Head.RoundChannel.leaf_cmpS
