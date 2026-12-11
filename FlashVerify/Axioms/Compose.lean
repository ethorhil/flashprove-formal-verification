import FlashVerify.Compose.Laws
import FlashVerify.Compose.StateBytes
import FlashVerify.Round.Psc
import FlashVerify.Compose.Exit
import FlashVerify.Log.Absorb
import FlashVerify.Log.Split
import FlashVerify.Front.NonArm

/-! Axiom audit, step 4.3 composition (`Compose.*`, `Round.Psc`, `Log.*`). -/

/-! Step 4.3 composition laws (`FlashVerify.Compose.Laws`) and canonical state bytes (`Compose.StateBytes`). -/
#print axioms FlashVerify.Compose.roundsFit_length
#print axioms FlashVerify.Compose.step_append
#print axioms FlashVerify.Compose.steps_append
#print axioms FlashVerify.Compose.foldBlocks_of_steps
#print axioms FlashVerify.Compose.chainAt_of_steps
#print axioms FlashVerify.Compose.withEmptySealRound_of
#print axioms FlashVerify.Compose.runFrom_blocksSeq
#print axioms FlashVerify.Compose.steps_of_runs
#print axioms FlashVerify.Compose.chainAt_of_runs
#print axioms FlashVerify.Compose.claimSeq_runs_iff
#print axioms FlashVerify.Compose.afterSeq_runs_iff
#print axioms FlashVerify.Compose.blockStep_roundless
#print axioms FlashVerify.Compose.runBehind_of
#print axioms FlashVerify.Compose.link_steps
#print axioms FlashVerify.Compose.steps_map_bare
#print axioms FlashVerify.Compose.steps_flatMap
#print axioms FlashVerify.Compose.chain_steps
#print axioms FlashVerify.Compose.lift_frame
#print axioms FlashVerify.Compose.lift_blockStep
#print axioms FlashVerify.Compose.steps_keeps
#print axioms FlashVerify.Compose.one_run_of_fold
#print axioms FlashVerify.Compose.run_of_steps
#print axioms FlashVerify.Compose.stateBytesCanon_size
#print axioms FlashVerify.Compose.stateBytesCanon_inj
#print axioms FlashVerify.Compose.stateBytesFor

/-! Step 4.3 shared sumcheck round gadget (`FlashVerify.Round.Psc`). -/
#print axioms FlashVerify.Round.tw_add
#print axioms FlashVerify.Round.tw_mul
#print axioms FlashVerify.Round.round_tie
#print axioms FlashVerify.Round.polyM_eq
#print axioms FlashVerify.Round.dotM_eq
#print axioms FlashVerify.Round.getD_ins
#print axioms FlashVerify.Round.round_soundness
#print axioms FlashVerify.Round.round_completeness
#print axioms FlashVerify.Round.round_localLength
#print axioms FlashVerify.Round.round_spec_tie
#print axioms FlashVerify.Round.pscSeq_step_of_spec

/-! Step 4.3 exit: BlockToy and the real K7 block through the laws (`FlashVerify.Compose.Exit`). -/
#print axioms FlashVerify.Compose.Exit.a_claims
#print axioms FlashVerify.Compose.Exit.a_batch
#print axioms FlashVerify.Compose.Exit.a_behind
#print axioms FlashVerify.Compose.Exit.chain1
#print axioms FlashVerify.Compose.Exit.chain2
#print axioms FlashVerify.Compose.Exit.chain3
#print axioms FlashVerify.Compose.Exit.toy_run
#print axioms FlashVerify.Compose.Exit.reply_step
#print axioms FlashVerify.Compose.Exit.reply_frame
#print axioms FlashVerify.Compose.Exit.reply_chain
#print axioms FlashVerify.Front.encF_eq
#print axioms FlashVerify.Front.idHash_eq
#print axioms FlashVerify.Front.Gates.fastStepsT_front
#print axioms FlashVerify.Front.Gates.fastStepsT_laid
#print axioms FlashVerify.Front.stepsFAt_front
#print axioms FlashVerify.Front.front_of
#print axioms FlashVerify.Front.buildOk_iff
#print axioms FlashVerify.Front.buildOk_stored
#print axioms FlashVerify.Front.idOk_stored

/-! Step 4.3 side-log gadgets (`FlashVerify.Log.Absorb`, contract.md section 14). -/
#print axioms FlashVerify.Log.absorb_value
#print axioms FlashVerify.Log.CellWord.soundness
#print axioms FlashVerify.Log.CellWord.completeness
#print axioms FlashVerify.Log.Absorb.achain
#print axioms FlashVerify.Log.Absorb.soundness
#print axioms FlashVerify.Log.Absorb.completeness
#print axioms FlashVerify.Log.absorb_localLength
#print axioms FlashVerify.Log.readSeq_runs_iff
#print axioms FlashVerify.Log.read_step_of_spec

/-! Step 4.3 compact carried state with side logs (`FlashVerify.Log.Split`, contract.md 14.2). -/
#print axioms FlashVerify.Log.chunks10_flatten
#print axioms FlashVerify.Log.streamOf_inj
#print axioms FlashVerify.Log.cellsE_flat_inj
#print axioms FlashVerify.Log.splitOf
#print axioms FlashVerify.Log.pscSeqL_step_of_spec
#print axioms FlashVerify.Log.roundCompact_inj
#print axioms FlashVerify.Log.roundSplit
#print axioms FlashVerify.Log.roundCut_size
#print axioms FlashVerify.Log.roundLogState
#print axioms FlashVerify.Log.logDigestC_eq
