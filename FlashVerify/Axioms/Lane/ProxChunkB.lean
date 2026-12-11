import FlashVerify.Lane.Prox.K12ChunkRead
import FlashVerify.Lane.Prox.K12ChunkBase
import FlashVerify.Lane.Prox.K12ChunkBaseRead
import FlashVerify.Lane.Prox.K12ChunkBaseCommit
import FlashVerify.Lane.Prox.K12ChunkCells
import FlashVerify.Lane.Prox.K12ChunkFold
import FlashVerify.Lane.Prox.K12ChunkFoldHistory
import FlashVerify.Lane.Prox.K12ChunkPending
import FlashVerify.Lane.Prox.K12ChunkReaderSeq
import FlashVerify.Lane.Prox.K12ChunkRoots
import FlashVerify.Lane.Prox.K12ChunkRootWrite
import FlashVerify.Lane.Prox.K12BaseClaim
import FlashVerify.Lane.Prox.K12BatchRead
import FlashVerify.Lane.Prox.K12StageClaim
import FlashVerify.Lane.Prox.K12StageGuards
import FlashVerify.Lane.Prox.K12PsiProduct
import FlashVerify.Lane.Prox.K12Coins
import FlashVerify.Lane.Prox.K12CoinCheck
import FlashVerify.Lane.Prox.K12CoinTie

/-! Axiom audit: K12 chunk reading, base, fold, pending, roots, stage claim and coins (`prox/k12c-land` G1,
landed as one additive set; Lead 5 ruling 188 Q3, Gate A1). Full names. 100 public theorems of 19
modules (two of them, `K12ChunkCells` and `K12ChunkFoldHistory`, declare none and are imported for
coverage of their definitions' builds). Deliberately NOT here: `K12Chunk`, `K12ChunkCarry`,
`K12ChunkStageRel` (they need k12c-land's `K12Boundary` rewrite, a statement change; Gate A2, separate). -/

#print axioms FlashVerify.Lane.Prox.K12ChunkRead.round_read
#print axioms FlashVerify.Lane.Prox.K12ChunkRead.round_exec
#print axioms FlashVerify.Lane.Prox.K12ChunkRead.round_ready
#print axioms FlashVerify.Lane.Prox.K12ChunkRead.open_sound
#print axioms FlashVerify.Lane.Prox.K12ChunkRead.own_root
#print axioms FlashVerify.Lane.Prox.K12ChunkBase.guarded_base_of_spec
#print axioms FlashVerify.Lane.Prox.K12ChunkBase.base_step_of_spec
#print axioms FlashVerify.Lane.Prox.K12ChunkBase.base_step_of_circuit
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseRead.read_chain
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseRead.ready
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseRead.commit_read
#print axioms FlashVerify.Lane.Prox.K12ChunkBaseCommit.base_readPart
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.decodeWord_value
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.decodeE_value
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.eval_word_at
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.start_claim
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.round_claim
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.start_read
#print axioms FlashVerify.Lane.Prox.K12ChunkFold.round_read
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.vector_six
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.vector_one
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.round_heard
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.decode_root_prefix
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.epsilon_heard
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.readChain_append
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.rounds_append
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.prefix_start
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.prefix_round
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.prefix_exec
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.groups_empty
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.reader_ready
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.foldD_of_rounds
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.commit_step
#print axioms FlashVerify.Lane.Prox.K12ChunkPending.commit_read
#print axioms FlashVerify.Lane.Prox.K12ChunkReaderSeq.segment_of_spec
#print axioms FlashVerify.Lane.Prox.K12ChunkRoots.digest
#print axioms FlashVerify.Lane.Prox.K12ChunkRootWrite.prefix_set
#print axioms FlashVerify.Lane.Prox.K12ChunkRootWrite.holds
#print axioms FlashVerify.Lane.Prox.K12ChunkRootWrite.prefixWords_values
#print axioms FlashVerify.Lane.Prox.K12ChunkRootWrite.single_root
#print axioms FlashVerify.Lane.Prox.K12ChunkRootWrite.holds_of_round
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.ClaimEnd.of_entries
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.dense_canonical
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.dense_of_claim
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.claim_c_of_claim
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.claimAt_of_claim
#print axioms FlashVerify.Lane.Prox.K12BaseClaim.guarded_base_of_claim
#print axioms FlashVerify.Lane.Prox.K12BatchRead.batch_read
#print axioms FlashVerify.Lane.Prox.K12BatchRead.sum_map_zero
#print axioms FlashVerify.Lane.Prox.K12BatchRead.mainSum_one_form
#print axioms FlashVerify.Lane.Prox.K12BatchRead.form_carry
#print axioms FlashVerify.Lane.Prox.K12BatchRead.behind_read
#print axioms FlashVerify.Lane.Prox.K12BatchRead.guards_left
#print axioms FlashVerify.Lane.Prox.K12BatchRead.tied_behind
#print axioms FlashVerify.Lane.Prox.K12BatchRead.tied_behind_stage
#print axioms FlashVerify.Lane.Prox.K12StageClaim.reads_all
#print axioms FlashVerify.Lane.Prox.K12StageClaim.valAll_add
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_step
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_move
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_moves
#print axioms FlashVerify.Lane.Prox.K12StageClaim.read_plus
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_plus
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_end
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_zero
#print axioms FlashVerify.Lane.Prox.K12StageClaim.runAll_append
#print axioms FlashVerify.Lane.Prox.K12StageClaim.guards_append
#print axioms FlashVerify.Lane.Prox.K12StageClaim.switchLift_eq
#print axioms FlashVerify.Lane.Prox.K12StageClaim.carry_eq
#print axioms FlashVerify.Lane.Prox.K12StageClaim.tied_stage
#print axioms FlashVerify.Lane.Prox.K12StageGuards.safe_vars
#print axioms FlashVerify.Lane.Prox.K12StageGuards.fixOk_of_safe
#print axioms FlashVerify.Lane.Prox.K12StageGuards.guards_stage
#print axioms FlashVerify.Lane.Prox.K12StageGuards.guards_base
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.move_val
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.psi_recipe
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.read_ofTensor
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.psi_product
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.psi_generator
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.recipe_folds
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.recipe_append
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.fits_append
#print axioms FlashVerify.Lane.Prox.K12PsiProduct.psi_settle
#print axioms FlashVerify.Lane.Prox.K12Coins.shift_lead
#print axioms FlashVerify.Lane.Prox.K12Coins.shift_next
#print axioms FlashVerify.Lane.Prox.K12Coins.element_inj
#print axioms FlashVerify.Lane.Prox.K12Coins.recOf_inj
#print axioms FlashVerify.Lane.Prox.K12Coins.stageAt_inj
#print axioms FlashVerify.Lane.Prox.K12Coins.stageAt_inj_all
#print axioms FlashVerify.Lane.Prox.K12Coins.recOf_congr
#print axioms FlashVerify.Lane.Prox.K12Coins.eAt_congr
#print axioms FlashVerify.Lane.Prox.K12Coins.drawn_eq_stageAt
#print axioms FlashVerify.Lane.Prox.K12CoinCheck.cellEq_soundness
#print axioms FlashVerify.Lane.Prox.K12CoinCheck.cellEq_completeness
#print axioms FlashVerify.Lane.Prox.K12CoinCheck.stage_of_check
#print axioms FlashVerify.Lane.Prox.K12CoinCheck.stageCheck_spec
#print axioms FlashVerify.Lane.Prox.K12CoinTie.stage_hco
#print axioms FlashVerify.Lane.Prox.K12CoinTie.stage_meets
#print axioms FlashVerify.Lane.Prox.K12CoinTie.stage_tied
#print axioms FlashVerify.Lane.Prox.K12CoinTie.stage_chunk
#print axioms FlashVerify.Lane.Prox.K12CoinTie.bat_eq
