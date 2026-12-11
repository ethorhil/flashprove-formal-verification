import FlashVerify.Lane.Lookup.K3Place
import FlashVerify.Lane.Lookup.K8Rng
import FlashVerify.Lane.Lookup.K8Decide
import FlashVerify.Lane.Lookup.K3Prod
import FlashVerify.Lane.Lookup.K3Parts
import FlashVerify.Lane.Lookup.K3Open
import FlashVerify.Lane.Lookup.K3Bits
import FlashVerify.Lane.Lookup.K8Word
import FlashVerify.Lane.Lookup.K3Keys
import FlashVerify.Lane.Lookup.K3Table
import FlashVerify.Lane.Lookup.K3Bridge
import FlashVerify.Lane.Lookup.K8Col
import FlashVerify.Lane.Lookup.K8Call
import FlashVerify.Lane.Lookup.K8Consumer
import FlashVerify.Lane.Lookup.K3LeavesClose
import FlashVerify.Lane.Lookup.K3Claims
import FlashVerify.Lane.Lookup.K8Claims
import FlashVerify.Lane.Lookup.K3Log
import FlashVerify.Lane.Lookup.K8Routing
import FlashVerify.Lane.Lookup.K3Chunk
import FlashVerify.Lane.Lookup.K3ChunkExport
import FlashVerify.Lane.Lookup.K3Duty
import FlashVerify.Lane.Lookup.K3DutyB
import FlashVerify.Lane.Lookup.K8SelfCompose
import FlashVerify.Lane.Lookup.K8Arith
import FlashVerify.Lane.Lookup.K3Skel
import FlashVerify.Lane.Lookup.K8SecondRows
import FlashVerify.Lane.Lookup.K8CutD
import FlashVerify.Lane.Lookup.K3ForK4
import FlashVerify.Lane.Lookup.K8DoorRows
import FlashVerify.Lane.Lookup.K8FormsOrder
import FlashVerify.Lane.Lookup.K8Geometric
import FlashVerify.Lane.Lookup.K8Quad
import FlashVerify.Lane.Lookup.K3LayRoom
import FlashVerify.Lane.Lookup.K3LaySpec
import FlashVerify.Lane.Lookup.K3SeatCensus
import FlashVerify.Lane.Lookup.K3LayOwes
import FlashVerify.Lane.Lookup.K3LaySeat
import FlashVerify.Lane.Lookup.K3LayRefine
import FlashVerify.Lane.Lookup.K3SeatTie
import FlashVerify.Lane.Lookup.K3LayCourse
import FlashVerify.Lane.Lookup.K3LayFinish
import FlashVerify.Lane.Lookup.K3HeadPlan
import FlashVerify.Lane.Lookup.K3EdgeEntry
import FlashVerify.Lane.Lookup.K3LayLift
import FlashVerify.Lane.Lookup.K9LinkTests
import FlashVerify.Lane.Lookup.K9RunBehind
import FlashVerify.Lane.Lookup.K9LsKeep
import FlashVerify.Lane.Lookup.K3ChunkHead
import FlashVerify.Lane.Lookup.K3ExitNs
import FlashVerify.Lane.Lookup.ArmLemmaQ

-- K8-7g: exact iterator, piece/plane rows and shared-source assertions.
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.getD_segment
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.route_select
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.piece_routes_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.weightRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.runPlan_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.productRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.zeroRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.pieceKa_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.pieceRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.pieceHeld_upstream
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.piece_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.piece_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.piece_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.add_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.sub_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.mul_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.scale_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.word_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.scaleTerm_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.runRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.plainRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.onesRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.termsWord_extract
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.rowRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.scaledRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planesRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planesHeld_upstream
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planes_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planes_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planes_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.coord_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.route_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.route_segment
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.routes_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.cons_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.cons_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.circuit_spec
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.circuit_assumptions
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.holds_append
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.holds_flatMap
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.holds_equal
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.holds_nonzero
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.equal_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.nonzero_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.value_rename
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.literal_zero_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.literal_one_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.termsWord_size
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.termsWord_getD
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.termsWord_set
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.fillTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.startTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.valueTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.nextTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.valuesLoop_all
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.fold_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.kappaTerm_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.eqPlainTerm_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.compiled

#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.leaf_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.eval_addV
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.eval_subV
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.binary_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.binary_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.circuit_spec
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.circuit_assumptions
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.circuit_requirements
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.finish_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.finish_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.assert_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.assert_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.value_pow
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.readE_same
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.word_value
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.fold_value
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.read_fold_mul
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.eqTerm_value
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.points_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.points_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.beq_read
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.points_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.product_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.product_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.powers_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.powers_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.powers_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.rk_iff_components
#print axioms FlashVerify.Lane.Lookup.K8Claims.Second.consume_of_second_rows

-- K8-7e: complete first self-test, with deterministic upstream array reads.
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.allFrom_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.guard_next_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.first_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_empty
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_join
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_collect
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_interval
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_single
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_units
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_digits
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_linked
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_planes
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_symbols
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_selfPlan
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.nonzero_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.toE_readExt
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.same_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.same_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.list_nonzero_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.array_reads_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.spec_iff_selfTest
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.consume_of_self_rows

-- K8-7c: direct array routes and the tie-right multiplication order.
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedEq_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedEq_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedDifferent_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedDifferent_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedMul_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.routedMul_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.right_div_lt
#print axioms FlashVerify.Lane.Lookup.K8Claims.right_product

-- K8-7: bypass ledger, same-pass semantics and column arithmetic.
#print axioms FlashVerify.Lane.Lookup.K8Claims.claim_lookup
#print axioms FlashVerify.Lane.Lookup.K8Claims.runFact
#print axioms FlashVerify.Lane.Lookup.K8Claims.bypass_fact
#print axioms FlashVerify.Lane.Lookup.K8Claims.bypass_no_cells
#print axioms FlashVerify.Lane.Lookup.K8Claims.pos_holds_invR
#print axioms FlashVerify.Lane.Lookup.K8Claims.bypass_step
#print axioms FlashVerify.Lane.Lookup.K8Claims.channel_claims
#print axioms FlashVerify.Lane.Lookup.K8Claims.bypass_completes
#print axioms FlashVerify.Lane.Lookup.K8Claims.claim_phase
#print axioms FlashVerify.Lane.Lookup.K8Claims.decoded_fact
#print axioms FlashVerify.Lane.Lookup.K8Claims.lsTail_run
#print axioms FlashVerify.Lane.Lookup.K8Claims.lsTail_recipe
#print axioms FlashVerify.Lane.Lookup.K8Claims.tests_run
#print axioms FlashVerify.Lane.Lookup.K8Claims.lsTail_fact
#print axioms FlashVerify.Lane.Lookup.K8Claims.tests_fact
#print axioms FlashVerify.Lane.Lookup.K8Claims.whole_sites
#print axioms FlashVerify.Lane.Lookup.K8Claims.atRecord_run
#print axioms FlashVerify.Lane.Lookup.K8Claims.gatherAdd_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.addList_append
#print axioms FlashVerify.Lane.Lookup.K8Claims.finish_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.consume_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.tests_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.if_error_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.rkSelfTest_ties
#print axioms FlashVerify.Lane.Lookup.K8Claims.tritAt_trit
#print axioms FlashVerify.Lane.Lookup.K8Claims.matrix_trit
#print axioms FlashVerify.Lane.Lookup.K8Claims.sumAgain_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.sumAgain_foldColumn
#print axioms FlashVerify.Lane.Lookup.K8Claims.sumAgain_recipe
#print axioms FlashVerify.Lane.Lookup.K8Claims.addCell_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.column_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.column_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.canonE_ok
#print axioms FlashVerify.Lane.Lookup.K8Claims.sumAgain_canon
#print axioms FlashVerify.Lane.Lookup.K8Claims.column_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.allFrom_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.again_recipe
#print axioms FlashVerify.Lane.Lookup.K8Claims.consumer_again
#print axioms FlashVerify.Lane.Lookup.K8Claims.tieWeightsHeld_of_columns
#print axioms FlashVerify.Lane.Lookup.K8Claims.column_size

/-! Axiom audit, lane Lookup (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

-- K3-5 (FlashVerify/Lane/Lookup/K3Prod.lean)
#print axioms FlashVerify.Lane.Lookup.K3Prod.ownSlots_level
#print axioms FlashVerify.Lane.Lookup.K3Prod.hidingAt_d3
#print axioms FlashVerify.Lane.Lookup.K3Prod.readAll_shape
#print axioms FlashVerify.Lane.Lookup.K3Prod.level_eq
#print axioms FlashVerify.Lane.Lookup.K3Prod.layBack_size
#print axioms FlashVerify.Lane.Lookup.K3Prod.layBack_get
#print axioms FlashVerify.Lane.Lookup.K3Prod.run_succ
#print axioms FlashVerify.Lane.Lookup.K3Prod.run_iff
#print axioms FlashVerify.Lane.Lookup.K3Prod.level_r_size
#print axioms FlashVerify.Lane.Lookup.K3Prod.run_point_size

-- K3-2 (FlashVerify/Lane/Lookup/K3Parts.lean)
#print axioms FlashVerify.Lane.Lookup.K3Parts.sumV_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.drawsV_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.drawV_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.owe_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.must_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.step_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.partsV_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.partsRun_next
#print axioms FlashVerify.Lane.Lookup.K3Parts.tieFold_eq
#print axioms FlashVerify.Lane.Lookup.K8Word.powers_soundness
#print axioms FlashVerify.Lane.Lookup.K8Word.powers_completeness
#print axioms FlashVerify.Lane.Lookup.K8Word.group_soundness
#print axioms FlashVerify.Lane.Lookup.K8Word.group_completeness
#print axioms FlashVerify.Lane.Lookup.K8Word.groupValue_eq
#print axioms FlashVerify.Lane.Lookup.K8Word.grouped_eq
#print axioms FlashVerify.Lane.Lookup.K8Word.eval_groupInput
#print axioms FlashVerify.Lane.Lookup.K8Word.combine
#print axioms FlashVerify.Lane.Lookup.K8Word.bit_eval
#print axioms FlashVerify.Lane.Lookup.K8Word.soundness
#print axioms FlashVerify.Lane.Lookup.K8Word.completeness
#print axioms FlashVerify.Lane.Lookup.K8Word.read_signed
#print axioms FlashVerify.Lane.Lookup.K8Word.foldColumn_eq
#print axioms FlashVerify.Lane.Lookup.K8Word.coeff_wordBits
#print axioms FlashVerify.Lane.Lookup.K8Word.signCoeff_tritAt
#print axioms FlashVerify.Lane.Lookup.K8Word.wordSum_foldColumn
#print axioms FlashVerify.Lane.Lookup.K8Word.foldSums_word
#print axioms FlashVerify.Lane.Lookup.K8Word.wordTrits_eq
#print axioms FlashVerify.Lane.Lookup.K8Word.spec_foldColumn
#print axioms FlashVerify.Lane.Lookup.K8Word.spec_foldSums
#print axioms FlashVerify.Lane.Lookup.K3Parts.tieRun_next
#print axioms FlashVerify.Lane.Lookup.K3Parts.tieV_eq
#print axioms FlashVerify.Lane.Lookup.K3Parts.tieV_next

-- K8-1
#print axioms FlashVerify.Lane.Lookup.K8Rng.ff_spec
#print axioms FlashVerify.Lane.Lookup.K8Rng.ff_first
#print axioms FlashVerify.Lane.Lookup.K8Rng.queryW_chain_eq_next0
#print axioms FlashVerify.Lane.Lookup.K8Rng.call_of_rho
-- K8-6
#print axioms FlashVerify.Lane.Lookup.K8Decide.decide_one
#print axioms FlashVerify.Lane.Lookup.K8Decide.decide_refuses
#print axioms FlashVerify.Lane.Lookup.K8Decide.decide_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Decide.decide_trits_only
#print axioms FlashVerify.Lane.Lookup.K8Decide.decide_not_one

-- K3-4 (FlashVerify/Lane/Lookup/K3Open.lean)
#print axioms FlashVerify.Lane.Lookup.K3Open.readAll_open_values
#print axioms FlashVerify.Lane.Lookup.K3Open.openV_eq

-- K3-7 (FlashVerify/Lane/Lookup/K3Bits.lean)
#print axioms FlashVerify.Lane.Lookup.K3Bits.bitsCall_shapeOk
#print axioms FlashVerify.Lane.Lookup.K3Bits.bitsCall_ownSlots
#print axioms FlashVerify.Lane.Lookup.K3Bits.bitsCall_hiding
#print axioms FlashVerify.Lane.Lookup.K3Bits.bits_eq
#print axioms FlashVerify.Lane.Lookup.K3Bits.quietLook_iff
#print axioms FlashVerify.Lane.Lookup.K3Bits.quietDigits_iff
#print axioms FlashVerify.Lane.Lookup.K3Bits.quietHead_ok

-- K3-3 (FlashVerify/Lane/Lookup/K3Keys.lean)
#print axioms FlashVerify.Lane.Lookup.K3Keys.keysV_iff
#print axioms FlashVerify.Lane.Lookup.K3Keys.keysV_runs
#print axioms FlashVerify.Lane.Lookup.K3Keys.keys_length
#print axioms FlashVerify.Lane.Lookup.K3Keys.keys_point_size

-- K3-6 (FlashVerify/Lane/Lookup/K3Table.lean)
#print axioms FlashVerify.Lane.Lookup.K3Table.tableRun_iff
#print axioms FlashVerify.Lane.Lookup.K3Table.table_point_size
#print axioms FlashVerify.Lane.Lookup.K3Table.cT_succ
#print axioms FlashVerify.Lane.Lookup.K3Table.eqTabStep_size
#print axioms FlashVerify.Lane.Lookup.K3Table.eqTab_fold_size
#print axioms FlashVerify.Lane.Lookup.K3Table.eqTab_size
#print axioms FlashVerify.Lane.Lookup.K3Table.leafVars_length
#print axioms FlashVerify.Lane.Lookup.K3Table.leafVars_get
#print axioms FlashVerify.Lane.Lookup.K3Table.leaf_of_place

-- K8-3
#print axioms FlashVerify.Lane.Lookup.K8Col.soundness
#print axioms FlashVerify.Lane.Lookup.K8Col.completeness
#print axioms FlashVerify.Lane.Lookup.K8Col.isZeroE_false
#print axioms FlashVerify.Lane.Lookup.K8Col.spec_isZeroE
#print axioms FlashVerify.Lane.Lookup.K8Col.readEnts_flag
#print axioms FlashVerify.Lane.Lookup.K8Col.readEnts_noneIsZero
#print axioms FlashVerify.Lane.Lookup.K8Col.readEnts_nonzero

-- K8-4
#print axioms FlashVerify.Lane.Lookup.K8Call.map_append_bits
#print axioms FlashVerify.Lane.Lookup.K8Call.bits_soundness
#print axioms FlashVerify.Lane.Lookup.K8Call.bits_completeness
#print axioms FlashVerify.Lane.Lookup.K8Call.word_soundness
#print axioms FlashVerify.Lane.Lookup.K8Call.word_complete_of
#print axioms FlashVerify.Lane.Lookup.K8Call.word_completeness
#print axioms FlashVerify.Lane.Lookup.K8Call.column_combine
#print axioms FlashVerify.Lane.Lookup.K8Call.column_soundness
#print axioms FlashVerify.Lane.Lookup.K8Call.column_completeness
#print axioms FlashVerify.Lane.Lookup.K8Call.columnValue_tritsOf
#print axioms FlashVerify.Lane.Lookup.K8Call.eval_halfWords
#print axioms FlashVerify.Lane.Lookup.K8Call.soundness
#print axioms FlashVerify.Lane.Lookup.K8Call.completeness
#print axioms FlashVerify.Lane.Lookup.K8Call.halfWords_toList
#print axioms FlashVerify.Lane.Lookup.K8Call.block_eq
#print axioms FlashVerify.Lane.Lookup.K8Call.blockWords_wordsBA
#print axioms FlashVerify.Lane.Lookup.K8Call.spec_tritsOf_wordAt_block

-- K3-7b (FlashVerify/Lane/Lookup/K3Bridge.lean)
#print axioms FlashVerify.Lane.Lookup.K3Bridge.key_hear
#print axioms FlashVerify.Lane.Lookup.K3Bridge.key_hear_planOk
#print axioms FlashVerify.Lane.Lookup.K3Bridge.toHeard_iff
#print axioms FlashVerify.Lane.Lookup.K3Bridge.toHeard_leavesA
#print axioms FlashVerify.Lane.Lookup.K3Bridge.toHeard_carries
#print axioms FlashVerify.Lane.Lookup.K3Bridge.toHeard_leavesA_place
#print axioms FlashVerify.Lane.Lookup.K3Bridge.keyLeaf_eq
#print axioms FlashVerify.Lane.Lookup.K3Bridge.keyLeaf_read
-- K8-5: rho-only cut recipe and door consumer.
#print axioms FlashVerify.Lane.Lookup.K8Consumer.cut_size
#print axioms FlashVerify.Lane.Lookup.K8Consumer.recipe_unique
#print axioms FlashVerify.Lane.Lookup.K8Consumer.calls_same_rho
#print axioms FlashVerify.Lane.Lookup.K8Consumer.query_block
#print axioms FlashVerify.Lane.Lookup.K8Consumer.query_draw
#print axioms FlashVerify.Lane.Lookup.K8Consumer.matrix_get
#print axioms FlashVerify.Lane.Lookup.K8Consumer.decide_recipe
#print axioms FlashVerify.Lane.Lookup.K8Consumer.decide_atS
#print axioms FlashVerify.Lane.Lookup.K8Consumer.matrix_column_get
#print axioms FlashVerify.Lane.Lookup.K8Consumer.column_fold
#print axioms FlashVerify.Lane.Lookup.K8Consumer.call_column
#print axioms FlashVerify.Lane.Lookup.K8Consumer.word_step
#print axioms FlashVerify.Lane.Lookup.K8Consumer.foldSums_columns
#print axioms FlashVerify.Lane.Lookup.K8Consumer.foldSums_exists
#print axioms FlashVerify.Lane.Lookup.K8Consumer.consumer_foldSums
#print axioms FlashVerify.Lane.Lookup.K8Consumer.spec_nonzero
#print axioms FlashVerify.Lane.Lookup.K8Consumer.soundness
#print axioms FlashVerify.Lane.Lookup.K8Consumer.completeness
#print axioms FlashVerify.Lane.Lookup.K8Consumer.consumer_noneIsZero
#print axioms FlashVerify.Lane.Lookup.K8Consumer.consumer_sound

-- K3-4b (FlashVerify/Lane/Lookup/K3LeavesClose.lean)
#print axioms FlashVerify.Lane.Lookup.K3LeavesClose.eqCounts_leaves
#print axioms FlashVerify.Lane.Lookup.K3LeavesClose.leavesFact_items
#print axioms FlashVerify.Lane.Lookup.K3LeavesClose.leaves_row_closes

-- K3-9 (FlashVerify/Lane/Lookup/K3Place.lean)
#print axioms FlashVerify.Lane.Lookup.K3Place.messagesV_iff
#print axioms FlashVerify.Lane.Lookup.K3Place.hearV_iff
#print axioms FlashVerify.Lane.Lookup.K3Place.hearVia_iff
#print axioms FlashVerify.Lane.Lookup.K3Place.placeOk_8
#print axioms FlashVerify.Lane.Lookup.K3Place.place_census
#print axioms FlashVerify.Lane.Lookup.K3Place.census_count
#print axioms FlashVerify.Lane.Lookup.K3Place.keyFull_lookups
#print axioms FlashVerify.Lane.Lookup.K3Place.face_lookupOf
#print axioms FlashVerify.Lane.Lookup.K3Place.keyOk_2
#print axioms FlashVerify.Lane.Lookup.K3Place.key_counts
#print axioms FlashVerify.Lane.Lookup.K3Place.key_place
#print axioms FlashVerify.Lane.Lookup.K3Place.key_census
#print axioms FlashVerify.Lane.Lookup.K3Place.key_census_count

-- K3-10 (FlashVerify/Lane/Lookup/K3Log.lean)
#print axioms FlashVerify.Lane.Lookup.K3Log.HandleGadget.blake2b
#print axioms FlashVerify.Lane.Lookup.K3Log.blobSplitOf
#print axioms FlashVerify.Lane.Lookup.K3Log.kbCompact_inj
#print axioms FlashVerify.Lane.Lookup.K3Log.kbCut_size
#print axioms FlashVerify.Lane.Lookup.K3Log.kbRel_iff
#print axioms FlashVerify.Lane.Lookup.K3Log.core_eq
#print axioms FlashVerify.Lane.Lookup.K3Log.vp_read
#print axioms FlashVerify.Lane.Lookup.K3Log.r_read
#print axioms FlashVerify.Lane.Lookup.K3Log.vp_read_gadget
#print axioms FlashVerify.Lane.Lookup.K3Log.r_read_gadget
#print axioms FlashVerify.Lane.Lookup.K3Log.rel_exit
#print axioms FlashVerify.Lane.Lookup.K3Log.rCells_round
#print axioms FlashVerify.Lane.Lookup.K3Log.vpCells_write
#print axioms FlashVerify.Lane.Lookup.K3Log.vpOf_setW
#print axioms FlashVerify.Lane.Lookup.K3Log.rOf_push
#print axioms FlashVerify.Lane.Lookup.K3Log.key_blobs
#print axioms FlashVerify.Lane.Lookup.K3Log.key_cutCost

-- K3-8 (FlashVerify/Lane/Lookup/K3Claims.lean)
#print axioms FlashVerify.Lane.Lookup.K3Claims.theOwn_claims
#print axioms FlashVerify.Lane.Lookup.K3Claims.theWhole_claims
#print axioms FlashVerify.Lane.Lookup.K3Claims.theStated_claims
#print axioms FlashVerify.Lane.Lookup.K3Claims.pieceAt_ne
#print axioms FlashVerify.Lane.Lookup.K3Claims.objects_ok_iff
#print axioms FlashVerify.Lane.Lookup.K3Claims.guests_ok_iff
#print axioms FlashVerify.Lane.Lookup.K3Claims.planesRun_eq
#print axioms FlashVerify.Lane.Lookup.K3Claims.planes_ok_iff
#print axioms FlashVerify.Lane.Lookup.K3Claims.digits_eq
#print axioms FlashVerify.Lane.Lookup.K3Claims.site_spec
#print axioms FlashVerify.Lane.Lookup.K3Claims.mapM_getElem?
#print axioms FlashVerify.Lane.Lookup.K3Claims.mapM_length
#print axioms FlashVerify.Lane.Lookup.K3Claims.linkAt_parts
#print axioms FlashVerify.Lane.Lookup.K3Claims.linkAt_order
#print axioms FlashVerify.Lane.Lookup.K3Claims.linkAt_each
#print axioms FlashVerify.Lane.Lookup.K3Claims.linkAt_hear
#print axioms FlashVerify.Lane.Lookup.K3Claims.site_runFact
#print axioms FlashVerify.Lane.Lookup.K3Claims.site_factB
#print axioms FlashVerify.Lane.Lookup.K3Claims.site_factB_enc
#print axioms FlashVerify.Lane.Lookup.K3Claims.site_stepR
#print axioms FlashVerify.Lane.Lookup.K3Claims.k3Sites_count
#print axioms FlashVerify.Lane.Lookup.K3Claims.k3Sites_ok
#print axioms FlashVerify.Lane.Lookup.K3Claims.k3Sites_complete
#print axioms FlashVerify.Lane.Lookup.K3Claims.siteOk_of_mem
#print axioms FlashVerify.Lane.Lookup.K3Claims.census_factB
-- K3-8 (FlashVerify/Lane/Lookup/K3LeavesClose.lean, per-run form)
#print axioms FlashVerify.Lane.Lookup.K3LeavesClose.LeavesFact.factB
#print axioms FlashVerify.Lane.Lookup.K3LeavesClose.leavesFactB_items

-- K8-7b: exact splice base, remaining guard kernels, conditional Batch rows.
#print axioms FlashVerify.Lane.Lookup.K8Claims.k8_factB_part
#print axioms FlashVerify.Lane.Lookup.K8Claims.whole_claim_lookup
#print axioms FlashVerify.Lane.Lookup.K8Claims.runFactAtS
#print axioms FlashVerify.Lane.Lookup.K8Claims.k8_factB
#print axioms FlashVerify.Lane.Lookup.K8Claims.doorBase_prefix
#print axioms FlashVerify.Lane.Lookup.K8Claims.k8_logged_false
#print axioms FlashVerify.Lane.Lookup.K8Claims.guard_next_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.guard_last_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.selfTest_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.rkSelfTest_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.coefficients_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.tests_guards_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.eqTie_of_guards
#print axioms FlashVerify.Lane.Lookup.K8Claims.eqRead_of_guards
#print axioms FlashVerify.Lane.Lookup.K8Claims.equations_of_head
#print axioms FlashVerify.Lane.Lookup.K8Claims.addList_at_base
#print axioms FlashVerify.Lane.Lookup.K8Claims.addList_at_base_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.consume_of_rows
#print axioms FlashVerify.Lane.Lookup.K8Claims.nonzeroEq_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.nonzeroEq_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.different_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.different_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.nonzeroEq_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.different_words
#print axioms FlashVerify.Lane.Lookup.K8Claims.neighboursDiffer_of_rows
#print axioms FlashVerify.Lane.Lookup.K8Claims.noneZero_of_rows
#print axioms FlashVerify.Lane.Lookup.K8Claims.coefficients_of_rows

-- K3-C: the K3 place as a many-row chunk kind (chain through the place, one table per round shape).
#print axioms FlashVerify.Lane.Lookup.K3Chunk.segment_one
#print axioms FlashVerify.Lane.Lookup.K3Chunk.step
#print axioms FlashVerify.Lane.Lookup.K3Chunk.step_chans
#print axioms FlashVerify.Lane.Lookup.K3Chunk.stepDuty
#print axioms FlashVerify.Lane.Lookup.K3Chunk.kind
#print axioms FlashVerify.Lane.Lookup.K3Chunk.addRs
#print axioms FlashVerify.Lane.Lookup.K3Chunk.addRs_finished
#print axioms FlashVerify.Lane.Lookup.K3Chunk.ens
#print axioms FlashVerify.Lane.Lookup.K3Chunk.ensemble_soundness
#print axioms FlashVerify.Lane.Lookup.K3ChunkKey.ensemble_soundness
#print axioms FlashVerify.Lane.Lookup.K3ChunkProof.ensemble_soundness
#print axioms FlashVerify.Lane.Lookup.K3ChunkExport.exported_key
#print axioms FlashVerify.Lane.Lookup.K3ChunkExport.exported_proof

-- DRAFT (draft/laneduty): K3-C as a LaneDuty; its ensemble is balance-free (open question 5).
#print axioms FlashVerify.Lane.Lookup.K3Chunk.addRs_ensemble
#print axioms FlashVerify.Lane.Lookup.K3Chunk.ens_ensemble_balance_free
#print axioms FlashVerify.Contract.Join.soundness_of_balance_free
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3Duty
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3Duty_ens

-- K3a: CL-1e skeletons from the structural plan, at both K3 seats.
#print axioms FlashVerify.Lane.Lookup.K3Skel.objects_skelLaw
#print axioms FlashVerify.Lane.Lookup.K3Skel.guests_skelLaw
#print axioms FlashVerify.Lane.Lookup.K3Skel.objects_skeleton
#print axioms FlashVerify.Lane.Lookup.K3Skel.stated_objects_skelLaw
#print axioms FlashVerify.Lane.Lookup.K3Skel.stated_guests_skelLaw
#print axioms FlashVerify.Lane.Lookup.K3Skel.layers_front_order

-- K3-C on MS-1 (K3 place chunk kind, key and proof place instances, export)

-- K3-C guarantees for K4 (FromK3Look, FromK3Merged)
#print axioms FlashVerify.Lane.Lookup.K3ForK4.merged_mkHeard
#print axioms FlashVerify.Lane.Lookup.K3ForK4.merged_hearVia
#print axioms FlashVerify.Lane.Lookup.K3ForK4.look_mkHeard
#print axioms FlashVerify.Lane.Lookup.K3ForK4.course_cEnd
#print axioms FlashVerify.Lane.Lookup.K3ForK4.look_hearVia
#print axioms FlashVerify.Lane.Lookup.K3ForK4.forK4_hearVia
#print axioms FlashVerify.Lane.Lookup.K3ForK4.look_later
#print axioms FlashVerify.Lane.Lookup.K3ForK4.forK4_of_exit
#print axioms FlashVerify.Lane.Lookup.K3ForK4.vPos_8
#print axioms FlashVerify.Lane.Lookup.K3ForK4.forK4_census
#print axioms FlashVerify.Lane.Lookup.K3ForK4.decideVia_ok
#print axioms FlashVerify.Lane.Lookup.K3ForK4.level_shown
#print axioms FlashVerify.Lane.Lookup.K3ForK4.run_form

-- K8-7h: read/tie reference circuits and the complete second-test relation.
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.point_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.powersRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.second_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.second_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.second_completeness
-- K8SecondShape: the second circuit indexed by the public numbers only (rulings 141, 210).
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.getD_map'
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.pubAre_of
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.all_congr_mem
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.foldl_congr_mem
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.sizesAre_of
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.getD_ge
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.ok_of
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.zeros_size
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.map_map_id
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.pubOf_skel
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.le_sum_mem
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.skel_getD
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.gt_lt
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.skel_zz
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.skel_bz
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.skel_gt
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.sizesAre_skel
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readShapeHeld_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.map_funFull
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.filt_full
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.range3_all
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.forestHeld_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.callHeld_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.piecesTile_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tieShapes_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.planesShapeHeld_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readShapeHeld_eq'
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.shapeGuards_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.firstAgain_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readRules_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.secondRules_eq
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.foldl_filter_skip
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readWeightsWord_filter
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.read_rows_iffR
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.second_rows_iffR
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.srcAt_src
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.srcBlock_src
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.secondPlanOf_sources
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.secondP_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.consume_of_second_pub
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.geometric_nodup_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.firstDistinctRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.read_powersAgain
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.firstDistinct_geometric
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.mprod_ext
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.powLoopTerm_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.powTerm_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.termsWord_modify
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readEntry_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readSegments_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readFunctionStep_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readMatrixTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readWeightsTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.yield_ite
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.readWeightsWord_upstream
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.arrayEqualRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.read_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.read_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.read_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.lex_trans
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.lex_total
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.lex_antisymm
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.differ_of_nodup
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.nodup_of_sorted_differ
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.sorted_differ_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.distinctRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.powersAgainTerms_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.staticRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.digitValue_word
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tieRules_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tieHeld_upstream
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tie_rows_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tie_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Weights.tie_completeness

-- K8-C: chunk C's exit cut into chunk D (view + run-row handle, constant route; KOk, Gate from plan)
#print axioms FlashVerify.Lane.Lookup.K8CutD.row_tens
#print axioms FlashVerify.Lane.Lookup.K8CutD.kOk_of_gate
#print axioms FlashVerify.Lane.Lookup.K8CutD.items_gate
#print axioms FlashVerify.Lane.Lookup.K8CutD.gate_of_plan
#print axioms FlashVerify.Lane.Lookup.K8CutD.handle_of_hash
#print axioms FlashVerify.Lane.Lookup.K8CutD.const_soundness
#print axioms FlashVerify.Lane.Lookup.K8CutD.const_completeness
#print axioms FlashVerify.Lane.Lookup.K8CutD.const_length
#print axioms FlashVerify.Lane.Lookup.K8CutD.constOk_state
#print axioms FlashVerify.Lane.Lookup.K8CutD.val_nc
#print axioms FlashVerify.Lane.Lookup.K8CutD.absMem_cells
#print axioms FlashVerify.Lane.Lookup.K8CutD.absTab_cells
#print axioms FlashVerify.Lane.Lookup.K8CutD.mems_cells
#print axioms FlashVerify.Lane.Lookup.K8CutD.tabs_cells
#print axioms FlashVerify.Lane.Lookup.K8CutD.absShape_cellsOfView
#print axioms FlashVerify.Lane.Lookup.K8CutD.view_layCut
#print axioms FlashVerify.Lane.Lookup.K8CutD.handle_layCut
#print axioms FlashVerify.Lane.Lookup.K8CutD.phase_layCut
#print axioms FlashVerify.Lane.Lookup.K8CutD.old_handle
#print axioms FlashVerify.Lane.Lookup.K8CutD.exit_rel
#print axioms FlashVerify.Lane.Lookup.K8CutD.exit_const
#print axioms FlashVerify.Lane.Lookup.K8CutD.exit_copy
#print axioms FlashVerify.Lane.Lookup.K8CutD.cut_size
#print axioms FlashVerify.Lane.Lookup.K8CutD.cut_extra

-- K8-7 step 2, G1: the shallow compiler circuitQ.
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.eval_mulExpr
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.expr_eval
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.assertQ_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Arith.assertQ_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.consQ_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.consQ_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.circuitQ_spec
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.circuitQ_assumptions
#print axioms FlashVerify.Lane.Lookup.K8Claims.Checks.circuitQ_requirements
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3DutyB
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3DutyB_ens
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3DutyB_ofOwes
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3DutyLift
#print axioms FlashVerify.Lane.Lookup.K3Chunk.k3_k6_meets

-- K3-lay room half (K3LayRoom; AWS build 13 Nov, axioms propext + Quot.sound)
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.course_room
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.room6_of_room
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.room_of_leftQ
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.decideVia_first
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.lay_room
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.lay_room6
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.head_room_of_pub
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.lay_room6_head

-- K8CutD door/row-handle lemmas
#print axioms FlashVerify.Lane.Lookup.K8CutD.doorBits_of_order
#print axioms FlashVerify.Lane.Lookup.K8CutD.bitsS_ones_of_bits
#print axioms FlashVerify.Lane.Lookup.K8CutD.rowHandleV_of_bits
#print axioms FlashVerify.Lane.Lookup.K8CutD.bits_of_const
#print axioms FlashVerify.Lane.Lookup.K8CutD.bits_of_closeOrdB
#print axioms FlashVerify.Lane.Lookup.K8CutD.rowHandleV_of_closeOrdB
#print axioms FlashVerify.Lane.Lookup.K8CutD.kOk_of_closeOrdB
#print axioms FlashVerify.Lane.Lookup.K8CutD.bits_free
#print axioms FlashVerify.Lane.Lookup.K8CutD.row_bits_gen
#print axioms FlashVerify.Lane.Lookup.K8CutD.doorBits_of_forms
#print axioms FlashVerify.Lane.Lookup.K8CutD.rowHandleV_of_forms
-- K3ForK4 helper lemmas (audit, branch-check 13 Nov)
#print axioms FlashVerify.Lane.Lookup.K3ForK4.lastOf_error
#print axioms FlashVerify.Lane.Lookup.K3ForK4.lastOf_ok
#print axioms FlashVerify.Lane.Lookup.K3ForK4.extract_append_last
#print axioms FlashVerify.Lane.Lookup.K3ForK4.lastOf_append
#print axioms FlashVerify.Lane.Lookup.K3ForK4.mapM_const
#print axioms FlashVerify.Lane.Lookup.K3ForK4.merged_of_append
#print axioms FlashVerify.Lane.Lookup.K3ForK4.lookB_split
#print axioms FlashVerify.Lane.Lookup.K3ForK4.lookPart_eq
#print axioms FlashVerify.Lane.Lookup.K3ForK4.hide_next
#print axioms FlashVerify.Lane.Lookup.K3ForK4.hideSteps_next
#print axioms FlashVerify.Lane.Lookup.K3ForK4.hideRun_next
#print axioms FlashVerify.Lane.Lookup.K3ForK4.filled_of_shown
#print axioms FlashVerify.Lane.Lookup.K3ForK4.level_keeps
#print axioms FlashVerify.Lane.Lookup.K3ForK4.run_keeps
#print axioms FlashVerify.Lane.Lookup.K3ForK4.openV_keeps
#print axioms FlashVerify.Lane.Lookup.K3ForK4.sumV_keeps
#print axioms FlashVerify.Lane.Lookup.K3ForK4.onFilled_later
#print axioms FlashVerify.Lane.Lookup.K3ForK4.filled_got
#print axioms FlashVerify.Lane.Lookup.K3ForK4.got_filled
#print axioms FlashVerify.Lane.Lookup.K3ForK4.cEndB_of_onFilled
#print axioms FlashVerify.Lane.Lookup.K3ForK4.cEndB_later
#print axioms FlashVerify.Lane.Lookup.K3ForK4.bind_ok
#print axioms FlashVerify.Lane.Lookup.K3ForK4.named_ok

-- K3-lay seat, owes, census (13 Nov; each built on AWS/build server with standard axioms)
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.decideVia_calls
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.put_calls
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.decideVia_lay
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.decideVia_head
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.calls_snd
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.given_ok
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.zx_size
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.zk_mkHeard
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.given_mkHeard
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.given_seatAt
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.given_decide
#print axioms FlashVerify.Lane.Lookup.K3LayOwes.fromK3Lay6_of_decide
#print axioms FlashVerify.Lane.Lookup.K3LayOwes.owes_local
#print axioms FlashVerify.Lane.Lookup.K3LayOwes.k3LayOwes
#print axioms FlashVerify.Lane.Lookup.K3SeatCensus.seatCensus_ok
#print axioms FlashVerify.Lane.Lookup.K3SeatCensus.seatCensus_shape

-- K3 seat tie: hcensus at the public files in scope (13 Nov)
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.hcensus_in_scope
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.seatSh_par_in_scope
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.work_in_scope
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.place_shape_in_scope
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.seatSh_shape
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.coreW_fields

-- K3-lay helpers and K3LaySpec (branch-check audit 13 Nov)
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.KeepsFA.andThen
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.KeepsFA.bind
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.KeepsFA.ret
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.KeepsFA.foldlM
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.whole_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.sumV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.drawsV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.drawV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.openV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.run_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.keys_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.partsV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.tieV_fa
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.getD_true_of_lt
#print axioms FlashVerify.Lane.Lookup.K3LayRoom.freeAbove_of_leftQ
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.need_true
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.mem_zipIdx_of_lt
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.fst_of_mem_zipIdx
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.named_some
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.ok_bind
#print axioms FlashVerify.Lane.Lookup.K3LaySeat.need_bind_ok
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.decide_of_run
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.segment_decide
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.owes_lay
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.owes_step
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.k3LayOwes_lay
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.eats_ret
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.eats_bind
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.run_succ
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.stage_upd
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.run_upd
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.course_of_run
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.hearVia_of
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.decideVia_of
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.inv_start
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.checks_inv
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.inv_append
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.finish_decide
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.sim_run
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.segment_decide'
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.owes_lay'
#print axioms FlashVerify.Lane.Lookup.K3LayRefine.owes_step'
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.take_app
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.drop_app
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.take_app_eq
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.drop_app_eq
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.draw_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.draws_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.sum_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.level_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.open_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.bits_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stepOk_app
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.partsOk_app
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.tieOk_app
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.run_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.keys_eats
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage1
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage2
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage3
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage4
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage5
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage6
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage7
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage8
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage9
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.stage10
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.crun_snoc
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.crun_of_stages
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.crun_of_rows
#print axioms FlashVerify.Lane.Lookup.K3LayCourse.course_of_rows

-- K3-lay piece 2, finish (K3LayFinish 69809d6f, built, standard axioms)
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.FinishCk
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.fin_soundness
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.fin_completeness
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.finishCk_localLength
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.val_natCast_lt
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.fin_nat
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.K3LayEntry.lay
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.checks_rcd
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.run_rcd
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.entry_carry
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.callsOk_congr
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.callsOk_of_size
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.finish_of_gadgets
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.finish_decide_of_gadgets
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.PutW.ofBlob
#print axioms FlashVerify.Lane.Lookup.K3LayFinish.finish_put

-- K3 head plan facts (K3HeadPlan 6144eacd, built AWS, standard axioms)
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.calls_first_in_scope
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.calls_ns_in_scope
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.head_ns_in_scope
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.head_ns_open
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.open_first
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.open_ns
#print axioms FlashVerify.Lane.Lookup.K3HeadPlan.pureLetters_hp

-- K2->K3 edge facts (K3EdgeEntry 7664408f; single-file check, standard axioms)
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.k3EdgeFacts_iff_bundle
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.lookHeard?_of_raw
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.k3LayEntry_of_edge
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.entry3_of_edge
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.head_opened_of_edge
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.req_putFork
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.req_mark
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.req_hearLook
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.req_of_decide
#print axioms FlashVerify.Lane.Lookup.K3EdgeEntry.reqOk_of_decide

-- K3 lay lift (K3LayLift; edge facts to layQ' start, exit fact)
#print axioms FlashVerify.Lane.Lookup.K3LayLift.startOf_F0
#print axioms FlashVerify.Lane.Lookup.K3LayLift.startOf_F0_of_edge
#print axioms FlashVerify.Lane.Lookup.K3LayLift.inv_startOf
#print axioms FlashVerify.Lane.Lookup.K3LayLift.inv_of_edge
#print axioms FlashVerify.Lane.Lookup.K3LayLift.entry3_startOf
#print axioms FlashVerify.Lane.Lookup.K3LayLift.k3LayEntry_startOf
#print axioms FlashVerify.Lane.Lookup.K3LayLift.owes_of_edge
#print axioms FlashVerify.Lane.Lookup.K3LayLift.owes_of_edge_startOk
#print axioms FlashVerify.Lane.Lookup.K9LinkTests.testsText_ok
#print axioms FlashVerify.Lane.Lookup.K9LinkTests.tests_ok_layers
#print axioms FlashVerify.Lane.Lookup.K9LinkTests.tests_ok_attention
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.freeSlot_at
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.runBehind_layers
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.runBehind_attention
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.testsP_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.runBehind_layers_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.runBehind_attention_LS

-- p9 helpers: branch-check listed these as unaudited at a68709d6 (PASS, but the lane rule is an
-- axiom line for every theorem it names). Helper lemmas of K9RunBehind and K9LsKeep.
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.afterF_step
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.lsTail_at
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.mem_of_lookup
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.tests_at
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.free_lookup
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.k8_lookups
#print axioms FlashVerify.Lane.Lookup.K9RunBehind.part_freeStep
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.onRow_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.forIn_list_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.forIn_array_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.bind_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.bind_step_LS
#print axioms FlashVerify.Lane.Lookup.K9LsKeep.coefBody_LS
#print axioms FlashVerify.Lane.Lookup.K8FormsOrder.mem_foldl_append
#print axioms FlashVerify.Lane.Lookup.K8FormsOrder.rowFormAt_of_mem
#print axioms FlashVerify.Lane.Lookup.K8FormsOrder.formsOrder_of_orderAll

-- K3 exit: ledger ns = X.H.ns (K3ExitNs)
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.course_ns
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.hearVia_ns
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.decide_ns
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.entry_ns_of_open
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.exit_ns
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.putsMore_frame4
#print axioms FlashVerify.Lane.Lookup.K3ExitNs.exit_ns_run

-- K3-C at the HEAD link's calls place, proof:c1:l24:p3 (K3ChunkHead). Shapes, label, hint widths
-- and side facts reuse K3ChunkProof's verbatim; only the plan differs.
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.lab_lt
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.hm
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.hok
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.hR
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.hall
#print axioms FlashVerify.Lane.Lookup.K3ChunkHead.ensemble_soundness

-- Full-name audit-credit fix (infra, 15 Nov): these twelve were credited only by a BARE-NAME
-- match against a same-named declaration in another namespace, so nothing had printed their own
-- axioms. Each is a real top-level theorem, checked against source. The other ten of this lane's
-- twenty-two (K3ChunkKey and K3ChunkProof) are covered by Axioms/Lane/K3Chunk.lean instead.
#print axioms FlashVerify.Lane.Lookup.K3Bits.bind_ok
#print axioms FlashVerify.Lane.Lookup.K3Bits.hidingAt_d3
#print axioms FlashVerify.Lane.Lookup.K3Bits.named_ok
#print axioms FlashVerify.Lane.Lookup.K3Bits.powersFrom_length
#print axioms FlashVerify.Lane.Lookup.K3Chunk.base_tables
#print axioms FlashVerify.Lane.Lookup.K3Chunk.gChans
#print axioms FlashVerify.Lane.Lookup.K3Chunk.hsb
#print axioms FlashVerify.Lane.Lookup.K3Chunk.notFin
#print axioms FlashVerify.Lane.Lookup.K3Chunk.step_guar
#print axioms FlashVerify.Lane.Lookup.K3Chunk.step_req
#print axioms FlashVerify.Lane.Lookup.K3Claims.named_ok_iff
#print axioms FlashVerify.Lane.Lookup.K3Prod.powersFrom_length

-- ArmLemmaQ (ruling 257, arm_lemma plan items 1-4)
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.armLemmaOr_of_run
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.soundSpec_of_gates
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.segment_one
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.runFrom_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.segment_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.blockLens_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.lensKey_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.lensLink_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.lensProof_down
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepAt_front
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepFront_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepTc12_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepTc23_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepTl_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepLb_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepC12_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepC23_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.stepFin_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.bndAt_keeps
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.front_step
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.front_runFrom
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.front_segment
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.front_runs
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.bnd_step
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.runs_split
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.refusals_of_run
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.front_gates
#print axioms FlashVerify.Lane.Lookup.ArmLemmaQ.gates_of_run
