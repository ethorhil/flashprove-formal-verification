import FlashVerify.Blake2b.Compress
import FlashVerify.Blake2b.Salted80
import FlashVerify.Blake2b.Bytes
import FlashVerify.Blake2b.Vertex
import FlashVerify.Slice.Ensemble
import FlashVerify.Field.E3
import FlashVerify.Blake2b.Chain
import FlashVerify.Transcript.Draw
import FlashVerify.Field.Horner
import FlashVerify.Field.EqEval
import FlashVerify.Blake2b.FormatChain
import FlashVerify.Narrow.GChip
import FlashVerify.Merkle.Walk
import FlashVerify.Field.EqTable
import FlashVerify.Field.DotConst
import FlashVerify.Merkle.Proto
import FlashVerify.Merkle.Proto2
import FlashVerify.Merkle.GridRow
import FlashVerify.Merkle.Forest
import FlashVerify.Merkle.ForestEns
import FlashVerify.Merkle.GridRowT
import FlashVerify.Merkle.NodeLaw
import FlashVerify.Merkle.ForestGen
import FlashVerify.Merkle.NodeLawExec
import FlashVerify.Merkle.LeafLawExec
import FlashVerify.Narrow.FChip
import FlashVerify.Narrow.FPull
import FlashVerify.Narrow.Vertex
import FlashVerify.Narrow.WHash
import FlashVerify.Leaf.Hash
import FlashVerify.Leaf.Oracle
import FlashVerify.Transcript.Call
import FlashVerify.Transcript.Query
import FlashVerify.Transcript.Draws
import FlashVerify.Transcript.Rounds
import FlashVerify.Transcript.Tie
import FlashVerify.Transcript.TieExec
import FlashVerify.Transcript.Positions
import FlashVerify.Transcript.DrawKinds
import FlashVerify.Narrow.TestExport
import FlashVerify.Tables.TableAt
import FlashVerify.Tables.TableAtTie
import FlashVerify.Tables.TableAtHead
import FlashVerify.Tables.TableAtAttention
import FlashVerify.Tables.TokenRead
import FlashVerify.Tables.TokenClaim
import FlashVerify.Tables.HeadDense
import FlashVerify.Tables.HeadAlign
import FlashVerify.Tables.DenseClaim
import FlashVerify.Tables.RealNames
import FlashVerify.Tables.TableAtShape
import FlashVerify.Tables.JoinedAt
import FlashVerify.Tables.TablesAtFiles
import FlashVerify.Tables.AttAtRef
import FlashVerify.Tables.StoredFiles
import FlashVerify.Tables.StoredClosed
import FlashVerify.Tables.HeadStored
import FlashVerify.Tables.PlaceStored
import FlashVerify.Merkle.LeafLawStored
import FlashVerify.Merkle.ForestMatch
import FlashVerify.Transcript.TieRide
import FlashVerify.Tables.TailStored
import FlashVerify.Transcript.SpeaksExec
import FlashVerify.Tables.HeadLayout

/-! Axiom audit of the verifier pieces before step 4 (Blake2b, Merkle, narrow chips, tables, transcript). FlashProve's library allows only `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms FlashVerify.byteXor
#print axioms FlashVerify.Xor64.soundness
#print axioms FlashVerify.Add64.soundness
#print axioms FlashVerify.Rotation64.soundness
#print axioms FlashVerify.G.soundness
#print axioms FlashVerify.G.completeness
#print axioms FlashVerify.G.refG_eq
#print axioms FlashVerify.G.spec_eq_G
#print axioms FlashVerify.Round.soundness
#print axioms FlashVerify.Round.completeness
#print axioms FlashVerify.Compress.soundness
#print axioms FlashVerify.Compress.completeness
#print axioms FlashVerify.Salted80.salted80
#print axioms FlashVerify.Bytes.load64Plain_word
#print axioms FlashVerify.Bytes.long8_toU
#print axioms FlashVerify.Bytes.load_toBA
#print axioms FlashVerify.Bytes.formatHash_vertex
#print axioms FlashVerify.Bytes.bytes32_toBA
#print axioms FlashVerify.Vertex.soundness
#print axioms FlashVerify.Vertex.completeness
#print axioms FlashVerify.Vertex.hDom_vertex
#print axioms FlashVerify.Vertex.spec_vertexW
#print axioms FlashVerify.Slice.row
#print axioms FlashVerify.Slice.verifier
#print axioms FlashVerify.Slice.ensemble
#print axioms FlashVerify.Slice.soundness
#print axioms FlashVerify.Slice.sliceSpec_vertexW
#print axioms FlashVerify.E3.Mul
#print axioms FlashVerify.E3.MAdd
#print axioms FlashVerify.E3.FoldPair
#print axioms FlashVerify.E3.Inv
#print axioms FlashVerify.E3.mul_words
#print axioms FlashVerify.E3.madd_words
#print axioms FlashVerify.E3.fold_words
#print axioms FlashVerify.E3.inv_words
#print axioms FlashVerify.Chain.salted_chain
#print axioms FlashVerify.Draw.digestWord_toBA
#print axioms FlashVerify.Draw.DrawF
#print axioms FlashVerify.Draw.drawE_first
#print axioms FlashVerify.Draw.Work
#print axioms FlashVerify.Draw.passesA_of_spec
#print axioms FlashVerify.E3.Horner
#print axioms FlashVerify.E3.hornerE_eq
#print axioms FlashVerify.E3.EqEval
#print axioms FlashVerify.FormatChain.formatHash_chain
#print axioms FlashVerify.FormatChain.h0_toBA
#print axioms FlashVerify.Draw.drawNZ_first
#print axioms FlashVerify.Draw.toU_mod32
#print axioms FlashVerify.Narrow.gok_of
#print axioms FlashVerify.Narrow.row
#print axioms FlashVerify.Narrow.gComponent
#print axioms FlashVerify.Narrow.GPull.circuit
#print axioms FlashVerify.Narrow.gspec_virt
#print axioms FlashVerify.Merkle.octF_of_cons
#print axioms FlashVerify.Merkle.readOpeningW_of_cons
#print axioms FlashVerify.Merkle.listOf_eq
#print axioms FlashVerify.Merkle.upN_destutter
#print axioms FlashVerify.Merkle.sibs1_filter
#print axioms FlashVerify.E3.EqTable
#print axioms FlashVerify.E3.eqTable_spec
#print axioms FlashVerify.E3.eqW_succ
#print axioms FlashVerify.E3.DotConst
#print axioms FlashVerify.Merkle.walkOK_zero
#print axioms FlashVerify.Merkle.walkOK_succ
#print axioms FlashVerify.Merkle.cons_of_walkOK
#print axioms FlashVerify.Merkle.readOpeningW_of_walkOK
#print axioms FlashVerify.Merkle.listOf_eq_of_mem
#print axioms FlashVerify.Merkle.Proto.levelRel_two
#print axioms FlashVerify.Merkle.Proto.row
#print axioms FlashVerify.Narrow.TestExport.ensemble
#print axioms FlashVerify.Narrow.GPullG.circuit
#print axioms FlashVerify.Narrow.xok_of
#print axioms FlashVerify.Narrow.xRow
#print axioms FlashVerify.Narrow.XPull.circuit
#print axioms FlashVerify.Narrow.NRound.chain
#print axioms FlashVerify.Narrow.NRound.circuit
#print axioms FlashVerify.Narrow.fchain
#print axioms FlashVerify.E3.TableAt
#print axioms FlashVerify.Tables.readE_tableBody
#print axioms FlashVerify.Tables.tableBody_of_spec
#print axioms FlashVerify.Tables.tableAt_of_spec
#print axioms FlashVerify.Tables.tauFL_of_base
#print axioms FlashVerify.Tables.tables_of_layout
#print axioms FlashVerify.Tables.tableAt_FL
#print axioms FlashVerify.Tables.tableAt_FS
#print axioms FlashVerify.Tables.tableAt_FC
#print axioms FlashVerify.Tables.Head.tableAt_FE
#print axioms FlashVerify.Tables.Head.tableAt_FC
#print axioms FlashVerify.Tables.Att.tableAt_KR
#print axioms FlashVerify.Tables.Att.tableAt_WH
#print axioms FlashVerify.Tables.Att.tableAt_KFD
#print axioms FlashVerify.Tables.Att.tau_R16
#print axioms FlashVerify.Tables.TokenRead.sum_psi
#print axioms FlashVerify.Tables.TokenRead.readE_dot_psi
#print axioms FlashVerify.Tables.TokenRead.readE_dot_psi_eqTab
#print axioms FlashVerify.Tables.Tok.BitEq
#print axioms FlashVerify.Tables.Tok.TokL
#print axioms FlashVerify.Tables.Tok.TokenClaim
#print axioms FlashVerify.Tables.Tok.tokenClaim_eq_psi
#print axioms FlashVerify.Tables.Dense.dense_step
#print axioms FlashVerify.Tables.Dense.dense_eq_rec
#print axioms FlashVerify.Tables.Dense.aligned_of_blocks
#print axioms FlashVerify.Merkle.pcons_subset
#print axioms FlashVerify.Merkle.walkOK_shared
#print axioms FlashVerify.Merkle.Proto.slot
#print axioms FlashVerify.Merkle.Proto.rootRow
#print axioms FlashVerify.Merkle.Proto.soundChannels_of_rank
#print axioms FlashVerify.Merkle.Proto.ensemble
#print axioms FlashVerify.Merkle.Proto.soundness
#print axioms FlashVerify.Merkle.Proto.readOpening_of_openG
#print axioms FlashVerify.Merkle.GridRow.levelRel_gen
#print axioms FlashVerify.Merkle.GridRow.step
#print axioms FlashVerify.Merkle.GridRow.rowN
#print axioms FlashVerify.Merkle.GridRow.slotN
#print axioms FlashVerify.Merkle.GridRow.rootRowN
#print axioms FlashVerify.Merkle.GridRow.readOpening_of_openGN
#print axioms FlashVerify.Narrow.FPull.circuit
#print axioms FlashVerify.Narrow.FPull.prog_eval
#print axioms FlashVerify.Transcript.Call.call_chain
#print axioms FlashVerify.Transcript.Call.circuit
#print axioms FlashVerify.Narrow.NRounds4.circuit
#print axioms FlashVerify.Narrow.FFinal.circuit
#print axioms FlashVerify.Narrow.fchain4
#print axioms FlashVerify.Narrow.fRow_soundness
#print axioms FlashVerify.Narrow.fRow_completeness
#print axioms FlashVerify.Narrow.fRow
#print axioms FlashVerify.Narrow.fComponent
#print axioms FlashVerify.Narrow.DWord.circuit
#print axioms FlashVerify.Narrow.NVertex.vchain
#print axioms FlashVerify.Narrow.NVertex.row
#print axioms FlashVerify.Narrow.NVertex.component
#print axioms FlashVerify.Narrow.NVertex.ensemble
#print axioms FlashVerify.Narrow.NVertex.ensemble_soundness
#print axioms FlashVerify.Merkle.walkOK_reindex
#print axioms FlashVerify.Merkle.forestBody_of_walkOK
#print axioms FlashVerify.Merkle.det_runForest'
#print axioms FlashVerify.Merkle.runForest_of_walkOK
#print axioms FlashVerify.Merkle.toString_inj
#print axioms FlashVerify.Merkle.GridRow.froot
#print axioms FlashVerify.Merkle.GridRow.ensembleF
#print axioms FlashVerify.Merkle.GridRow.soundnessF
#print axioms FlashVerify.Merkle.GridRow.forestBody_of_forestG
#print axioms FlashVerify.Merkle.GridRow.runForest_of_forestG
#print axioms FlashVerify.Tables.Align.aligned_columnsOf
#print axioms FlashVerify.Tables.Align.head_dense
#print axioms FlashVerify.Tables.DenseC.DenseCirc
#print axioms FlashVerify.Tables.DenseC.dense_head
#print axioms FlashVerify.Tables.Real.claimE_psi
#print axioms FlashVerify.Tables.Real.tokenClaim_eq_claimE
#print axioms FlashVerify.Tables.Real.ewOf_eq
#print axioms FlashVerify.Tables.Real.dense_head_ewOf
#print axioms FlashVerify.Tables.tableAt_FL_of_shape
#print axioms FlashVerify.Tables.tableAt_FS_of_shape
#print axioms FlashVerify.Tables.tableAt_FL_FS_of_hKF
#print axioms FlashVerify.Transcript.Query.query_eq
#print axioms FlashVerify.Transcript.Query.Gate
#print axioms FlashVerify.Transcript.Query.circuit
#print axioms FlashVerify.Tables.Join.rangeAt_of_spec
#print axioms FlashVerify.Tables.Join.JoinAt
#print axioms FlashVerify.Tables.Join.joinAt_of_spec
#print axioms FlashVerify.Tables.Join.PlaceAt
#print axioms FlashVerify.Tables.Join.placeAt_of_spec
#print axioms FlashVerify.Narrow.WHash.formatHash_words
#print axioms FlashVerify.Narrow.WHash.circuit
#print axioms FlashVerify.Narrow.WHash.spec_bytes
#print axioms FlashVerify.Leaf.leaf_msg
#print axioms FlashVerify.Leaf.circuit
#print axioms FlashVerify.Leaf.hDom_leaf
#print axioms FlashVerify.Leaf.leafHash_oracle
#print axioms FlashVerify.Leaf.spec_oracle
#print axioms FlashVerify.Transcript.Draws.rowOf_msgBlocks
#print axioms FlashVerify.Transcript.Draws.drawRound_eq
#print axioms FlashVerify.Transcript.Draws.DrawL
#print axioms FlashVerify.Transcript.Draws.DrawE
#print axioms FlashVerify.Transcript.Draws.NonZero
#print axioms FlashVerify.Transcript.Draws.drawRound_of_specs
#print axioms FlashVerify.Merkle.GridRowT.vhT_eq
#print axioms FlashVerify.Merkle.GridRowT.vhT_hom
#print axioms FlashVerify.Merkle.GridRowT.soundnessFT
#print axioms FlashVerify.Merkle.GridRowT.runForest_of_nodeLaw
#print axioms FlashVerify.Merkle.NodeLaw.nodeLaw_cutAll
#print axioms FlashVerify.Merkle.NodeLaw.Prep.nodeLaw_famPrepQ
#print axioms FlashVerify.Merkle.NodeLaw.runForest_of_famRun
#print axioms FlashVerify.Transcript.Rounds.chainW_cons
#print axioms FlashVerify.Transcript.Rounds.circuit
#print axioms FlashVerify.Transcript.Rounds.soundness
#print axioms FlashVerify.Transcript.Rounds.completeness
#print axioms FlashVerify.Transcript.Rounds.chainSpec_cons
#print axioms FlashVerify.Transcript.Rounds.step_of
#print axioms FlashVerify.Transcript.Rounds.chainP
#print axioms FlashVerify.Transcript.Rounds.chainCircuit
#print axioms FlashVerify.Transcript.Rounds.chainCircuit_spec
#print axioms FlashVerify.Transcript.Rounds.chainCircuit_honest
#print axioms FlashVerify.Transcript.Tie.famB_oracle
#print axioms FlashVerify.Transcript.Tie.tie_rows
#print axioms FlashVerify.Transcript.Tie.compiled_draws
#print axioms FlashVerify.Transcript.Tie.compiled_draws_of_circuit
#print axioms FlashVerify.Transcript.Positions.circuit
#print axioms FlashVerify.Transcript.Positions.pos_drawPos
#print axioms FlashVerify.Transcript.DrawKinds.drawRound_full
#print axioms FlashVerify.Transcript.DrawKinds.drawRound_seeds
#print axioms FlashVerify.Transcript.DrawKinds.Trits32
#print axioms FlashVerify.Transcript.DrawKinds.drawRound_full_of_specs
#print axioms FlashVerify.Transcript.DrawKinds.drawRound_seeds_of_specs
#print axioms FlashVerify.Transcript.Tie.size_nextOf
#print axioms FlashVerify.Transcript.Tie.domL_of
#print axioms FlashVerify.Transcript.TieExec.exec_draws
#print axioms FlashVerify.Transcript.TieExec.exec_draws_of_circuit
#print axioms FlashVerify.Merkle.ForestGen.rowG
#print axioms FlashVerify.Merkle.ForestGen.slotG
#print axioms FlashVerify.Merkle.ForestGen.frootG
#print axioms FlashVerify.Merkle.ForestGen.soundnessFTG
#print axioms FlashVerify.Merkle.NodeLaw.Exec.nodeLaw_famFQ
#print axioms FlashVerify.Merkle.NodeLaw.Exec.runForest_famFQ
#print axioms FlashVerify.Merkle.NodeLaw.Exec.soundness_runForest_famFQ
#print axioms FlashVerify.Tables.Files.tables_at_files
#print axioms FlashVerify.Tables.Files.tableAt_FL_files
#print axioms FlashVerify.Tables.Files.tableAt_FS_files
#print axioms FlashVerify.Tables.Files.tableAt_FC_files
#print axioms FlashVerify.Tables.Att.expTable_W
#print axioms FlashVerify.Tables.Att.tableAt_KFD_ref
#print axioms FlashVerify.Merkle.LeafLaw.famRun_leaf
#print axioms FlashVerify.Merkle.LeafLaw.leafLaw_cutAll_own
#print axioms FlashVerify.Merkle.LeafLaw.Exec.leafLaw_famFQ_own
#print axioms FlashVerify.Merkle.LeafLaw.Exec.runForest_famFQ_leaves
#print axioms FlashVerify.Merkle.LeafLaw.Exec.spellsLeaf_of_circuit
#print axioms FlashVerify.Tables.Stored.scan_stored
#print axioms FlashVerify.Tables.Stored.tables_stored
#print axioms FlashVerify.Tables.Stored.tableAt_FL_stored
#print axioms FlashVerify.Tables.Stored.tableAt_FS_stored
#print axioms FlashVerify.Tables.Stored.tableAt_FC_stored
#print axioms FlashVerify.Tables.Stored.cfg_stored
#print axioms FlashVerify.Tables.Stored.tableAt_KR_stored
#print axioms FlashVerify.Tables.Stored.tableAt_WH_stored
#print axioms FlashVerify.Tables.Stored.tableAt_KFD_stored
#print axioms FlashVerify.Tables.Closed.layout_stored
#print axioms FlashVerify.Tables.Closed.tableAt_FL
#print axioms FlashVerify.Tables.Closed.tableAt_FS
#print axioms FlashVerify.Tables.Closed.tableAt_FC
#print axioms FlashVerify.Tables.Closed.att_stored
#print axioms FlashVerify.Tables.Closed.att_tables_stored
#print axioms FlashVerify.Tables.HeadStored.headShape_stored
#print axioms FlashVerify.Tables.HeadStored.layout_closed
#print axioms FlashVerify.Tables.HeadStored.tableAt_FE
#print axioms FlashVerify.Tables.HeadStored.tableAt_FC
#print axioms FlashVerify.Tables.PlaceS.place_of_shape
#print axioms FlashVerify.Tables.PlaceS.rowOK_of
#print axioms FlashVerify.Tables.PlaceS.layer_place
#print axioms FlashVerify.Tables.PlaceS.head_place
#print axioms FlashVerify.Tables.PlaceS.att_place
#print axioms FlashVerify.Tables.PlaceS.tail_place
#print axioms FlashVerify.Merkle.LeafLaw.leavesJ_stored
#print axioms FlashVerify.Merkle.LeafLaw.leafLaw_cutAll_stored
#print axioms FlashVerify.Merkle.LeafLaw.Exec.leafLaw_famFQ_stored
#print axioms FlashVerify.Merkle.LeafLaw.Exec.leafLaw_famFQ_embX
#print axioms FlashVerify.Merkle.LeafLaw.Exec.leaf_of_spellsS
#print axioms FlashVerify.Merkle.LeafLaw.Exec.leaf_of_spellsAny
#print axioms FlashVerify.Merkle.LeafLaw.Exec.runForest_famFQ_leavesAll
#print axioms FlashVerify.Merkle.LeafLaw.Exec.spellsLeafS_of_circuit
#print axioms FlashVerify.Merkle.forestBody_of_val
#print axioms FlashVerify.Merkle.runForest_reads_of_val
#print axioms FlashVerify.Merkle.runForests_readsF
#print axioms FlashVerify.Merkle.reads_eq_of_paths
#print axioms FlashVerify.Merkle.reads_of_paths
#print axioms FlashVerify.Merkle.reads_of_fill
#print axioms FlashVerify.Merkle.GridRowT.forestGT_iff
#print axioms FlashVerify.Merkle.GridRowT.runForest_reads_of_forestGTV
#print axioms FlashVerify.Merkle.ForestMatch.Exec.runForest_famFQ_match
#print axioms FlashVerify.Merkle.ForestMatch.Exec.runForests_famFQ_match
#print axioms FlashVerify.Merkle.ForestMatch.Exec.soundness_runForest_famFQ_reads
#print axioms FlashVerify.Merkle.ForestMatch.checksCompL_sublist
#print axioms FlashVerify.Merkle.ForestMatch.checksTreesL_pairwise
#print axioms FlashVerify.Merkle.ForestMatch.mem_forestsT
#print axioms FlashVerify.Merkle.ForestMatch.idx_of_zero
#print axioms FlashVerify.Merkle.ForestMatch.pairwise_forestsBX
#print axioms FlashVerify.Transcript.TieRide.chainBX_whole
#print axioms FlashVerify.Transcript.TieRide.verifyWholeX_det
#print axioms FlashVerify.Transcript.TieRide.chainBX_read
#print axioms FlashVerify.Transcript.TieRide.armB_chain
#print axioms FlashVerify.Transcript.TieRide.armB_read
#print axioms FlashVerify.Transcript.TieRide.armT_chain
#print axioms FlashVerify.Transcript.TieRide.strict_draws
#print axioms FlashVerify.Transcript.TieRide.armB_draws
#print axioms FlashVerify.Tables.TailS.pieces_of_shapeF
#print axioms FlashVerify.Tables.TailS.fromPieces_shapeF
#print axioms FlashVerify.Tables.TailS.fromPieces_shape
#print axioms FlashVerify.Tables.TailS.drawMatrixF_keeps
#print axioms FlashVerify.Tables.TailS.addTreesF_keeps
#print axioms FlashVerify.Tables.TailS.tail_row
#print axioms FlashVerify.Tables.TailS.tail_place_pad
#print axioms FlashVerify.Transcript.SpeaksExec.oBits_call
#print axioms FlashVerify.Transcript.SpeaksExec.famRun_speaks_onl
#print axioms FlashVerify.Transcript.SpeaksExec.famRun_speaks_test
#print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_famRun
#print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_speaks_onl
#print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_speaks_test
#print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_grows
#print axioms FlashVerify.Tables.HeadLayout.layout_stored
