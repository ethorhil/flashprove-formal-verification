import FlashVerify.Lane.Enc.ReadOldLive
import FlashVerify.Lane.Enc.BookTie
import FlashVerify.Lane.Enc.SwitchWidths
import FlashVerify.Lane.Enc.ReadOldSymbols
import FlashVerify.Lane.Enc.Positions
import FlashVerify.Lane.Enc.SwitchSizes
import FlashVerify.Lane.Enc.SwitchState
import FlashVerify.Lane.Enc.Loc
import FlashVerify.Lane.Enc.Target
import FlashVerify.Lane.Enc.Rows
import FlashVerify.Lane.Enc.ReadOld
import FlashVerify.Lane.Enc.Send
import FlashVerify.Lane.Enc.K1Later
import FlashVerify.Lane.Enc.K1Plain
import FlashVerify.Lane.Enc.K1Inst
import FlashVerify.Lane.Enc.K1First
import FlashVerify.Lane.Enc.Slots

import FlashVerify.Lane.Enc.SendLoop
import FlashVerify.Lane.Enc.SendSeeds
import FlashVerify.Lane.Enc.SendRecv
import FlashVerify.Lane.Enc.K2Behind
import FlashVerify.Lane.Enc.SendForm
import FlashVerify.Lane.Enc.K2Step
import FlashVerify.Lane.Enc.K2Common
import FlashVerify.Lane.Enc.K2ChainFirst
import FlashVerify.Lane.Enc.K2HeadSwitch
import FlashVerify.Lane.Enc.K2FinishSwitch
import FlashVerify.Lane.Enc.K2Join
import FlashVerify.Lane.Enc.SendRow
import FlashVerify.Lane.Enc.SendAll
import FlashVerify.Lane.Enc.K2Instances
import FlashVerify.Lane.Enc.SendCircuit
import FlashVerify.Lane.Enc.SendRows
import FlashVerify.Lane.Enc.K1ChunkExport
import FlashVerify.Lane.Enc.K1RExport
import FlashVerify.Lane.Enc.K1Frame
import FlashVerify.Lane.Enc.K2Chunk
import FlashVerify.Lane.Enc.K2ChunkLeaf
import FlashVerify.Lane.Enc.K2ChunkLeafG
import FlashVerify.Lane.Enc.K2ChunkLeafG3
import FlashVerify.Lane.Enc.K2ChunkClose
import FlashVerify.Lane.Enc.K2FinishPlace
import FlashVerify.Lane.Enc.K2HeadPlace
import FlashVerify.Lane.Enc.K2ChunkCloseRow
import FlashVerify.Lane.Enc.K2ChunkCloseCirc
import FlashVerify.Lane.Enc.K2ChunkRounds
import FlashVerify.Lane.Enc.K2ChunkRoundsInst
import FlashVerify.Lane.Enc.K2ChunkRoundsEns
import FlashVerify.Lane.Enc.K2RecordInst
import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Lane.Enc.K2BatchSwap
import FlashVerify.Lane.Enc.K2Plan
import FlashVerify.Lane.Enc.K2ReadFits
import FlashVerify.Lane.Enc.K2RowCheck
import FlashVerify.Lane.Enc.K2ChunkExport
import FlashVerify.Lane.Enc.K2ChunkCloseEns
import FlashVerify.Lane.Enc.K2LimbRange
import FlashVerify.Lane.Enc.K2ColsBelow
import FlashVerify.Lane.Enc.K2ChunkGuard
import FlashVerify.Lane.Enc.K2RoundsExport
import FlashVerify.Lane.Enc.K2ClosePos
import FlashVerify.Lane.Enc.K2Sizes
import FlashVerify.Lane.Enc.K2RecordStage
import FlashVerify.Lane.Enc.K2CloseSemB
import FlashVerify.Lane.Enc.K2CloseBridge
import FlashVerify.Lane.Enc.K2RowLEval
import FlashVerify.Lane.Enc.K2ValueLaw
import FlashVerify.Lane.Enc.K2Erased
import FlashVerify.Contract.BlobParts
import FlashVerify.Lane.Enc.K2ChunkCells
import FlashVerify.Lane.Enc.K2ChunkCloseCirc2
import FlashVerify.Lane.Enc.K2ChunkStep
import FlashVerify.Lane.Enc.K2CloseSem
import FlashVerify.Lane.Enc.K2Record
import FlashVerify.Lane.Enc.K2RecordCore
import FlashVerify.Lane.Enc.K2RowLCtx
import FlashVerify.Lane.Enc.K2RowLView
import FlashVerify.Lane.Enc.TermsFree
import FlashVerify.Lane.Enc.SwPsiIface
import FlashVerify.Lane.Enc.AddFitsOf
import FlashVerify.Lane.Enc.SwPsi
import FlashVerify.Lane.Enc.ValueSwitch
import FlashVerify.Lane.Enc.ValueSwitchInv
import FlashVerify.Lane.Enc.ValueSwitchStep
import FlashVerify.Lane.Enc.K2ChunkSeqC
/-! Axiom audit, lane Encoding (step 4.6). The lane adds its own imports and `#print axioms` lines here;
no other file needs editing. -/

-- K1-1: the shared K1 send gadget (FlashVerify/Lane/Enc/Send.lean)
#print axioms FlashVerify.Lane.Enc.Send.cond_iff
#print axioms FlashVerify.Lane.Enc.Send.sendP_eq_some
#print axioms FlashVerify.Lane.Enc.Send.Counts.circuit
#print axioms FlashVerify.Lane.Enc.Send.NonZero.circuit
#print axioms FlashVerify.Lane.Enc.Send.sum_eq_zero_iff
#print axioms FlashVerify.Lane.Enc.Send.seedsOk_of
#print axioms FlashVerify.Lane.Enc.Send.spec_iff
#print axioms FlashVerify.Lane.Enc.Send.spec_of_decide

-- K1-2: variant A plain send (FlashVerify/Lane/Enc/K1Plain.lean)
#print axioms FlashVerify.Lane.Enc.K1Plain.cutTo_eq
#print axioms FlashVerify.Lane.Enc.K1Plain.decide_of_spec
#print axioms FlashVerify.Lane.Enc.K1Plain.sendOwn_of_spec
#print axioms FlashVerify.Lane.Enc.K1Plain.sendAtS_of_spec
#print axioms FlashVerify.Lane.Enc.K1Plain.sendingSeat_of_spec
#print axioms FlashVerify.Lane.Enc.K1Plain.sendAt_of_spec
#print axioms FlashVerify.Lane.Enc.K1Plain.sendK1_of_spec

-- K1-1b: Spec fields (Lane/Enc/SendLoop, SendSeeds, SendRecv)
#print axioms FlashVerify.Lane.Enc.Send.rowsFor_iff
#print axioms FlashVerify.Lane.Enc.Send.sampleLoop_iff
#print axioms FlashVerify.Lane.Enc.Send.loopRows_targets
#print axioms FlashVerify.Lane.Enc.Send.loop_iff
#print axioms FlashVerify.Lane.Enc.Send.loop_targets
#print axioms FlashVerify.Lane.Enc.Send.admitP_eq_some_iff
#print axioms FlashVerify.Lane.Enc.Send.Target.circuit
#print axioms FlashVerify.Lane.Enc.Send.seedsMade_eq_some_iff
#print axioms FlashVerify.Lane.Enc.Send.cut_getElem
#print axioms FlashVerify.Lane.Enc.Send.seeds_eq_iff
#print axioms FlashVerify.Lane.Enc.Send.answers_iff
#print axioms FlashVerify.Lane.Enc.Send.recvP_spec
#print axioms FlashVerify.Lane.Enc.Send.stateOk_iff
#print axioms FlashVerify.Lane.Enc.Send.state_of_recv
#print axioms FlashVerify.Lane.Enc.Send.Roots.circuit
#print axioms FlashVerify.Lane.Enc.Send.roots_of_recv

-- K1-1c: formMade left sides and the book update (Lane/Enc/SendForm)
#print axioms FlashVerify.Lane.Enc.Send.readE_eq_entry
#print axioms FlashVerify.Lane.Enc.Send.readE_front
#print axioms FlashVerify.Lane.Enc.Send.readE_coeff
#print axioms FlashVerify.Lane.Enc.Send.formMade_units
#print axioms FlashVerify.Lane.Enc.Send.ProdE
#print axioms FlashVerify.Lane.Enc.Send.Coeff.circuit
#print axioms FlashVerify.Lane.Enc.Send.front_rows
#print axioms FlashVerify.Lane.Enc.Send.entry_rows
#print axioms FlashVerify.Lane.Enc.Send.coeff_rows
#print axioms FlashVerify.Lane.Enc.Send.recvP_book

-- K1-1d: a whole sample row as one gadget; loopRows; spec from rows (Lane/Enc/SendRow, SendAll)
#print axioms FlashVerify.Lane.Enc.Send.Prod1
#print axioms FlashVerify.Lane.Enc.Send.UnitE
#print axioms FlashVerify.Lane.Enc.Send.RowE
#print axioms FlashVerify.Lane.Enc.Send.row_iff
#print axioms FlashVerify.Lane.Enc.Send.sampleRow_cells
#print axioms FlashVerify.Lane.Enc.Send.padMade_part
#print axioms FlashVerify.Lane.Enc.Send.loopRows_some
#print axioms FlashVerify.Lane.Enc.Send.loopRows_all
#print axioms FlashVerify.Lane.Enc.Send.loopRows_forms
#print axioms FlashVerify.Lane.Enc.Send.spec_of_rows

-- K1-4: variant C first segment (FlashVerify/Lane/Enc/K1First.lean)
#print axioms FlashVerify.Lane.Enc.K1First.firstOwn_of_spec
#print axioms FlashVerify.Lane.Enc.K1First.firstSegmentOpening_of_spec

-- K1-3: variant B later moment (FlashVerify/Lane/Enc/K1Later.lean)
#print axioms FlashVerify.Lane.Enc.K1Later.laterOwn_of_spec
#print axioms FlashVerify.Lane.Enc.K1Later.commitOwn_of_spec

-- SW-1 (Positions)
#print axioms FlashVerify.Lane.Enc.Positions.circuit
#print axioms FlashVerify.Lane.Enc.Positions.g34
#print axioms FlashVerify.Lane.Enc.Positions.ofDraws_eq

-- SW-0/0b (SwitchSizes, SwitchState)
#print axioms FlashVerify.Lane.Enc.SwitchSizes.stored_numbers
#print axioms FlashVerify.Lane.Enc.SwitchState.cells_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.frag_of_cells
#print axioms FlashVerify.Lane.Enc.SwitchState.agree_of_frag
#print axioms FlashVerify.Lane.Enc.SwitchState.toFrag_fragW
#print axioms FlashVerify.Lane.Enc.SwitchState.frag_of_cellsW_stored
#print axioms FlashVerify.Lane.Enc.SwitchState.nCells_le
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_row_length
#print axioms FlashVerify.Lane.Enc.SwitchState.perDraw_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.fits_of_shape

-- SW-2 (Loc)
#print axioms FlashVerify.Lane.Enc.Loc.circuit
#print axioms FlashVerify.Lane.Enc.Loc.loc_sound
#print axioms FlashVerify.Lane.Enc.Loc.prover_of
#print axioms FlashVerify.Lane.Enc.Loc.loc_g34

-- SW-4 (Target)
#print axioms FlashVerify.Lane.Enc.Target.circuit
#print axioms FlashVerify.Lane.Enc.Target.targetOk_of_spec
#print axioms FlashVerify.Lane.Enc.Target.spec_of_targetOk
#print axioms FlashVerify.Lane.Enc.Target.targetOk_of_holds
#print axioms FlashVerify.Lane.Enc.Target.holds_of_targetOk

-- SW-5 (Rows)
#print axioms FlashVerify.Lane.Enc.Rows.circuit
#print axioms FlashVerify.Lane.Enc.Rows.rowsL_of_spec
#print axioms FlashVerify.Lane.Enc.Rows.rowsCan_of_spec
#print axioms FlashVerify.Lane.Enc.Rows.guards
#print axioms FlashVerify.Lane.Enc.Rows.keptLens_eq
#print axioms FlashVerify.Lane.Enc.Rows.keptLen_le_two

-- SW-3 (ReadOld)
#print axioms FlashVerify.Lane.Enc.ReadOld.readOld_eq
#print axioms FlashVerify.Lane.Enc.ReadOld.readOld_inv_cells
#print axioms FlashVerify.Lane.Enc.ReadOld.readOld_of_slots
#print axioms FlashVerify.Lane.Enc.ReadOld.PosList.circuit

-- SW-3b (ReadOldSymbols)
#print axioms FlashVerify.Lane.Enc.ReadOld.Sym.rows_read
#print axioms FlashVerify.Lane.Enc.ReadOld.Sym.rows_some
#print axioms FlashVerify.Lane.Enc.ReadOld.SymC.circuit
#print axioms FlashVerify.Lane.Enc.ReadOld.Glue.rowsSymbols_cells
#print axioms FlashVerify.Lane.Enc.ReadOld.Glue.rows_of_spec
#print axioms FlashVerify.Lane.Enc.ReadOld.Glue.readOld_eq'
#print axioms FlashVerify.Lane.Enc.ReadOld.Plan.loc_trees_full

-- K1-6: no openings; root slots = carry (FlashVerify/Lane/Enc/Slots.lean)
#print axioms FlashVerify.Lane.Enc.Slots.sendOwn_reads_no_openings
#print axioms FlashVerify.Lane.Enc.Slots.stateOf_opened
#print axioms FlashVerify.Lane.Enc.Slots.treesSent_new
#print axioms FlashVerify.Lane.Enc.Slots.partsLaid_src
#print axioms FlashVerify.Lane.Enc.Slots.sampleLoop_slots
#print axioms FlashVerify.Lane.Enc.Slots.spec_slots
#print axioms FlashVerify.Lane.Enc.Slots.carry_reads_new_root
#print axioms FlashVerify.Lane.Enc.Slots.spec_carry

-- K2-1: the switch's step (Lane/Enc/K2Step)
#print axioms FlashVerify.Lane.Enc.K2Step.switchE_of
#print axioms FlashVerify.Lane.Enc.K2Step.switchE_iff
#print axioms FlashVerify.Lane.Enc.K2Step.sendByL8_iff_spec
#print axioms FlashVerify.Lane.Enc.K2Step.Tail.circuit
#print axioms FlashVerify.Lane.Enc.K2Step.switchE_of_rows
#print axioms FlashVerify.Lane.Enc.K2Step.rows_of_switchE
#print axioms FlashVerify.Lane.Enc.K2Step.rows_iff

-- K2-2 (K2Behind)
#print axioms FlashVerify.Lane.Enc.K2Behind.closeLedgerG_of
#print axioms FlashVerify.Lane.Enc.K2Behind.closeLedgerG_iff
#print axioms FlashVerify.Lane.Enc.K2Behind.g31_of_lt
#print axioms FlashVerify.Lane.Enc.K2Behind.joinG_of
#print axioms FlashVerify.Lane.Enc.K2Behind.joinG_iff
#print axioms FlashVerify.Lane.Enc.K2Behind.addRowsG_of
#print axioms FlashVerify.Lane.Enc.K2Behind.codes_S3
#print axioms FlashVerify.Lane.Enc.K2Behind.behind_of_cells

-- K2-3..5: decideWith from rows (Lane/Enc/K2Common, K2ChainFirst, K2HeadSwitch, K2FinishSwitch)
#print axioms FlashVerify.Lane.Enc.K2Common.plan1_iff
#print axioms FlashVerify.Lane.Enc.K2Common.answersMax_switch_mask
#print axioms FlashVerify.Lane.Enc.K2Common.fits_iff
#print axioms FlashVerify.Lane.Enc.K2Common.shape_of_roundsFit
#print axioms FlashVerify.Lane.Enc.K2Common.shape_noDigest
#print axioms FlashVerify.Lane.Enc.K2Common.allTaken_iff
#print axioms FlashVerify.Lane.Enc.K2Common.rightGroup_iff
#print axioms FlashVerify.Lane.Enc.K2Common.Grp.circuit
#print axioms FlashVerify.Lane.Enc.K2Common.rightGroup_of_cells
#print axioms FlashVerify.Lane.Enc.K2Common.switchE_of_rest
#print axioms FlashVerify.Lane.Enc.K2Common.rest_of_switchE
#print axioms FlashVerify.Lane.Enc.K2ChainFirst.decide_of_rows
#print axioms FlashVerify.Lane.Enc.K2ChainFirst.step_of_rows
#print axioms FlashVerify.Lane.Enc.K2ChainFirst.rows_of_decide
#print axioms FlashVerify.Lane.Enc.K2HeadSwitch.decide_of_rows
#print axioms FlashVerify.Lane.Enc.K2HeadSwitch.step_of_rows
#print axioms FlashVerify.Lane.Enc.K2HeadSwitch.rows_of_decide
#print axioms FlashVerify.Lane.Enc.K2FinishSwitch.decide_of_rows
#print axioms FlashVerify.Lane.Enc.K2FinishSwitch.step_of_rows
#print axioms FlashVerify.Lane.Enc.K2FinishSwitch.rows_of_decide
#print axioms FlashVerify.Lane.Enc.K1Later.commitAtS_of_spec

-- K2-2b: K2-2's hypotheses as rows (Lane/Enc/K2Join)
#print axioms FlashVerify.Lane.Enc.K2Join.Join.circuit
#print axioms FlashVerify.Lane.Enc.K2Join.joinL_of_spec
#print axioms FlashVerify.Lane.Enc.K2Join.spec_of_joinL
#print axioms FlashVerify.Lane.Enc.K2Join.joinG_of_spec
#print axioms FlashVerify.Lane.Enc.K2Join.spec_of_joinG
#print axioms FlashVerify.Lane.Enc.K2Join.foldlM_ok
#print axioms FlashVerify.Lane.Enc.K2Join.ledger_of_lt
#print axioms FlashVerify.Lane.Enc.K2Join.joinG_g
#print axioms FlashVerify.Lane.Enc.K2Join.joinG_kept
#print axioms FlashVerify.Lane.Enc.K2Join.maskRows_zero
#print axioms FlashVerify.Lane.Enc.K2Join.memOk_S3
#print axioms FlashVerify.Lane.Enc.K2Join.add_of_fits
#print axioms FlashVerify.Lane.Enc.K2Join.inRange_of_rep
#print axioms FlashVerify.Lane.Enc.K2Join.behind_of_rows
#print axioms FlashVerify.Lane.Enc.K2Join.SeatNew
#print axioms FlashVerify.Lane.Enc.K2Join.SeatOld
#print axioms FlashVerify.Lane.Enc.K2Join.seatedAt_of
#print axioms FlashVerify.Lane.Enc.K2Join.AddFits.checkBehind
#print axioms FlashVerify.Lane.Enc.K2Join.AddFits.seated

-- K2-6: the 25 K2 instances (Lane/Enc/K2Instances)
#print axioms FlashVerify.Lane.Enc.K2Instances.rows_census
#print axioms FlashVerify.Lane.Enc.K2Instances.rows_proof_K2
#print axioms FlashVerify.Lane.Enc.K2Instances.row_shape
#print axioms FlashVerify.Lane.Enc.K2Instances.planOk_row
#print axioms FlashVerify.Lane.Enc.K2Instances.plan1_row
#print axioms FlashVerify.Lane.Enc.K2Instances.numsAt_grp
#print axioms FlashVerify.Lane.Enc.K2Instances.fields_of_rounds
#print axioms FlashVerify.Lane.Enc.K2Instances.sent_made
#print axioms FlashVerify.Lane.Enc.K2Instances.p2_made
#print axioms FlashVerify.Lane.Enc.K2Instances.rowOf_made
#print axioms FlashVerify.Lane.Enc.K2Instances.planOk_made
#print axioms FlashVerify.Lane.Enc.K2Instances.lot_p2
#print axioms FlashVerify.Lane.Enc.K2Instances.spots_fit
#print axioms FlashVerify.Lane.Enc.K2Instances.skel_fit
#print axioms FlashVerify.Lane.Enc.K2Instances.rows_stands
#print axioms FlashVerify.Lane.Enc.K2Instances.logC_of
#print axioms FlashVerify.Lane.Enc.K2Instances.logZ_of
#print axioms FlashVerify.Lane.Enc.K2Instances.lengths_of

-- K1-1e: the K1 send gadget as one circuit (Lane/Enc/SendCircuit)
#print axioms FlashVerify.Lane.Enc.Send.WordOk.circuit
#print axioms FlashVerify.Lane.Enc.Send.BetaOk.circuit
#print axioms FlashVerify.Lane.Enc.Send.VecOk.circuit
-- route (A), sites (ii)/(iii): BetaOk strengthened to Ok ∧ Below; VecOkB for the K2 close row
#print axioms FlashVerify.Lane.Enc.Send.WordOkB.circuit
#print axioms FlashVerify.Lane.Enc.Send.wordOkB_req
#print axioms FlashVerify.Lane.Enc.Send.BetaLimbs.circuit
#print axioms FlashVerify.Lane.Enc.Send.betaLimbs_req
#print axioms FlashVerify.Lane.Enc.Send.betaOk_req
#print axioms FlashVerify.Lane.Enc.Send.VecOkB.circuit
#print axioms FlashVerify.Lane.Enc.Send.vecOkB_req
#print axioms FlashVerify.Lane.Enc.Send.DrawnR.circuit
#print axioms FlashVerify.Lane.Enc.Send.CntR.circuit
#print axioms FlashVerify.Lane.Enc.Send.RootsR.circuit
#print axioms FlashVerify.Lane.Enc.Send.circuit
#print axioms FlashVerify.Lane.Enc.Send.seedsOk_cut_iff
#print axioms FlashVerify.Lane.Enc.Send.elems_eq
#print axioms FlashVerify.Lane.Enc.Send.answers_eq
#print axioms FlashVerify.Lane.Enc.Send.admitAll_some
#print axioms FlashVerify.Lane.Enc.Send.admitAll_roots
#print axioms FlashVerify.Lane.Enc.Send.admits_of_plan
#print axioms FlashVerify.Lane.Enc.Send.sound
#print axioms FlashVerify.Lane.Enc.Send.complete
#print axioms FlashVerify.Lane.Enc.Send.spec_of_circuit
#print axioms FlashVerify.Lane.Enc.Send.circuit_of_sendP
#print axioms FlashVerify.Lane.Enc.Send.spec_of_holds

-- K1-1f: the sample rows in the send circuit (Lane/Enc/SendRows)
#print axioms FlashVerify.Lane.Enc.Send.EqExt.circuit
#print axioms FlashVerify.Lane.Enc.Send.rowA
#print axioms FlashVerify.Lane.Enc.Send.both
#print axioms FlashVerify.Lane.Enc.Send.allA
#print axioms FlashVerify.Lane.Enc.Send.circuitRows
#print axioms FlashVerify.Lane.Enc.Send.toE_extV
#print axioms FlashVerify.Lane.Enc.Send.seedV_read
#print axioms FlashVerify.Lane.Enc.Send.cut_eq_seedE
#print axioms FlashVerify.Lane.Enc.Send.rowSpec_iff_cells
#print axioms FlashVerify.Lane.Enc.Send.rowsOk_iff_cells
#print axioms FlashVerify.Lane.Enc.Send.row_bound
#print axioms FlashVerify.Lane.Enc.Send.msgs_bound
#print axioms FlashVerify.Lane.Enc.Send.admitAll_other
#print axioms FlashVerify.Lane.Enc.Send.admitAll_rows
#print axioms FlashVerify.Lane.Enc.Send.soundRows
#print axioms FlashVerify.Lane.Enc.Send.completeRows
#print axioms FlashVerify.Lane.Enc.Send.rows_of_holds
#print axioms FlashVerify.Lane.Enc.Send.circuitRows_of_sendP

-- K1-C (K1 send chunk kind)
#print axioms FlashVerify.Lane.Enc.K1Chunk.segment_of_facts
#print axioms FlashVerify.Lane.Enc.K1Chunk.drawnOf_plain
#print axioms FlashVerify.Lane.Enc.K1Chunk.extWordsOf_ne_zero
#print axioms FlashVerify.Lane.Enc.K1Chunk.drawn_eq_seeds
#print axioms FlashVerify.Lane.Enc.K1Chunk.roundOK_seeds
#print axioms FlashVerify.Lane.Enc.K1Chunk.soundnessS
#print axioms FlashVerify.Lane.Enc.K1Chunk.rowS
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepSoundness
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepCompleteness
#print axioms FlashVerify.Lane.Enc.K1Chunk.step_ok
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepN
#print axioms FlashVerify.Lane.Enc.K1Chunk.kind
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.e1_tie
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.K1_tie
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.size_eq
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensemble
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensemble_soundness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.chunkSoundR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Export.exported_soundness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.limbs_sound
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.limbs_complete
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adaptSoundness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adaptCompleteness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adapt
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.tie_send
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensemble_soundnessS
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.chunkSoundRS

-- K1-Cr: the K1 chunk keeps its sample rows (Lane/Enc/K1R{Seq,Rows,Step,Ensemble,Send,Export})
#print axioms FlashVerify.Lane.Enc.K1Chunk.relR_unique
#print axioms FlashVerify.Lane.Enc.K1Chunk.relR_total
#print axioms FlashVerify.Lane.Enc.K1Chunk.RR
#print axioms FlashVerify.Lane.Enc.K1Chunk.segment_of_factsR
#print axioms FlashVerify.Lane.Enc.Send.formMade_shape
#print axioms FlashVerify.Lane.Enc.Send.loopRows_shaped
#print axioms FlashVerify.Lane.Enc.Send.soundRowsS
#print axioms FlashVerify.Lane.Enc.Send.msgs_unique
#print axioms FlashVerify.Lane.Enc.Send.msgsBound_congr
#print axioms FlashVerify.Lane.Enc.Send.map_rows_eq
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepSoundnessR
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepCompletenessR
#print axioms FlashVerify.Lane.Enc.K1Chunk.step_okR
#print axioms FlashVerify.Lane.Enc.K1Chunk.stepNR
#print axioms FlashVerify.Lane.Enc.K1Chunk.kindR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensembleR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensemble_soundnessR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.chunkSoundRR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.canonW_of
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.canonB_of
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.bdK_unique
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.allA_len
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.allA_guar
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.rowsK
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adaptRSoundness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adaptRCompleteness
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.adaptR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.tie_sendR
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.ensemble_soundnessRS
#print axioms FlashVerify.Lane.Enc.K1Chunk.Inst.chunkSoundRRS
#print axioms FlashVerify.Lane.Enc.K1Chunk.Export.exported_soundnessR

#print axioms FlashVerify.Lane.Enc.K1Plain.decide_of_circuit
#print axioms FlashVerify.Lane.Enc.K1Plain.sendOwn_of_circuit
#print axioms FlashVerify.Lane.Enc.K1First.firstOwn_of_circuit
#print axioms FlashVerify.Lane.Enc.K1Later.laterOwn_of_circuit

-- K1-3c: K1-3/K1-4's carried-record tests as rows (FlashVerify/Lane/Enc/K1Frame.lean)
#print axioms FlashVerify.Lane.Enc.K1Frame.Later.circuit
#print axioms FlashVerify.Lane.Enc.K1Frame.later_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_later
#print axioms FlashVerify.Lane.Enc.K1Frame.Commit.circuit
#print axioms FlashVerify.Lane.Enc.K1Frame.commit_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_commit
#print axioms FlashVerify.Lane.Enc.K1Frame.Tree.circuit
#print axioms FlashVerify.Lane.Enc.K1Frame.commitOne_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_commitOne
#print axioms FlashVerify.Lane.Enc.K1Frame.commitBehind_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.rows_of_commitBehind
#print axioms FlashVerify.Lane.Enc.K1Frame.Owed.circuit
#print axioms FlashVerify.Lane.Enc.K1Frame.owed_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_owed
#print axioms FlashVerify.Lane.Enc.K1Frame.Opening.circuit
#print axioms FlashVerify.Lane.Enc.K1Frame.first_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_first
#print axioms FlashVerify.Lane.Enc.K1Frame.joinP_of_spec
#print axioms FlashVerify.Lane.Enc.K1Frame.spec_of_joinP
#print axioms FlashVerify.Lane.Enc.K1Frame.joinAll_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.rows_of_joinAll
#print axioms FlashVerify.Lane.Enc.K1Frame.joinOwnP_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.rows_of_joinOwnP
#print axioms FlashVerify.Lane.Enc.K1Frame.laterOwn_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.commitOwn_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.commitAtS_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.firstOwn_of_rows
#print axioms FlashVerify.Lane.Enc.K1Frame.othersOf_frame₀
#print axioms FlashVerify.Lane.Enc.K1Frame.firstSegmentOpening_of_rows

/-! K2-C (chunk A: K2 split by opening positions) -/
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.step_mid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.step_mid_inv
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.step_close
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.step_close_if
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.step_close_words
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.run_mid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.block_of_runs
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.runs_of_block
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.capCuts
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.capPos_mid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeq.capPos_close
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.logOf_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.rel_unique
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.rel
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.step
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.log_next
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.stepOK
#print axioms FlashVerify.Lane.Enc.K2Chunk.place_cap
#print axioms FlashVerify.Lane.Enc.K2Chunk.kind
#print axioms FlashVerify.Lane.Enc.K2Chunk.ensemble
#print axioms FlashVerify.Lane.Enc.K2Chunk.chunkSoundR
#print axioms FlashVerify.Lane.Enc.K2Chunk.ensemble_indep
#print axioms FlashVerify.Lane.Enc.K2Chunk.chunkSoundR_all
-- K2-Cf (forest leaf binding)
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.ForestPull.circuit
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.lf_of
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.spec_of
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.msg_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.sound_of
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.opens_of
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.circuit
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.stepSoundness
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.stepCompleteness
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.step_binds
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.LeafG.none
#print axioms FlashVerify.Lane.Enc.K2Chunk.gr
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.idx_value
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.bound_of
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.circuit
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.colG
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.pair_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.pair_completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.pairCirc
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.pair_sound
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.pairG
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.colG3
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.colG3_bound
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.step_binds3
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.rest_of_behind
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.rest_of_behindRows
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.close_link
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.close_of_decide
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.block_of_decide
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.close_head
#print axioms FlashVerify.Lane.Enc.K2ChunkClose.close_finish
-- K2-C rounds chunk (Lane/Enc/K2ChunkRounds)
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.cellsOf_roundsOf
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.rForm_append_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.rForm_roundsOf
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.encS_binds
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.encO_binds
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.digestOf_emptyD
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.stepSoundness
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.stepCompleteness
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.step
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.step_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.place_cap0
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.open_of_spec
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.segment0
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.stepOK
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.guards
-- K2-C rounds chunk part 2 (Lane/Enc/K2ChunkRoundsInst)
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.eval_ansSV
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.eval_ansRV
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.ans_items
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepTSoundness
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepTCompleteness
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepT
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepT_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.drawnOf_loc
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.tied
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.g34
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepOKT
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.entrySoundness
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.entryCompleteness
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.entry
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.entryOKF
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.kindR
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.entry_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.round_ne
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.blake_names
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.kindRB

-- K2-6b: plan facts at the 25 stored K2 instances (Lane/Enc/K2Plan)
#print axioms FlashVerify.Lane.Enc.K2Plan.group_get
#print axioms FlashVerify.Lane.Enc.K2Plan.links_length
#print axioms FlashVerify.Lane.Enc.K2Plan.target_eq
#print axioms FlashVerify.Lane.Enc.K2Plan.row_groups
#print axioms FlashVerify.Lane.Enc.K2Plan.target_made
#print axioms FlashVerify.Lane.Enc.K2Plan.restMain
#print axioms FlashVerify.Lane.Enc.K2Plan.keptPos_all
#print axioms FlashVerify.Lane.Enc.K2Plan.answersMax_all
#print axioms FlashVerify.Lane.Enc.K2Plan.answersMax_row
#print axioms FlashVerify.Lane.Enc.K2Plan.plan1_row
#print axioms FlashVerify.Lane.Enc.K2Plan.answersMax_mask_row
#print axioms FlashVerify.Lane.Enc.K2Plan.keptPos_row
#print axioms FlashVerify.Lane.Enc.K2Plan.ownNotices_record
#print axioms FlashVerify.Lane.Enc.K2Plan.answersMax_record
#print axioms FlashVerify.Lane.Enc.K2Plan.addFits_target_record
#print axioms FlashVerify.Lane.Enc.K2Plan.old_logN
#print axioms FlashVerify.Lane.Enc.K2Plan.hcode
#print axioms FlashVerify.Lane.Enc.K2Plan.firstRecord_codes
#print axioms FlashVerify.Lane.Enc.K2Plan.numsAt_codes
#print axioms FlashVerify.Lane.Enc.K2Plan.codes_made
#print axioms FlashVerify.Lane.Enc.K2Plan.headPlanOk_stored
#print axioms FlashVerify.Lane.Enc.K2Plan.keptSizes_all
#print axioms FlashVerify.Lane.Enc.K2Plan.scalarNumbers_all
#print axioms FlashVerify.Lane.Enc.K2Plan.keptNumbers_all
#print axioms FlashVerify.Lane.Enc.K2Plan.headPlanOk_blank
#print axioms FlashVerify.Lane.Enc.K2Plan.hcode_frame
#print axioms FlashVerify.Lane.Enc.K2Plan.answersMax_carried
#print axioms FlashVerify.Lane.Enc.K2Plan.hcode_carried
#print axioms FlashVerify.Lane.Enc.K2Plan.codes_of_run
#print axioms FlashVerify.Lane.Enc.K2Plan.plan1_record
#print axioms FlashVerify.Lane.Enc.K2Plan.padFold
#print axioms FlashVerify.Lane.Enc.K2Plan.switchParts_length
#print axioms FlashVerify.Lane.Enc.K2Plan.scalView_congr
#print axioms FlashVerify.Lane.Enc.K2Plan.keptShapes_all
#print axioms FlashVerify.Lane.Enc.K2Plan.scalarNumbers_record
#print axioms FlashVerify.Lane.Enc.K2Plan.keptNumbers_point_all
#print axioms FlashVerify.Lane.Enc.K2Plan.viewNumbers_record
-- SW-0c (SwitchWidths; carried bound is superseded by the 8 Nov lead decision, SW-0e)
#print axioms FlashVerify.Lane.Enc.SwitchWidths.frame_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.genLen_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.gen_ok
#print axioms FlashVerify.Lane.Enc.SwitchWidths.swRows_shape
#print axioms FlashVerify.Lane.Enc.SwitchWidths.carried_ok
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tenant_ok
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tenantLen_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.fitsShape_stored
#print axioms FlashVerify.Lane.Enc.SwitchWidths.fits_stored

-- SW-2b (Loc code tie), SW-3c (g16Ok converse, h = 0 circuit)
#print axioms FlashVerify.Lane.Enc.Loc.loc_sound_code
#print axioms FlashVerify.Lane.Enc.Loc.repCode_of_plan
#print axioms FlashVerify.Lane.Enc.Loc.repCode_of_ok
#print axioms FlashVerify.Lane.Enc.Loc.codeLog_full
#print axioms FlashVerify.Lane.Enc.ReadOld.Sym.g16Ok_of_rows
#print axioms FlashVerify.Lane.Enc.ReadOld.Sym.g16Ok_iff
#print axioms FlashVerify.Lane.Enc.ReadOld.SymC.circuitH0
#print axioms FlashVerify.Lane.Enc.ReadOld.Glue.rows_of_spec0

-- SW-0e/SW-0i (blob layout: FragB, LaidB on CutHashI, handle width 8; SW-0i: widthB = 1413,
-- generator rows recomputed from their targets, c/d[1] from K12)
#print axioms FlashVerify.Lane.Enc.SwitchState.laidB_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.frag_of_cellsW
#print axioms FlashVerify.Lane.Enc.SwitchState.frag_of_cellsW_stored
#print axioms FlashVerify.Lane.Enc.SwitchState.widthB_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.expand_stored
#print axioms FlashVerify.Lane.Enc.SwitchWidths.gen_tail
#print axioms FlashVerify.Lane.Enc.SwitchWidths.gens_map_setTarget
#print axioms FlashVerify.Lane.Enc.SwitchWidths.gens_setTarget
#print axioms FlashVerify.Lane.Enc.SwitchWidths.genAt_eq

-- SW-0j (relational K12 interface for c: K12RecomputeR.AtR; agreement up to the carried form)
#print axioms FlashVerify.Lane.Enc.SwitchState.agree_of_fragR
#print axioms FlashVerify.Lane.Enc.SwitchWidths.expand_old

-- SW-3t (BookTie: staticOk/g16Ok from upstream's ReadFits at reached states)
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.staticOk_of_readOld
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.staticOk_carried
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.StaticFits.static_ok
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.StaticFits.g16_ok
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.StaticFits.of_readFits
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.StaticFits.older
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.g16Ok_of_readFits
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.depth_written
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.logW_eq
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.link_staticFits
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.head_staticFits
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.fin_staticFits

-- SW-0f/0g (d[0] as Batch's CanonD blob; exact-replay history HistB)
#print axioms FlashVerify.Lane.Enc.SwitchState.prevPosW_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.histPre_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.HistB.cells_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.widthA_eq

-- SW-3d (staticOk/g16Ok checked in the circuit on the live record)
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.ok_of_spec
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.spec_of_ok
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.circuit
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.live_soundness
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.live_completeness
#print axioms FlashVerify.Lane.Enc.ReadOld.Live.readOld_live
-- K2-Ct: static read checks from reached states and the actual sending.
#print axioms FlashVerify.Lane.Enc.K2ReadFits.older_of_send
#print axioms FlashVerify.Lane.Enc.K2ReadFits.readFits_of_static
#print axioms FlashVerify.Lane.Enc.K2ReadFits.staticFits_of_clauses
#print axioms FlashVerify.Lane.Enc.K2ReadFits.pos_logN_of_loc
#print axioms FlashVerify.Lane.Enc.K2ReadFits.pos_logN_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.allTied_of_five
#print axioms FlashVerify.Lane.Enc.K2ReadFits.readFits_of_columns
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Link.staticFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Link.readFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Link.staticOk_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Link.g16Ok_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Head.staticFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Head.readFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Head.staticOk_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Head.g16Ok_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Finish.staticFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Finish.readFits_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Finish.staticOk_of_run
#print axioms FlashVerify.Lane.Enc.K2ReadFits.Finish.g16Ok_of_run

-- SW-0h (SEND seed slot priced; producer slot open)
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rounds_written
#print axioms FlashVerify.Lane.Enc.SwitchWidths.plan_sends
#print axioms FlashVerify.Lane.Enc.SwitchWidths.cutW_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sendsW_one
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sendsW_length
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sendsW_drawE
#print axioms FlashVerify.Lane.Enc.SwitchWidths.seedW_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.widthA_seed
#print axioms FlashVerify.Lane.Enc.SwitchWidths.plan_before
#print axioms FlashVerify.Lane.Enc.SwitchWidths.beforeW_poss
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseRow.stepOK_close
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseRow.kindClose

-- K2-Cw: rowL per added row checked in the circuit (Lane/Enc/K2RowCheck; lead audit of add_of_fits)
#print axioms FlashVerify.Lane.Enc.K2RowCheck.RowL.circuit
#print axioms FlashVerify.Lane.Enc.K2RowCheck.rowL_soundness
#print axioms FlashVerify.Lane.Enc.K2RowCheck.rowL_completeness
#print axioms FlashVerify.Lane.Enc.K2RowCheck.rowL_of_cells
#print axioms FlashVerify.Lane.Enc.K2RowCheck.cells_of_rowL
#print axioms FlashVerify.Lane.Enc.K2RowCheck.rowL_of_addRowsFrom
#print axioms FlashVerify.Lane.Enc.K2RowCheck.rowL_of_addRowsG
#print axioms FlashVerify.Lane.Enc.K2RowCheck.add_of_rows
#print axioms FlashVerify.Lane.Enc.K2RowCheck.behind_of_rows'

-- K2-C close circuit (Lane/Enc/K2ChunkCloseCirc)
-- `ext_eval` under its FULL name: the gate flagged it as audited only by a BARE-NAME match
-- against `FlashVerify.Lane.Prox.Record.ext_eval`, a different namespace, so a Prox lemma was
-- standing in for an Enc one (branch-check's `:582` substring match).
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.ext_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.side_link
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.side_head
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.side_fin
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.behind_of_live
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.close_core
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.logRe_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.logRe_completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.LogRe
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.chain
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.open_of
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.cell_core
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.dAt_map
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.comapG
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.comapA
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.comapC
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.dec_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.locOk_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.locOk_completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.joins_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.joins_completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.ch_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.g16Of_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.wLive
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.wG16
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.close_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.close_completeness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.close
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.behindRest
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.close_sound
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.closeG
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.segment_fused
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.stepOK_fused

-- K2-C rounds ensemble (Lane/Enc/RoundSeeds, RoundLoc, K2ChunkRoundsEns)
#print axioms FlashVerify.Lane.Enc.RoundSeeds.layout
#print axioms FlashVerify.Lane.Enc.RoundSeeds.drawn_eq
#print axioms FlashVerify.Lane.Enc.RoundSeeds.roundOK_of
#print axioms FlashVerify.Lane.Enc.RoundSeeds.words_of_firstTry
#print axioms FlashVerify.Lane.Enc.RoundSeeds.soundness
#print axioms FlashVerify.Lane.Enc.RoundSeeds.completeness
#print axioms FlashVerify.Lane.Enc.RoundSeeds.row
#print axioms FlashVerify.Lane.Enc.RoundSeeds.localLength_eq
#print axioms FlashVerify.Lane.Enc.RoundLoc.drawRound_loc
#print axioms FlashVerify.Lane.Enc.RoundLoc.roundOK_of
#print axioms FlashVerify.Lane.Enc.RoundLoc.soundness
#print axioms FlashVerify.Lane.Enc.RoundLoc.completeness
#print axioms FlashVerify.Lane.Enc.RoundLoc.row
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rowSeed_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rowLoc_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.names_nodup
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.ensemble
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.ensemble_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.chunkSoundR

-- K2-Cs record layout (Lane/Enc/K2Record, K2RecordInst)
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.cells_inj
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.blob
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.cells_canon
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.cells_dec
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.exists_cells
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.length_canon
#print axioms FlashVerify.Lane.Enc.K2Record.RV
#print axioms FlashVerify.Lane.Enc.K2Record.rv_guar
#print axioms FlashVerify.Lane.Enc.K2Record.rv_req
#print axioms FlashVerify.Lane.Enc.K2Record.get_put
#print axioms FlashVerify.Lane.Enc.K2Record.view
#print axioms FlashVerify.Lane.Enc.K2Record.bf
#print axioms FlashVerify.Lane.Enc.K2Record.hRV
#print axioms FlashVerify.Lane.Enc.K2Record.bf_dec
#print axioms FlashVerify.Lane.Enc.K2Record.hSt
#print axioms FlashVerify.Lane.Enc.K2Record.rootsOf_dec
#print axioms FlashVerify.Lane.Enc.K2Record.noneWaits_of_settled
#print axioms FlashVerify.Lane.Enc.K2Record.grpOf_dec
#print axioms FlashVerify.Lane.Enc.K2RecordInst.entries_A
#print axioms FlashVerify.Lane.Enc.K2RecordInst.size_openA
#print axioms FlashVerify.Lane.Enc.K2RecordInst.rvg
#print axioms FlashVerify.Lane.Enc.K2RecordInst.ensembleA
#print axioms FlashVerify.Lane.Enc.K2RecordInst.ensemble_soundnessA
#print axioms FlashVerify.Lane.Enc.K2RecordInst.chunkSoundRA

-- K2-Cs collision-tolerant record relation (Lane/Enc/K2ChunkCells, K2Record section 4)
#print axioms FlashVerify.Contract.binds_of_inj
#print axioms FlashVerify.Contract.RecForm.ofBlob
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.rel_unique
#print axioms FlashVerify.Contract.length_flatten_ofFn
#print axioms FlashVerify.Contract.flatten_ofFn_inj
#print axioms FlashVerify.Contract.Parts.bind
#print axioms FlashVerify.Contract.Parts.form
#print axioms FlashVerify.Contract.Parts.cells_d0
#print axioms FlashVerify.Contract.Parts.cells_core
#print axioms FlashVerify.Contract.Parts.cells_length
#print axioms FlashVerify.Contract.Ledger.byteCells_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.startOK_after_first

-- K2-Cp: K2's record split (Lane/Enc/K2RecordSplit; Contract.Parts with the rest blob)
#print axioms FlashVerify.Contract.Parts.restCells_length
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.canonOf_eq
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.ofSplit
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.k2Parts
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.cells_lengthK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.cell_core
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.cell_iRK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.cell_iSK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.cell_iGK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.size_openK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.ensemble_soundnessK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.chunkSoundRK

-- K2-hB: position-chunk soundness with the vertex collision bridge discharged.
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.ensemble_soundnessK'
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.chunkSoundRK'
#print axioms FlashVerify.Contract.Ledger.limbCells_inj
#print axioms FlashVerify.Contract.Ledger.limbCells_lt
#print axioms FlashVerify.Contract.limbsOf_inj

-- K2-Cr: forest roots in the record core, Rel ties frH, rounds row computes it
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.roots_of_rel
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.eval_rootsV
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.open_of_spec
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.stepOK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.rcRoots_k2
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.frS_k2
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.digestOf_rootsK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.step_roots_k2
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.step_binds3_rel
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG3.K2.colG3K

-- K2-C export (position chunks)
#print axioms FlashVerify.Lane.Enc.K2Chunk.Export.exported_soundness
#print axioms FlashVerify.Lane.Enc.K2Chunk.Export.exported_capCuts

-- K2-Cg: real three-group binding, RC-2 providers, forward log invariant
#print axioms FlashVerify.Lane.Enc.K2Chunk.LeafParams.gadget
#print axioms FlashVerify.Lane.Enc.K2Chunk.pair_channels
#print axioms FlashVerify.Lane.Enc.K2Chunk.col_channels
#print axioms FlashVerify.Lane.Enc.K2Chunk.leaf_guar
#print axioms FlashVerify.Lane.Enc.K2Chunk.leaf_req
#print axioms FlashVerify.Lane.Enc.K2Chunk.vertexBase
#print axioms FlashVerify.Lane.Enc.K2Chunk.gridBase
#print axioms FlashVerify.Lane.Enc.K2Chunk.gridBase_finished
#print axioms FlashVerify.Lane.Enc.K2Chunk.gridBase_channels
#print axioms FlashVerify.Lane.Enc.K2Chunk.gridBase_tables
#print axioms FlashVerify.Lane.Enc.K2Chunk.boundRel
#print axioms FlashVerify.Lane.Enc.K2Chunk.boundRel_empty
#print axioms FlashVerify.Lane.Enc.K2Chunk.rounds_chunkSpec_bound
#print axioms FlashVerify.Lane.Enc.K2Chunk.stepOK_bound
#print axioms FlashVerify.Lane.Enc.K2Chunk.hash_fresh
#print axioms FlashVerify.Lane.Enc.K2Chunk.kindWithLeaf
#print axioms FlashVerify.Lane.Enc.K2Chunk.kindB
#print axioms FlashVerify.Lane.Enc.K2Chunk.fresh
#print axioms FlashVerify.Lane.Enc.K2Chunk.notFin
#print axioms FlashVerify.Lane.Enc.K2Chunk.tables_eq
#print axioms FlashVerify.Lane.Enc.K2Chunk.assumptions
#print axioms FlashVerify.Lane.Enc.K2Chunk.chunkSpecR
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.rounds_ensemble_soundnessK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.rounds_chunkSoundRK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.positionEnsemble
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.positionEnsemble_indep
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.position_opened
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.position_opened_trees
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.rounds_bound_soundnessK
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.kindB
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.fresh
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.notFin
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.tables_eq
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.ensemble
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.chunkSoundR
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.ensemble_indep
#print axioms FlashVerify.Lane.Enc.K2Chunk.Unbound.chunkSoundR_all

-- K2-V: Batch's d[0] blob in K2 (BX-3 swap) and contract 18 (Lane/Enc/K2BatchSwap)
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.canonD_eq
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.d0_handle_k2
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.rounds_ensemble_soundnessB
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.rounds_chunkSoundRB
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.rounds_bound_soundnessB
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.ensemble_soundnessB'
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.chunkSoundRB'
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.position_openedB
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.expand_storedC
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.StE.refl
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.relE
#print axioms FlashVerify.Lane.Enc.K2BatchSwap.relE_rel
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.eqTab_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.g16_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.glK_len
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.closeGK
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.sw_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.close_guar
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.close_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.kindK
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.fresh
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.notFin
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.tables_eq
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.closeEnsemble
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.closeEnsemble_indep
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.close_ensemble_soundness
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.close_chunkSoundRK
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.close_capCuts

-- K2-CT2r: limb range check for hx (FlashVerify/Lane/Enc/K2LimbRange.lean)
#print axioms FlashVerify.Lane.Enc.K2LimbRange.Slot.circuit
#print axioms FlashVerify.Lane.Enc.K2LimbRange.LimbRows.circuit
#print axioms FlashVerify.Lane.Enc.K2LimbRange.rowSpec_append
#print axioms FlashVerify.Lane.Enc.K2LimbRange.hbd_of
#print axioms FlashVerify.Lane.Enc.K2LimbRange.slot_soundness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.slot_completeness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.slot_guar
#print axioms FlashVerify.Lane.Enc.K2LimbRange.slot_req
#print axioms FlashVerify.Lane.Enc.K2LimbRange.rows_soundness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.rows_completeness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.rows_guar
#print axioms FlashVerify.Lane.Enc.K2LimbRange.rows_req
-- route (A), the below-prime check (lead's ruling, 14 Nov)
#print axioms FlashVerify.Lane.Enc.K2LimbRange.val_cast_lt
#print axioms FlashVerify.Lane.Enc.K2LimbRange.top_iff
#print axioms FlashVerify.Lane.Enc.K2LimbRange.word_math
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_of_lt
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_of_witness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_complete_value
#print axioms FlashVerify.Lane.Enc.K2LimbRange.Below.circuit
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_soundness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_completeness
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_guar
#print axioms FlashVerify.Lane.Enc.K2LimbRange.below_req
#print axioms FlashVerify.Lane.Enc.K2LimbRange.hbelow_of
#print axioms FlashVerify.Lane.Enc.K2LimbRange.limb_bound_insufficient
-- route (A), sites (ii)/(iii): the close row's qbelow at the rounds' views
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.toU_lt_fieldPrimeWord
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.triple_below
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.vec_mem_below
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.roundsOf_wordsBelow
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.CSpec.rounds_wordsBelow

-- K2-CT2p: the opened columns' words below the prime (FlashVerify/Lane/Enc/K2ColsBelow.lean)
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.fieldPrimeWord_toNat
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.fieldPrimeWord_toNat_ne
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.ofNat_lt_fieldPrimeWord
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.word_below
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.colOf_below
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.colsOf_belowPrime
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.wordsOK_of_parts
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.colWordsBelow_append
#print axioms FlashVerify.Lane.Enc.K2Erased.congrF_of_congr
#print axioms FlashVerify.Lane.Enc.K2Erased.okE_fold_add
#print axioms FlashVerify.Lane.Enc.K2Erased.entry_okE
#print axioms FlashVerify.Lane.Enc.K2Erased.padEntryDet_stock
#print axioms FlashVerify.Lane.Enc.K2Erased.entry_eq_of_tie
#print axioms FlashVerify.Lane.Enc.K2Erased.congrA_of_congrF
#print axioms FlashVerify.Lane.Enc.K2Erased.distinctNats_eq
#print axioms FlashVerify.Lane.Enc.K2Erased.tensor_ok_eq
#print axioms FlashVerify.Lane.Enc.K2Erased.formFits_eq_fits
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.mem_colsL
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.getD_toList
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.colWordsBelow_of_rows
#print axioms FlashVerify.Lane.Enc.K2ColsBelow.colWordsBelow_of_names

-- K2-CT2: chunk guard (FlashVerify/Lane/Enc/K2ChunkGuard.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.stepOK_guard
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.stepOKT_guard
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.entryOKG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.freshG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.notFinG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.tables_eqG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.names_nodupG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.rounds_chunkSpec_guard
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.ensembleRG_indep
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.rounds_chunkSoundG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.freshPG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.notFinPG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.tables_eqPG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.chunkSpecPG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.ensemblePG_indep
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.chunkSpecPG_all
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.guard_facts
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.guard_inRange
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.guard_tied
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.guard_of_rel
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.rounds_guard_soundnessK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.rounds_chunkSoundGK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.ensemble_soundnessGK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.chunkSoundGK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.guardK_facts
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.roundsEnsembleGK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.positionEnsembleGK
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.ensembleRG
#print axioms FlashVerify.Lane.Enc.K2ChunkGuard.ensemblePG

-- K2-XR: rounds-chunk export (FlashVerify/Lane/Enc/K2RoundsExport.lean)
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.fwd_of_shift
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.exported_rounds
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.capS_h0
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.capS_hlen
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.exported_rounds_cap
#print axioms FlashVerify.Lane.Enc.K2RoundsExport.exportR

-- K2-CT3: close positions, PosSet (FlashVerify/Lane/Enc/K2ClosePos.lean)
#print axioms FlashVerify.Lane.Enc.K2ClosePos.P_big
#print axioms FlashVerify.Lane.Enc.K2ClosePos.mem_of_memOK
#print axioms FlashVerify.Lane.Enc.K2ClosePos.memOK_of_mem
#print axioms FlashVerify.Lane.Enc.K2ClosePos.inc_soundness
#print axioms FlashVerify.Lane.Enc.K2ClosePos.inc_completeness
#print axioms FlashVerify.Lane.Enc.K2ClosePos.posSpec_of_req
#print axioms FlashVerify.Lane.Enc.K2ClosePos.eval_incIn
#print axioms FlashVerify.Lane.Enc.K2ClosePos.pos_soundness
#print axioms FlashVerify.Lane.Enc.K2ClosePos.pos_completeness
#print axioms FlashVerify.Lane.Enc.K2ClosePos.vals_ofFn
#print axioms FlashVerify.Lane.Enc.K2ClosePos.cols_eq_listOf
#print axioms FlashVerify.Lane.Enc.K2ClosePos.cp_eq
#print axioms FlashVerify.Lane.Enc.K2ClosePos.pos_of_wire
#print axioms FlashVerify.Lane.Enc.K2ClosePos.groupsOf_rounds
#print axioms FlashVerify.Lane.Enc.K2ClosePos.colsOk_of
#print axioms FlashVerify.Lane.Enc.K2ClosePos.hc_of
#print axioms FlashVerify.Lane.Enc.K2ClosePos.map_eq_range
#print axioms FlashVerify.Lane.Enc.K2ClosePos.regroup_cols
#print axioms FlashVerify.Lane.Enc.K2ClosePos.flat_zip
#print axioms FlashVerify.Lane.Enc.K2ClosePos.ho_of
#print axioms FlashVerify.Lane.Enc.K2ClosePos.hw_of
#print axioms FlashVerify.Lane.Enc.K2ClosePos.map_slotOf
#print axioms FlashVerify.Lane.Enc.K2ClosePos.colsL_append
#print axioms FlashVerify.Lane.Enc.K2ClosePos.toF_word
#print axioms FlashVerify.Lane.Enc.K2ClosePos.hx_of
#print axioms FlashVerify.Lane.Enc.K2ClosePos.word_rowOf
#print axioms FlashVerify.Lane.Enc.K2ClosePos.rowOf_poss
#print axioms FlashVerify.Lane.Enc.K2ClosePos.Inc.circuit
#print axioms FlashVerify.Lane.Enc.K2ClosePos.PosSet.circuit

-- K2-SZ: per-switch size plan facts (FlashVerify/Lane/Enc/K2Sizes.lean)
#print axioms FlashVerify.Lane.Enc.K2Sizes.grp_target
#print axioms FlashVerify.Lane.Enc.K2Sizes.k_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.h_zero
#print axioms FlashVerify.Lane.Enc.K2Sizes.members_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.partsA_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.later_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.msg_facts
#print axioms FlashVerify.Lane.Enc.K2Sizes.kept_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.own_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.notices_le
#print axioms FlashVerify.Lane.Enc.K2Sizes.notices_tree
#print axioms FlashVerify.Lane.Enc.K2Sizes.piCells_w

-- K2-A1: K2 record in stage-part form (FlashVerify/Lane/Enc/K2RecordStage.lean)
#print axioms FlashVerify.Lane.Enc.K2RecordStage.ofFn_flatten_take
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.handle_eq_blob
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.handleCells_length
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.cells_length
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.bind
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.form_cells
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.cells_drop
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.cell_core
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.cells_handle
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.handleCells_copy
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.part_eq_of_handleCells
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.read_typed
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.split_blob
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.rel_unique
#print axioms FlashVerify.Lane.Enc.K2RecordStage.RecParts.rel_read
#print axioms FlashVerify.Lane.Enc.K2RecordStage.canonA_eq
#print axioms FlashVerify.Lane.Enc.K2RecordStage.partA_stage
#print axioms FlashVerify.Lane.Enc.K2RecordStage.partA_frozen
#print axioms FlashVerify.Lane.Enc.K2RecordStage.partA_inj
#print axioms FlashVerify.Lane.Enc.K2RecordStage.eq_rebuild
#print axioms FlashVerify.Lane.Enc.K2RecordStage.miscOf_canon
#print axioms FlashVerify.Lane.Enc.K2RecordStage.coreA_length
#print axioms FlashVerify.Lane.Enc.K2RecordStage.k_A
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cells_lengthA
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cells_dropA
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cell_coreA
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cell_coreKA
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cell_piA
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cells_stage
#print axioms FlashVerify.Lane.Enc.K2RecordStage.cells_frozen
#print axioms FlashVerify.Lane.Enc.K2RecordStage.stage_G
#print axioms FlashVerify.Lane.Enc.K2RecordStage.stage_O
#print axioms FlashVerify.Lane.Enc.K2RecordStage.stage_T
#print axioms FlashVerify.Lane.Enc.K2RecordStage.stage_Tg
#print axioms FlashVerify.Lane.Enc.K2RecordStage.frozen_D0
#print axioms FlashVerify.Lane.Enc.K2RecordStage.frozen_FR
#print axioms FlashVerify.Lane.Enc.K2RecordStage.frozen_FZ
#print axioms FlashVerify.Lane.Enc.K2RecordStage.frozen_M
#print axioms FlashVerify.Lane.Enc.K2RecordStage.stage_copy
#print axioms FlashVerify.Lane.Enc.K2RecordStage.frozen_copy
#print axioms FlashVerify.Lane.Enc.K2RecordStage.k2A_bind

-- K2-CT4b: close semantics, sampled and behind links (FlashVerify/Lane/Enc/K2CloseSemB.lean)
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.admitted_samp
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.admitP_samp
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.loop_samp
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.mapM_len
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.sendP_samp
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.samp_of_pre
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.hsamp_link
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.GI_of_gv
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.mem_iib
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.wmig_msg
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.join_inv
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.GI_join
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.GI_joins
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.ledger_keeps
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.ledger_step
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.withRow_grp
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.rowsFrom_keep
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.rows_keep
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.joinG_ok
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.fit_of
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.joins_ok
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.ext_val
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.ns_own
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.msg_at
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.firstBehind_ok
#print axioms FlashVerify.Lane.Enc.K2CloseSemB.behindF_link

-- K2-CB: close bridge (FlashVerify/Lane/Enc/K2CloseBridge.lean)
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.boundRel_rel
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSpec_bound
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRK_bound
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_ensemble_soundnessB
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRB
#print axioms FlashVerify.Lane.Enc.K2CloseBridge.close_chunkSoundRB_bound

-- K2-CT5: row L evaluation (FlashVerify/Lane/Enc/K2RowLEval.lean)
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowInputAt_eval
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rows_of_spec
#print axioms FlashVerify.Lane.Enc.K2RowLEval.length_of_view
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowL_of_eval
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowLTie_of_eval
#print axioms FlashVerify.Lane.Enc.K2RowLEval.sequence_honest
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowsEval_honest
#print axioms FlashVerify.Lane.Enc.K2RowLEval.foldl_rel
#print axioms FlashVerify.Lane.Enc.K2RowLEval.switchGenerators_untarget
#print axioms FlashVerify.Lane.Enc.K2RowLEval.mapM_rel
#print axioms FlashVerify.Lane.Enc.K2RowLEval.flatten_untarget
#print axioms FlashVerify.Lane.Enc.K2RowLEval.swRows_untarget
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowCheck
#print axioms FlashVerify.Lane.Enc.K2RowLEval.rowsEval

-- K2-VL: value law (FlashVerify/Lane/Enc/K2ValueLaw.lean)
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.StErased.refl
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.relErased_rel
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.stErased_rec
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.step_rec
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.runFrom_rec
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.rec_of_entry
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.inv_of_entry
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.rec_unique
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.firstFront_rows
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.firstBehind_rows
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.formAt_inSt
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.decide_keeps_frames
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.decide_orderAll
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.close_orderAll
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.closeStep_orderAll
#print axioms FlashVerify.Lane.Enc.K2ValueLaw.block_orderAll

-- K1-INST / K1-IDS: K1-side glue for K13's commitW (FlashVerify/Lane/Enc/K1Inst.lean)
#print axioms FlashVerify.Lane.Enc.K1Inst.exceptMap_eq_ok
#print axioms FlashVerify.Lane.Enc.K1Inst.sendAtS_keeps
#print axioms FlashVerify.Lane.Enc.K1Inst.atM4_sendAtS_keeps
#print axioms FlashVerify.Lane.Enc.K1Inst.messageW_eq
#print axioms FlashVerify.Lane.Enc.K1Inst.messageW_toOption
#print axioms FlashVerify.Lane.Enc.K1Inst.messageW_ok_iff
#print axioms FlashVerify.Lane.Enc.K1Inst.msgW_eq_of_lin
#print axioms FlashVerify.Lane.Enc.K1Inst.msgW_beq_of_lin
#print axioms FlashVerify.Lane.Enc.K1Inst.ids_size_of_spec
#print axioms FlashVerify.Lane.Enc.K1Inst.ids_size_of_plan
#print axioms FlashVerify.Lane.Enc.K1Inst.baseW_size
#print axioms FlashVerify.Lane.Enc.K1Inst.need_le_of_messageW
#print axioms FlashVerify.Lane.Enc.K1Inst.need_le_of_lin
#print axioms FlashVerify.Lane.Enc.K1Inst.need_le_ids_of_spec
#print axioms FlashVerify.Lane.Enc.K1Inst.need_le_ids_of_plan
#print axioms FlashVerify.Lane.Enc.K1Inst.sendAtS_of_circuit
#print axioms FlashVerify.Lane.Enc.K1Inst.sendingSeat_of_circuit

-- Added after the branch-check coverage warning (199 changed theorems had no #print axioms line)

-- (FlashVerify/Contract/BlobParts.lean)
#print axioms FlashVerify.Contract.Ledger.byteCells_length
#print axioms FlashVerify.Contract.Ledger.two8_lt_P
#print axioms FlashVerify.Contract.limbsOf_lt
#print axioms FlashVerify.Contract.limbsOf_length
#print axioms FlashVerify.Contract.two32_lt_P
#print axioms FlashVerify.Contract.cast_inj_of_lt
#print axioms FlashVerify.Contract.Ledger.limbCells_length
#print axioms FlashVerify.Contract.Parts.d0Cells_length
#print axioms FlashVerify.Contract.Parts.genCells_length

-- (FlashVerify/Lane/Enc/K2Chunk.lean)
#print axioms FlashVerify.Lane.Enc.K2Chunk.place_notFirst
#print axioms FlashVerify.Lane.Enc.K2Chunk.place_notLast
#print axioms FlashVerify.Lane.Enc.K2Chunk.size_cut
#print axioms FlashVerify.Lane.Enc.K2Chunk.size_logIn
#print axioms FlashVerify.Lane.Enc.K2Chunk.size_roots
#print axioms FlashVerify.Lane.Enc.K2Chunk.none_guar
#print axioms FlashVerify.Lane.Enc.K2Chunk.chan_name

-- (FlashVerify/Lane/Enc/K2ChunkCells.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.p32
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.logR_size
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.logOf_append
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.logR_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkCells.two_ne

-- (FlashVerify/Lane/Enc/K2ChunkCloseCirc.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.link_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.logRe_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.linksOf_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.linksOf_evalN
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.log_next'
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.emptyD_bytes
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.wordsE_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.g16In_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.liveR_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.liveA_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.liveOf_eval
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.liveR_eval'
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.gkOf_eval

-- (FlashVerify/Lane/Enc/K2ChunkCloseCirc2.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.wire_col
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.vals_poss
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.vals_col_length
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.drawn_of_rounds
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.wire_groups
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.acc_length
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc2.close_sound2

-- (FlashVerify/Lane/Enc/K2ChunkCloseEns.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseEns.hP3

-- (FlashVerify/Lane/Enc/K2ChunkExport.lean)
#print axioms FlashVerify.Lane.Enc.K2Chunk.Export.hTK
#print axioms FlashVerify.Lane.Enc.K2Chunk.Export.hLcK

-- (FlashVerify/Lane/Enc/K2ChunkLeaf.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.eval_getElem
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.eval_dBytes
#print axioms FlashVerify.Lane.Enc.K2ChunkLeaf.LeafCol.dw_of

-- (FlashVerify/Lane/Enc/K2ChunkLeafG.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.col_get
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.cells_get
#print axioms FlashVerify.Lane.Enc.K2ChunkLeafG.const_eval

-- (FlashVerify/Lane/Enc/K2ChunkRounds.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.word_eq
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.betaOf_toE
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.ixR_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.rep_inj
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.rCells_length
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.cellsOf_inj_canon
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.cells_openIn
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.cells_fields
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.toList_getD
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.handle_fields
#print axioms FlashVerify.Lane.Enc.K2ChunkRounds.q_ok

-- (FlashVerify/Lane/Enc/K2ChunkRoundsEns.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.round_ne2
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.chip_names
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.table_names
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.round_chip
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.base_tables
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.not_chip_table
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rc1_name
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rc2_name
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rc1_fresh
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below1_channels
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below1_finished
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below1_tables
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.rc2_fresh
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below_channels
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below_finished
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.below_tables
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsEns.hRVn

-- (FlashVerify/Lane/Enc/K2ChunkRoundsInst.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkRoundsInst.stepT_req

-- (FlashVerify/Lane/Enc/K2ChunkStep.lean)
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.cells_logIn
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.p8
#print axioms FlashVerify.Lane.Enc.K2ChunkStep.byteCells_digestOf

-- (FlashVerify/Lane/Enc/K2CloseSem.lean)
#print axioms FlashVerify.Lane.Enc.K2CloseSem.frontIs_of
#print axioms FlashVerify.Lane.Enc.K2CloseSem.firstFront_of
#print axioms FlashVerify.Lane.Enc.K2CloseSem.firstBehind_group
#print axioms FlashVerify.Lane.Enc.K2CloseSem.moved_of_pre
#print axioms FlashVerify.Lane.Enc.K2CloseSem.slotRep_keep
#print axioms FlashVerify.Lane.Enc.K2CloseSem.treeRep_keep
#print axioms FlashVerify.Lane.Enc.K2CloseSem.liveRep_transfer
#print axioms FlashVerify.Lane.Enc.K2CloseSem.keeps_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.live_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.old_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.codes_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.code_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.grp_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.groups_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.notices_size
#print axioms FlashVerify.Lane.Enc.K2CloseSem.id0_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.size_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.lt_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.group_link
#print axioms FlashVerify.Lane.Enc.K2CloseSem.flag_of_cell
#print axioms FlashVerify.Lane.Enc.K2CloseSem.S1_groups
#print axioms FlashVerify.Lane.Enc.K2CloseSem.S1_msg
#print axioms FlashVerify.Lane.Enc.K2CloseSem.tJg_link

-- (FlashVerify/Lane/Enc/K2Join.lean)
#print axioms FlashVerify.Lane.Enc.K2Join.notMem_of_prod
#print axioms FlashVerify.Lane.Enc.K2Join.prod_ne_zero
#print axioms FlashVerify.Lane.Enc.K2Join.getD_of_some
#print axioms FlashVerify.Lane.Enc.K2Join.bit_ne_zero_one
#print axioms FlashVerify.Lane.Enc.K2Join.zero_of_cast
#print axioms FlashVerify.Lane.Enc.K2Join.mem_insertIdxIfInBounds
#print axioms FlashVerify.Lane.Enc.K2Join.memOk_joinS
#print axioms FlashVerify.Lane.Enc.K2Join.memOk_fold
#print axioms FlashVerify.Lane.Enc.K2Join.allowed_pairs

-- (FlashVerify/Lane/Enc/K2LimbRange.lean)
#print axioms FlashVerify.Lane.Enc.K2LimbRange.slot_spec

-- (FlashVerify/Lane/Enc/K2Record.lean)
#print axioms FlashVerify.Lane.Enc.K2Record.Layout.canon_iff
#print axioms FlashVerify.Lane.Enc.K2Record.rv_spec
#print axioms FlashVerify.Lane.Enc.K2Record.rv_assume
#print axioms FlashVerify.Lane.Enc.K2Record.optEnc_optDec
#print axioms FlashVerify.Lane.Enc.K2Record.hRt
#print axioms FlashVerify.Lane.Enc.K2Record.hGt
#print axioms FlashVerify.Lane.Enc.K2Record.cell_dec

-- (FlashVerify/Lane/Enc/K2RecordCore.lean)
#print axioms FlashVerify.Lane.Enc.K2RecordCore.liveCells_length
#print axioms FlashVerify.Lane.Enc.K2RecordCore.gamCells_length
#print axioms FlashVerify.Lane.Enc.K2RecordCore.tvCells_length
#print axioms FlashVerify.Lane.Enc.K2RecordCore.size_scal
#print axioms FlashVerify.Lane.Enc.K2RecordCore.size_mem
#print axioms FlashVerify.Lane.Enc.K2RecordCore.size_slot
#print axioms FlashVerify.Lane.Enc.K2RecordCore.nLive_eq
#print axioms FlashVerify.Lane.Enc.K2RecordCore.size_tv
#print axioms FlashVerify.Lane.Enc.K2RecordCore.piK_length
#print axioms FlashVerify.Lane.Enc.K2RecordCore.getD_app_right
#print axioms FlashVerify.Lane.Enc.K2RecordCore.getD_app_left
#print axioms FlashVerify.Lane.Enc.K2RecordCore.pi_live
#print axioms FlashVerify.Lane.Enc.K2RecordCore.pi_gam
#print axioms FlashVerify.Lane.Enc.K2RecordCore.pi_flag
#print axioms FlashVerify.Lane.Enc.K2RecordCore.pi_num
#print axioms FlashVerify.Lane.Enc.K2RecordCore.pi_tv
#print axioms FlashVerify.Lane.Enc.K2RecordCore.flag_here
#print axioms FlashVerify.Lane.Enc.K2RecordCore.flag_due
#print axioms FlashVerify.Lane.Enc.K2RecordCore.flag_front
#print axioms FlashVerify.Lane.Enc.K2RecordCore.flag_plain
#print axioms FlashVerify.Lane.Enc.K2RecordCore.num_logN
#print axioms FlashVerify.Lane.Enc.K2RecordCore.num_oracles
#print axioms FlashVerify.Lane.Enc.K2RecordCore.num_kept
#print axioms FlashVerify.Lane.Enc.K2RecordCore.nG_pi
#print axioms FlashVerify.Lane.Enc.K2RecordCore.cells_lengthKP
#print axioms FlashVerify.Lane.Enc.K2RecordCore.offPi_eq
#print axioms FlashVerify.Lane.Enc.K2RecordCore.cells_dropP
#print axioms FlashVerify.Lane.Enc.K2RecordCore.cell_coreP
#print axioms FlashVerify.Lane.Enc.K2RecordCore.cell_piK
#print axioms FlashVerify.Lane.Enc.K2RecordCore.liveR_eq
#print axioms FlashVerify.Lane.Enc.K2RecordCore.tv_eq
#print axioms FlashVerify.Lane.Enc.K2RecordCore.rc_eq_of_handle
#print axioms FlashVerify.Lane.Enc.K2RecordCore.limbs_lt

-- (FlashVerify/Lane/Enc/K2RecordInst.lean)
#print axioms FlashVerify.Lane.Enc.K2RecordInst.rowA_name
#print axioms FlashVerify.Lane.Enc.K2RecordInst.grpA
#print axioms FlashVerify.Lane.Enc.K2RecordInst.plK2_sd
#print axioms FlashVerify.Lane.Enc.K2RecordInst.plK2_ans
#print axioms FlashVerify.Lane.Enc.K2RecordInst.plK2_answers
#print axioms FlashVerify.Lane.Enc.K2RecordInst.plK2_trees
#print axioms FlashVerify.Lane.Enc.K2RecordInst.nRA_msg

-- (FlashVerify/Lane/Enc/K2RecordSplit.lean)
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.coreK_length
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.nG_k2
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.offK_eq
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.digestOf_bytes
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.size_fieldsK
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.h21K
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.hL1K
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.h22K
#print axioms FlashVerify.Lane.Enc.K2RecordSplit.hL2K

-- (FlashVerify/Lane/Enc/K2RowLCtx.lean)
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.modify_out
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.map_modify_comm
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_joinS
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_foldl_stepS
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_S1
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.frame_S3
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.hctx_of_in
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.rows_grp_le
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.grp_lt_P
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.hgrp_of_plan
#print axioms FlashVerify.Lane.Enc.K2RowLCtx.rowLTie_of_ctx

-- (FlashVerify/Lane/Enc/K2RowLView.lean)
#print axioms FlashVerify.Lane.Enc.K2RowLView.mapM_some_of
#print axioms FlashVerify.Lane.Enc.K2RowLView.mapM_gen_some
#print axioms FlashVerify.Lane.Enc.K2RowLView.swRows_some
#print axioms FlashVerify.Lane.Enc.K2RowLView.yZero_size
#print axioms FlashVerify.Lane.Enc.K2RowLView.swRows_madeU
#print axioms FlashVerify.Lane.Enc.K2RowLView.map_modify_of
#print axioms FlashVerify.Lane.Enc.K2RowLView.frame_withRow
#print axioms FlashVerify.Lane.Enc.K2RowLView.frame_withRows
#print axioms FlashVerify.Lane.Enc.K2RowLView.frame_closeLedgers
#print axioms FlashVerify.Lane.Enc.K2RowLView.group_of_cell
#print axioms FlashVerify.Lane.Enc.K2RowLView.view_of_made
#print axioms FlashVerify.Lane.Enc.K2RowLView.rowLTie_of_made

-- (FlashVerify/Lane/Enc/Loc.lean)
#print axioms FlashVerify.Lane.Enc.Loc.staticOk_iff
#print axioms FlashVerify.Lane.Enc.Loc.poss_eq
#print axioms FlashVerify.Lane.Enc.Loc.logN_val
#print axioms FlashVerify.Lane.Enc.Loc.Rep.ofRound
#print axioms FlashVerify.Lane.Enc.Loc.code_of_plan

-- (FlashVerify/Lane/Enc/K2FinishPlace.lean)
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.behind_of_rows
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.close_finish_place
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.close_place
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.enterFin_of_rows
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.finishFront_proj
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.front_of_rows
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.link_of_due
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.openings_codeSwitchKind
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.openings_finishPlace
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.place_yes
#print axioms FlashVerify.Lane.Enc.K2FinishPlace.rounds_finishPlace

-- (FlashVerify/Lane/Enc/K2HeadPlace.lean)
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.close_head_place
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.close_head_two
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.covered_of_rows
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.headOpen_of_asks
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.head_place_yes
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.openHead_of_rows
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.openings_headPlace
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.rounds_headPlace
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.behind_of_asks
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.front_of_pred
#print axioms FlashVerify.Lane.Enc.K2HeadPlace.sized_of_sizes
-- Enc-SW (lane/enc-sw, merge of main e5bc0786): axiom lines from this lane's side of the
-- union resolve. Deliberately NOT restored: K2ChunkRounds.encS_inj, K2ChunkRounds.encO_inj and
-- K2ChunkRoundsInst.entryOK0 - Enc-K12 dropped those three theorems, so their lines would not
-- resolve.
#print axioms FlashVerify.Lane.Enc.SwitchState.K12RecomputeR.atR_example
#print axioms FlashVerify.Lane.Enc.TermsFree.formMade_termsFree
#print axioms FlashVerify.Lane.Enc.TermsFree.rowsFor_termsFree
#print axioms FlashVerify.Lane.Enc.TermsFree.switchCarried_termsFree
#print axioms FlashVerify.Lane.Enc.TermsFree.switchOldSamples_termsFree
#print axioms FlashVerify.Lane.Enc.TermsFree.switchGenerators_termsFree
#print axioms FlashVerify.Lane.Enc.TermsFree.switchRows_termsFree
#print axioms FlashVerify.Lane.Enc.Send.admitAll_pads
#print axioms FlashVerify.Lane.Enc.AddFitsOf.check_of_holds
#print axioms FlashVerify.Lane.Enc.AddFitsOf.stored_of_padsMade
#print axioms FlashVerify.Lane.Enc.AddFitsOf.seatNew_of_recv
#print axioms FlashVerify.Lane.Enc.AddFitsOf.seatNew_of_send
-- SeatNew's helpers (branch-check's unaudited list at f6d809be)
#print axioms FlashVerify.Lane.Enc.AddFitsOf.ShapesAs.refl
#print axioms FlashVerify.Lane.Enc.AddFitsOf.ShapesAs.trans
#print axioms FlashVerify.Lane.Enc.AddFitsOf.ids_get
#print axioms FlashVerify.Lane.Enc.AddFitsOf.keptIds_get
#print axioms FlashVerify.Lane.Enc.AddFitsOf.nodup_head_take
#print axioms FlashVerify.Lane.Enc.AddFitsOf.notices_kept
#print axioms FlashVerify.Lane.Enc.AddFitsOf.notices_zero
#print axioms FlashVerify.Lane.Enc.AddFitsOf.recv_of_send
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapesAs_foldl
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_S3
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_admitted
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_closeLedgers
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_joinS
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_modify
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_sampleLoop
#print axioms FlashVerify.Lane.Enc.AddFitsOf.shapes_stSent
#print axioms FlashVerify.Lane.Enc.AddFitsOf.size_notices
-- stored producer and its helpers (SW-ADDFITS, 14 Nov)
#print axioms FlashVerify.Lane.Enc.AddFitsOf.stored_of_send
#print axioms FlashVerify.Lane.Enc.AddFitsOf.stored_of_seatNew
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_of_send
#print axioms FlashVerify.Lane.Enc.AddFitsOf.padPlaces_zero
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_sampleLoop
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_admit
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_S3
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_joinS
#print axioms FlashVerify.Lane.Enc.AddFitsOf.pads_closeLedgers
#print axioms FlashVerify.Lane.Enc.AddFitsOf.padsKept_foldl
#print axioms FlashVerify.Lane.Enc.AddFitsOf.padsKept_modify
#print axioms FlashVerify.Lane.Enc.AddFitsOf.PadsKept.refl
#print axioms FlashVerify.Lane.Enc.AddFitsOf.PadsKept.trans
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.allOpen_facts
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.bump_ne
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.colFitsB_of
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.depth_carried
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.depth_fin
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.depth_ge
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.depth_link
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.depth_of_allFive
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.fin_depth_reached
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.g16Ok_core
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.g9_eq
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.head_depth_reached
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.keptCount_congr
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan.link_depth_reached
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.list_mapM_getD
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.mapM_isSome
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.openS_of_facts
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.openS_of_fold
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.oracle_of_symbolsAt
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.placesOf_of_placed
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.placesOf_some
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.shapeFits_of
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.src_at
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.staticOk_of_readFits
#print axioms FlashVerify.Lane.Enc.ReadOld.BookTie.treesOf_of_places
#print axioms FlashVerify.Lane.Enc.SwPsi.addEntryTo_main
#print axioms FlashVerify.Lane.Enc.SwPsi.onKept_only
#print axioms FlashVerify.Lane.Enc.SwPsi.ready_kept
#print axioms FlashVerify.Lane.Enc.SwPsi.addTermTo_keptMain
#print axioms FlashVerify.Lane.Enc.SwPsi.addTermTo_mask_kept
#print axioms FlashVerify.Lane.Enc.SwPsi.addEntryTo_keptMain
#print axioms FlashVerify.Lane.Enc.SwPsi.addEntryTo_mask_kept
#print axioms FlashVerify.Lane.Enc.SwPsi.foldlM_kept
#print axioms FlashVerify.Lane.Enc.SwPsi.units_kept
#print axioms FlashVerify.Lane.Enc.SwPsi.addToGroupRow_keptSample
#print axioms FlashVerify.Lane.Enc.SwPsi.read_foldKept
#print axioms FlashVerify.Lane.Enc.SwPsi.keptFactor_read
#print axioms FlashVerify.Lane.Enc.SwPsi.keptClosePsiSpec
-- bare-name collision with FlashVerify.Lane.Prox.K12ReplayFull.formMade_eq: ours was never audited
#print axioms FlashVerify.Lane.Enc.SwPsi.formMade_eq
#print axioms FlashVerify.Lane.Enc.SwPsi.addTermTo_main
#print axioms FlashVerify.Lane.Enc.SwPsi.addToGroupRow_sample
#print axioms FlashVerify.Lane.Enc.SwPsi.br_carry
#print axioms FlashVerify.Lane.Enc.SwPsi.br_fixLow
#print axioms FlashVerify.Lane.Enc.SwPsi.br_insertChoice
#print axioms FlashVerify.Lane.Enc.SwPsi.br_scale
#print axioms FlashVerify.Lane.Enc.SwPsi.br_step
#print axioms FlashVerify.Lane.Enc.SwPsi.carry_piece
#print axioms FlashVerify.Lane.Enc.SwPsi.choiceK_append
#print axioms FlashVerify.Lane.Enc.SwPsi.choiceK_zero
#print axioms FlashVerify.Lane.Enc.SwPsi.denseF_insertChoice
#print axioms FlashVerify.Lane.Enc.SwPsi.denseF_scale
#print axioms FlashVerify.Lane.Enc.SwPsi.denseVars_insertChoice
#print axioms FlashVerify.Lane.Enc.SwPsi.entries_carry
#print axioms FlashVerify.Lane.Enc.SwPsi.entry_split
#print axioms FlashVerify.Lane.Enc.SwPsi.fixK_choiceK
#print axioms FlashVerify.Lane.Enc.SwPsi.foldl_addUnit
#print axioms FlashVerify.Lane.Enc.SwPsi.mainPsiSpec
#print axioms FlashVerify.Lane.Enc.SwPsi.padSteps_flat
#print axioms FlashVerify.Lane.Enc.SwPsi.padZ_flat
#print axioms FlashVerify.Lane.Enc.SwPsi.padZ_length
#print axioms FlashVerify.Lane.Enc.SwPsi.part_main_of_beq
#print axioms FlashVerify.Lane.Enc.SwPsi.psiS_eq
#print axioms FlashVerify.Lane.Enc.SwPsi.readT_fixLow
#print axioms FlashVerify.Lane.Enc.SwPsi.readT_insertChoice
#print axioms FlashVerify.Lane.Enc.SwPsi.readT_scale
#print axioms FlashVerify.Lane.Enc.SwPsi.readT_tStep
#print axioms FlashVerify.Lane.Enc.SwPsi.read_choicePairs
#print axioms FlashVerify.Lane.Enc.SwPsi.read_fixPairs
#print axioms FlashVerify.Lane.Enc.SwPsi.read_wPow
#print axioms FlashVerify.Lane.Enc.SwPsi.reads_psiMain
#print axioms FlashVerify.Lane.Enc.SwPsi.reads_psiMain_flat
#print axioms FlashVerify.Lane.Enc.SwPsi.rowOf_facts
#print axioms FlashVerify.Lane.Enc.SwPsi.rtCarry_eq
#print axioms FlashVerify.Lane.Enc.SwPsi.rt_link
#print axioms FlashVerify.Lane.Enc.SwPsi.samplePsiSpec
#print axioms FlashVerify.Lane.Enc.SwPsi.samplePsi_core
#print axioms FlashVerify.Lane.Enc.SwPsi.tStep_dense
#print axioms FlashVerify.Lane.Enc.SwPsi.tensors_carry
#print axioms FlashVerify.Lane.Enc.SwPsi.tensors_step
#print axioms FlashVerify.Lane.Enc.SwPsi.tie_later
#print axioms FlashVerify.Lane.Enc.SwPsi.tie_link
#print axioms FlashVerify.Lane.Enc.SwPsi.units_c
#print axioms FlashVerify.Lane.Enc.SwPsi.unshift_lt
#print axioms FlashVerify.Lane.Enc.SwPsi.zFrom_succ
#print axioms FlashVerify.Lane.Enc.SwitchState.HistB.cells_length
#print axioms FlashVerify.Lane.Enc.SwitchState.carried_fits
#print axioms FlashVerify.Lane.Enc.SwitchState.closingW_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_E_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_array_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_coeffs_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_form_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_list_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_nat_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_optRow_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_part_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_some_positions
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_tenant_length
#print axioms FlashVerify.Lane.Enc.SwitchState.enc_tensor_length
#print axioms FlashVerify.Lane.Enc.SwitchState.flatCells_length_le
#print axioms FlashVerify.Lane.Enc.SwitchState.flatCells_length_le3
#print axioms FlashVerify.Lane.Enc.SwitchState.flatMap_natCells_zeros
#print axioms FlashVerify.Lane.Enc.SwitchState.flatMap_vec_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.flatMap_vec_length
#print axioms FlashVerify.Lane.Enc.SwitchState.histW_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.limbs_length_le2
#print axioms FlashVerify.Lane.Enc.SwitchState.nPosRows_split
#print axioms FlashVerify.Lane.Enc.SwitchState.natCells_length_le
#print axioms FlashVerify.Lane.Enc.SwitchState.natCells_length_le3
#print axioms FlashVerify.Lane.Enc.SwitchState.natCells_zero
#print axioms FlashVerify.Lane.Enc.SwitchState.pad_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.posCells_eq
#print axioms FlashVerify.Lane.Enc.SwitchState.posFits
#print axioms FlashVerify.Lane.Enc.SwitchState.runSetTail_twice
#print axioms FlashVerify.Lane.Enc.SwitchState.setTail_of_runs
#print axioms FlashVerify.Lane.Enc.SwitchState.setTail_twice
#print axioms FlashVerify.Lane.Enc.SwitchState.slotList_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.slotList_length
#print axioms FlashVerify.Lane.Enc.SwitchState.slotNat_le
#print axioms FlashVerify.Lane.Enc.SwitchState.slots_inj
#print axioms FlashVerify.Lane.Enc.SwitchState.slots_length
#print axioms FlashVerify.Lane.Enc.SwitchState.sum_const_mul
#print axioms FlashVerify.Lane.Enc.SwitchState.toCells_inj
#print axioms FlashVerify.Lane.Enc.SwitchWidths.FrameAt.gShape'
#print axioms FlashVerify.Lane.Enc.SwitchWidths.FrameAt.main'
#print axioms FlashVerify.Lane.Enc.SwitchWidths.FrameAt.rest'
#print axioms FlashVerify.Lane.Enc.SwitchWidths.FrameAt.shape'
#print axioms FlashVerify.Lane.Enc.SwitchWidths.L64.append
#print axioms FlashVerify.Lane.Enc.SwitchWidths.L64.cons
#print axioms FlashVerify.Lane.Enc.SwitchWidths.L64.flatMap
#print axioms FlashVerify.Lane.Enc.SwitchWidths.L64.nil
#print axioms FlashVerify.Lane.Enc.SwitchWidths.TW_at
#print axioms FlashVerify.Lane.Enc.SwitchWidths.TW_main
#print axioms FlashVerify.Lane.Enc.SwitchWidths.TW_rest
#print axioms FlashVerify.Lane.Enc.SwitchWidths.TW_shape
#print axioms FlashVerify.Lane.Enc.SwitchWidths.addRestE_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.addRestF_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.box_small
#print axioms FlashVerify.Lane.Enc.SwitchWidths.box_some
#print axioms FlashVerify.Lane.Enc.SwitchWidths.carriedLen_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.carried_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.cdB_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.choicePairs_length
#print axioms FlashVerify.Lane.Enc.SwitchWidths.codeW_some
#print axioms FlashVerify.Lane.Enc.SwitchWidths.consts_small
#print axioms FlashVerify.Lane.Enc.SwitchWidths.cube_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.flatten_getElem?_three
#print axioms FlashVerify.Lane.Enc.SwitchWidths.foldl_addUnit
#print axioms FlashVerify.Lane.Enc.SwitchWidths.formLen_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.formLen_insertChoice
#print axioms FlashVerify.Lane.Enc.SwitchWidths.formLen_lift
#print axioms FlashVerify.Lane.Enc.SwitchWidths.formLen_ofTensor
#print axioms FlashVerify.Lane.Enc.SwitchWidths.fragW_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.gens_length
#print axioms FlashVerify.Lane.Enc.SwitchWidths.insertChoice_pairs
#print axioms FlashVerify.Lane.Enc.SwitchWidths.insertChoice_tensors_len
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_add
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_addForm
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_addUnit
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_empty
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_finish
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_gen
#print axioms FlashVerify.Lane.Enc.SwitchWidths.items_runs
#print axioms FlashVerify.Lane.Enc.SwitchWidths.length_le_sum
#print axioms FlashVerify.Lane.Enc.SwitchWidths.links_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.mainTail_small
#print axioms FlashVerify.Lane.Enc.SwitchWidths.maskTail_small
#print axioms FlashVerify.Lane.Enc.SwitchWidths.mem_of_mapM
#print axioms FlashVerify.Lane.Enc.SwitchWidths.mem_push_toList
#print axioms FlashVerify.Lane.Enc.SwitchWidths.newCodeW_some
#print axioms FlashVerify.Lane.Enc.SwitchWidths.pad_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.parts_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.places_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.reqGroupsFrom_get
#print axioms FlashVerify.Lane.Enc.SwitchWidths.restBits_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.restRunsF_len
#print axioms FlashVerify.Lane.Enc.SwitchWidths.restRunsF_small
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowBits_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_add
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_addForm
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_addRun
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_addUnit
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_empty
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_finish
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_gen
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_runs_append
#print axioms FlashVerify.Lane.Enc.SwitchWidths.rowLen_target
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sample_ok
#print axioms FlashVerify.Lane.Enc.SwitchWidths.setTail_gen
#print axioms FlashVerify.Lane.Enc.SwitchWidths.setTarget_self
#print axioms FlashVerify.Lane.Enc.SwitchWidths.setTarget_setTarget
#print axioms FlashVerify.Lane.Enc.SwitchWidths.size_extract_le
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_E
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_array
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_bool
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_coeffs_own
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_coeffs_stretch
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_form
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_kind
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_list
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_mainForm
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_nat
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_none
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_of_items
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_pair
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_part
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_row
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_run
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_single
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_some
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_tensor
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_term
#print axioms FlashVerify.Lane.Enc.SwitchWidths.small_u64
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sum_le_mul
#print axioms FlashVerify.Lane.Enc.SwitchWidths.sum_push
#print axioms FlashVerify.Lane.Enc.SwitchWidths.swRows_gens
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tailAt_main
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tailAt_mask
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tensorLen_eq
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tensorLen_insertChoice
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tensorLen_product
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tensorOk_insertChoice
#print axioms FlashVerify.Lane.Enc.SwitchWidths.tensorOk_product
#print axioms FlashVerify.Lane.Enc.SwitchWidths.zkW_some
#print axioms FlashVerify.Lane.Enc.TermsFree.eq_denseVars
#print axioms FlashVerify.Lane.Enc.TermsFree.foldlM_inv
#print axioms FlashVerify.Lane.Enc.TermsFree.foldl_inv
#print axioms FlashVerify.Lane.Enc.TermsFree.free_add
#print axioms FlashVerify.Lane.Enc.TermsFree.free_addForm
#print axioms FlashVerify.Lane.Enc.TermsFree.free_addKept
#print axioms FlashVerify.Lane.Enc.TermsFree.free_addRun
#print axioms FlashVerify.Lane.Enc.TermsFree.free_addUnit
#print axioms FlashVerify.Lane.Enc.TermsFree.free_empty
#print axioms FlashVerify.Lane.Enc.TermsFree.free_of_nil
#print axioms FlashVerify.Lane.Enc.TermsFree.free_of_terms
#print axioms FlashVerify.Lane.Enc.TermsFree.free_switchAddKept
#print axioms FlashVerify.Lane.Enc.TermsFree.free_switchAddRestE
#print axioms FlashVerify.Lane.Enc.TermsFree.free_switchAddRestF
#print axioms FlashVerify.Lane.Enc.TermsFree.mapM_inv
#print axioms FlashVerify.Lane.Enc.TermsFree.switchOnBox_product_denseVars
#print axioms FlashVerify.Lane.Enc.ValueSwitch.addKept_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitch.carriedOf_eq_R
#print axioms FlashVerify.Lane.Enc.ValueSwitch.foldlM_kept_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitch.foldl_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitch.formTie_switch
#print axioms FlashVerify.Lane.Enc.ValueSwitch.getElem?_flatten_uniform
#print axioms FlashVerify.Lane.Enc.ValueSwitch.openRowV_carried_succ
#print axioms FlashVerify.Lane.Enc.ValueSwitch.openRowV_carried_zero
#print axioms FlashVerify.Lane.Enc.ValueSwitch.openRowV_gen
#print axioms FlashVerify.Lane.Enc.ValueSwitch.openRowV_old
#print axioms FlashVerify.Lane.Enc.ValueSwitch.rowSrc_gen
#print axioms FlashVerify.Lane.Enc.ValueSwitch.rowSrc_old
#print axioms FlashVerify.Lane.Enc.ValueSwitch.rowSrc_zero
#print axioms FlashVerify.Lane.Enc.ValueSwitch.slotOf_eq_openRow
#print axioms FlashVerify.Lane.Enc.ValueSwitch.valueOf_setCur_of
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.PW.append
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.PW.exists
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.PW.nil
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.formAt_open_congr
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.forms_addKept_empty
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.hOpenKeep_of_openNone
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.hsamV_of
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.hsamV_of_sampleTie
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.kept_rows
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.member_rows
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openNone_of_clear
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openNone_of_groups_empty
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openNone_of_noGroups
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openOnlyCur_keep
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openOnlyCur_of_openNone
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.openOnlyCur_switch
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.sampleTie_admitted
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.sampleTie_of_rows
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.swFormOn_target
#print axioms FlashVerify.Lane.Enc.ValueSwitchInv.swOldSamples_src
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.SwitchEffect.hrows
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.SwitchEffect.hrows_walk
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.addRowsFrom_appended
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.addRowsG_appended
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.admitP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.appended_withRow
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.closeLedgerG_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.closeLedgerP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.core_left
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.core_right
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.decide_arm
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.decide_fin
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.decide_head
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.decide_link
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.firstBehind_facts
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.firstFront_facts
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.foldlM_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.foldl_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_finRowC
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_finRowKept
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_open
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_rowsC
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_rowsKept
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formAt_sample
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.formMade_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.gkeep_getD
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.gkeep_refl
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.gkeep_trans
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.hother_of
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.inner_len
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.joinG_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.joinP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.link_core
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.locPositions_eq
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.map_modify
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.newGroupG_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.newGroupP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.outer_len
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_admitted
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_closeLedgers
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_of_eq
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_refl
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_stSent
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_trans
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_withGroup
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.plain_withMessageInGroup
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.recvP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.rowsFor_forms
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.sampleLoop_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.sendByL8_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.sendP_plain
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.skeep_of_eq
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.skeep_refl
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.skeep_trans
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.slotOf_rowsC
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.slotOf_rowsKept
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.swRows_parts
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.switchAlone_core
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.switchBehind_core
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.switchE_core
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.switchEffect_of_decide
#print axioms FlashVerify.Lane.Enc.ValueSwitchStep.switchGenerators_length
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.getElem?_flatMap_unif
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.length_flatMap_unif
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.length_grid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.getElem?_grid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.ext_grid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.forall₂_of_getElem?
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.forall₂_grid
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.opensOK_of_forall₂
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.posOK_spec
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.cell_at
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.cols_eq
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.opensOK_of_positions
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.cells_succ
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.runFrom_one
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.len_seqC
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step_zeroC
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step0_inv
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step0_of
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step_midC
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step_midC_opened
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step_midC_inv
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.step_closeC
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.run_midC_inv
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.blockC_of_run
#print axioms FlashVerify.Lane.Enc.K2ChunkSeqC.blockC_of_runs

-- Full-name audit lines (Lead 4 ruling 114): theorems the gate credited only by another declaration's
-- line, or not at all, and not in Axioms/Sweep/FullNameBacklog.lean @7a1ee2ac.
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.flatten_ofFn_nil
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.joinF_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swG16_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swJg_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swJk_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swLive_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swLoc_req
#print axioms FlashVerify.Lane.Enc.K2ChunkCloseCirc.swRows_req
#print axioms FlashVerify.Lane.Enc.Send.cast_prod
#print axioms FlashVerify.Lane.Enc.Send.counts_complete
#print axioms FlashVerify.Lane.Enc.Send.counts_sound
#print axioms FlashVerify.Lane.Enc.Send.prod_lt
#print axioms FlashVerify.Lane.Enc.Send.toU_eq_zero
#print axioms FlashVerify.Lane.Enc.Send.betaAt_lt
#print axioms FlashVerify.Lane.Enc.Send.cntR_req
#print axioms FlashVerify.Lane.Enc.Send.cnt_complete
#print axioms FlashVerify.Lane.Enc.Send.cnt_sound
#print axioms FlashVerify.Lane.Enc.Send.drawnR_req
#print axioms FlashVerify.Lane.Enc.Send.eq_ofFn_of_getElem?
#print axioms FlashVerify.Lane.Enc.Send.eval_cntIn
#print axioms FlashVerify.Lane.Enc.Send.forall₂_mem
#print axioms FlashVerify.Lane.Enc.Send.headD_drop
#print axioms FlashVerify.Lane.Enc.Send.nonZero_req
#print axioms FlashVerify.Lane.Enc.Send.ownC_mul_val
#print axioms FlashVerify.Lane.Enc.Send.p31
#print axioms FlashVerify.Lane.Enc.Send.rangeCheck_req
#print axioms FlashVerify.Lane.Enc.Send.rootsR_req
#print axioms FlashVerify.Lane.Enc.Send.roots_bound
#print axioms FlashVerify.Lane.Enc.Send.shapesOf_zip
#print axioms FlashVerify.Lane.Enc.Send.take_eq_ofFn
#print axioms FlashVerify.Lane.Enc.Send.vecOk_req
#print axioms FlashVerify.Lane.Enc.Send.wordOk_req
