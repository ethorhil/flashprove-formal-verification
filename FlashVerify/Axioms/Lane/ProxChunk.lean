import FlashVerify.Lane.Prox.K12FrontPadShape
import FlashVerify.Lane.Prox.K12ChunkEnds
import FlashVerify.Lane.Prox.K12ChunkAssembly
import FlashVerify.Lane.Prox.K12ChunkCuts
import FlashVerify.Lane.Prox.K12ChunkDuties
import FlashVerify.Lane.Prox.K12ChunkForward
import FlashVerify.Lane.Prox.K12ChunkPlan
import FlashVerify.Lane.Prox.K12ChunkRefine
import FlashVerify.Lane.Prox.K12ChunkSchedule
import FlashVerify.Lane.Prox.K12ChunkSeq
import FlashVerify.Lane.Prox.K12ChunkValueLaw
import FlashVerify.Lane.Prox.K12ChunkViewParts
import FlashVerify.Lane.Prox.K12ChunkViewRel
import FlashVerify.Lane.Prox.K12ChunkViewSeq
import FlashVerify.Lane.Prox.K12ChunkViewSound
import FlashVerify.Lane.Prox.K12Shapes

/-! Axiom audit: K12's chunk assembly and ends, and the front pad shape (`prox/k12c-land`, landed as one
additive set under main's names; Lead 5 ruling 174). Full names, so the gate's tail match cannot credit
them from another namespace. 145 public theorems of the 16 modules. Not printable here:
`K12ChunkSeq.steps_cons_inv` (K12ChunkRefine, `private`).
Deliberately NOT here: `K12ProofPlanHeadStored` (KNOWN BREAK, ruling 171), and `K12Duty`, `K12ChunkSeqG`,
`K12ArmLift`, `K12DutyGen` (re-typed in composite 3, ruling 134). -/

#print axioms FlashVerify.Lane.Prox.K12FrontPadShape.swRows_spares
#print axioms FlashVerify.Lane.Prox.K12FrontPadShape.padClause_of_spares
#print axioms FlashVerify.Lane.Prox.K12FrontPadShape.rest_padClause
#print axioms FlashVerify.Lane.Prox.K12FrontPadShape.openPads_shape
#print axioms FlashVerify.Lane.Prox.K12FrontPadShape.front_pads_shape
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.entryS
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.exitS
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.entryN
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.exitN
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.ends_eq_progStd
#print axioms FlashVerify.Lane.Prox.K12ChunkEnds.mono12
#print axioms FlashVerify.Lane.Prox.K12ChunkAssembly.check_fresh
#print axioms FlashVerify.Lane.Prox.K12ChunkAssembly.ensemble_tables
#print axioms FlashVerify.Lane.Prox.K12ChunkAssembly.chunkSoundR
#print axioms FlashVerify.Lane.Prox.K12ChunkAssembly.forward_soundness
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.rowOff_succ
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.prog_zero
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.prog_end
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.pos_le_succ
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.rowOff_len_le
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.progMono
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.h0
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.hn
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.last_proof_1_2
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.rows_proof_1_2
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.len_add_two_lt
#print axioms FlashVerify.Lane.Prox.K12ChunkCuts.off_add_len_lt
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.stages_legal
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.progress_zero
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.progress_succ
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.progress_mono
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.slice_length
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.authenticated
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.next_shape
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.counters
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.settle_items
#print axioms FlashVerify.Lane.Prox.K12ChunkDuties.settle_items_nodup
#print axioms FlashVerify.Lane.Prox.K12ChunkForward.of_chunkSpec
#print axioms FlashVerify.Lane.Prox.K12ChunkForward.chunkSpec_iff
#print axioms FlashVerify.Lane.Prox.K12ChunkForward.entryOK
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.shapeId_injective
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.slice_length
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.slice_bound
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.counter_bound
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.fullPlan_length
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.fullPlan_get
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.progress_zero
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.progress_succ
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.progress_mono
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.progress_total
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.cut_positions
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.chunk_count
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.slices_flatten
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.constants_bound
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.slice_get
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.authenticated
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.partProgress_zero
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.partProgress_succ
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.partProgress_mono
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.partProgress_total
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.chunkProgress_zero
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.chunkProgress_end
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.chunkProgress_mono
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.part_cut_positions
#print axioms FlashVerify.Lane.Prox.K12ChunkPlan.fold_read_layout
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.steps_of_runFrom
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.steps_of_segment
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.stageSteps_of_steps
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.partSteps_of_steps
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.partSteps_of_segment
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.whole_kind_of_segment
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.stage_no_claim
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.stage_geometry
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.stage_rounds
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.stage_last
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.settle_rounds
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.rounds_total
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.chunk_count
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.base_last
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.stage_no_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.settle_only
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.before_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.shapeId_injective
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.fullPlan_length
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.progress_total
#print axioms FlashVerify.Lane.Prox.K12ChunkSchedule.authenticated
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.readPart_step
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.readPart_of_chain
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.segment_one
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.runParts_steps
#print axioms FlashVerify.Lane.Prox.K12ChunkSeq.whole_kind
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.passForm12_erase
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.formAt12_erase
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.SlotView.formTie_determines
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.SlotView.formTie_moves
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.erasedEq12_equivalence
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.ev12_equivalence
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.stSlot_eq_slotOf
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.carry_unique
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.relE_rel_iff
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.rel_unique
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.relV_order
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.relV_closed
#print axioms FlashVerify.Lane.Prox.K12ChunkValueLaw.ctxLaw_inj
#print axioms FlashVerify.Lane.Prox.K12Chunk.chunkSoundR
#print axioms FlashVerify.Lane.Prox.K12ChunkViewParts.state_equivalence
#print axioms FlashVerify.Lane.Prox.K12ChunkViewParts.readView
#print axioms FlashVerify.Lane.Prox.K12ChunkViewParts.partsFrom_view
#print axioms FlashVerify.Lane.Prox.K12ChunkViewParts.part_view
#print axioms FlashVerify.Lane.Prox.K12ChunkViewParts.stepView
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.storeOrder
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.transport
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.of_view
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.parts_unique
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.read
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.frame
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.quotient_intro
#print axioms FlashVerify.Lane.Prox.K12ChunkViewRel.quotient_elim
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.ordered_step
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.mapped_step_eq
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.step_class
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.lift_step
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.lift_runFrom
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSeq.lift_segment
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSound.forward_of_chunkSpecR
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSound.chunkSpecR_of_forward
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSound.forward_of_quotient
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSound.chunkSoundR
#print axioms FlashVerify.Lane.Prox.K12ChunkViewSound.partSteps_of_segment
#print axioms FlashVerify.Lane.Prox.K12Shapes.body_lengths
#print axioms FlashVerify.Lane.Prox.K12Shapes.chunk_lengths
#print axioms FlashVerify.Lane.Prox.K12Shapes.plan_lengths
#print axioms FlashVerify.Lane.Prox.K12Shapes.round_counts
#print axioms FlashVerify.Lane.Prox.K12Shapes.segments_flatten
#print axioms FlashVerify.Lane.Prox.K12Shapes.cap_rows
#print axioms FlashVerify.Lane.Prox.K12Shapes.field_counter_cap
#print axioms FlashVerify.Lane.Prox.K12Shapes.cuts_at_fold_ends
#print axioms FlashVerify.Lane.Prox.K12Shapes.batch_input_cells
#print axioms FlashVerify.Lane.Prox.K12Shapes.batch_local_cells
#print axioms FlashVerify.Lane.Prox.K12Shapes.fold_input_cells
#print axioms FlashVerify.Lane.Prox.K12Shapes.base_input_cells
#print axioms FlashVerify.Lane.Prox.K12Shapes.base_local_cells
#print axioms FlashVerify.Lane.Prox.K12Shapes.bat_row_counts
#print axioms FlashVerify.Lane.Prox.K12Shapes.arithmetic_totals
#print axioms FlashVerify.Lane.Prox.K12Shapes.arithmetic_maxima
#print axioms FlashVerify.Lane.Prox.K12Shapes.arithmetic_union_totals
