import FlashVerify.Pilot.K7
import FlashVerify.Pilot.K3Rounds
import FlashVerify.Pilot.Ser
import FlashVerify.Pilot.RoundFact
import FlashVerify.Pilot.CutHash
import FlashVerify.Pilot.K7Chunk
import FlashVerify.Pilot.K7Ensemble
import FlashVerify.Pilot.K3Tie
import FlashVerify.Pilot.K3Log
import FlashVerify.Pilot.ExportK7
import FlashVerify.Pilot.K3S
import FlashVerify.Pilot.K3Cells
import FlashVerify.Pilot.LogAppend
import FlashVerify.Pilot.LogTable
import FlashVerify.Transcript.CallC
import FlashVerify.Transcript.QueryC
import FlashVerify.Pilot.RoundFactD
import FlashVerify.Pilot.K3Chunk
import FlashVerify.Pilot.K3Chunk0
import FlashVerify.Pilot.K3Ensemble
import FlashVerify.Pilot.ExportK3
import FlashVerify.Pilot.K3Family
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.ChunkVmPub
import FlashVerify.Pilot.ChipBase
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ExportChunkVmEx
import FlashVerify.Pilot.ChunkVmFrame
import FlashVerify.Pilot.ChunkVmFrameEnds
import FlashVerify.Pilot.ChunkVmFrameKind
import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.ChunkVmMPubEx

/-! Axiom audit, step 4.5 pilot (`Pilot.*`, `Transcript.CallC`, `Transcript.QueryC`). -/

/-! Step 4.5 pilot, K7 (`FlashVerify.Pilot.K7`; payload from Codex's prep, reviewed). -/
#print axioms FlashVerify.Pilot.K7.payload_soundness
#print axioms FlashVerify.Pilot.K7.payload_completeness
#print axioms FlashVerify.Pilot.K7.isToken_of_payload
#print axioms FlashVerify.Pilot.K7.k7_step
#print axioms FlashVerify.Pilot.K7.Row.soundness
#print axioms FlashVerify.Pilot.K7.Row.completeness
#print axioms FlashVerify.Pilot.K7.row_step
#print axioms FlashVerify.Pilot.K7.row_localLength

/-! Step 4.5 pilot, K3 rounds (`FlashVerify.Pilot.K3Rounds`). -/
#print axioms FlashVerify.Pilot.K3.masked_round
#print axioms FlashVerify.Pilot.K3.maskedSeq_runs
#print axioms FlashVerify.Pilot.K3.masked_step_of_spec

/-! Step 4.5 pilot, generic state serializer (`FlashVerify.Pilot.Ser`, for 4.7). -/
#print axioms FlashVerify.Pilot.Ser.enc_inj
#print axioms FlashVerify.Pilot.Ser.decN_enc

/-! Step 4.5 pilot, round-fact row (`FlashVerify.Pilot.RoundFact`, pushes `roundChannel`). -/
#print axioms FlashVerify.Pilot.RoundFact.eval_nextOf
#print axioms FlashVerify.Pilot.RoundFact.half_nextOf
#print axioms FlashVerify.Pilot.RoundFact.drawn_empty
#print axioms FlashVerify.Pilot.RoundFact.soundness
#print axioms FlashVerify.Pilot.RoundFact.completeness

/-! Step 4.5 pilot, cut digest (`FlashVerify.Pilot.CutHash`). -/
#print axioms FlashVerify.Pilot.CutHash.cchain
#print axioms FlashVerify.Pilot.CutHash.soundness
#print axioms FlashVerify.Pilot.CutHash.completeness

/-! Step 4.5 pilot, K7 chunk at the part level (`FlashVerify.Pilot.K7Chunk`). -/
#print axioms FlashVerify.Pilot.K7Chunk.chunk_of_facts
#print axioms FlashVerify.Pilot.K7Chunk.chunk_of_row
#print axioms FlashVerify.Pilot.K7Chunk.soundness
#print axioms FlashVerify.Pilot.K7Chunk.completeness

/-! Step 4.5 pilot, K7 chunk ensemble (`FlashVerify.Pilot.K7Ensemble`). -/
#print axioms FlashVerify.Pilot.K7Ensemble.ensemble_soundness
#print axioms FlashVerify.Pilot.K7Ensemble.chunkSoundR

/-! Step 4.5 pilot, the K3 tie's ledger bookkeeping (`FlashVerify.Pilot.K3Tie`). -/
#print axioms FlashVerify.Pilot.K3Tie.hideRun_eq
#print axioms FlashVerify.Pilot.K3Tie.runW_frame
#print axioms FlashVerify.Pilot.K3Tie.whole_eq
#print axioms FlashVerify.Pilot.K3Tie.tieW_eq
#print axioms FlashVerify.Pilot.K3Tie.tie_eq
#print axioms FlashVerify.Pilot.K3Tie.tie_row
#print axioms FlashVerify.Pilot.K3Tie.tieClaim_round

/-! Step 4.5 pilot, the key-K3 in-link part state (`FlashVerify.Pilot.K3Log`). -/
#print axioms FlashVerify.Pilot.K3Log.flat_inj
#print axioms FlashVerify.Pilot.K3Log.kCompact_inj
#print axioms FlashVerify.Pilot.K3Log.kStream_append
#print axioms FlashVerify.Pilot.K3Log.kLogState
#print axioms FlashVerify.Pilot.K3Log.kCut_size
#print axioms FlashVerify.Pilot.K3Log.kRound_rep
#print axioms FlashVerify.Pilot.K3Log.tie_step

/-! Step 4.5 pilot, the exported K7 ensemble (`FlashVerify.Pilot.ExportK7`). -/
#print axioms exported_soundness

/-! Step 4.5 pilot, counter as a cell (`Transcript.CallC`, `Transcript.QueryC`) and the round-fact
row with drawn elements (`FlashVerify.Pilot.RoundFactD`). -/
#print axioms FlashVerify.Transcript.CallC.soundness
#print axioms FlashVerify.Transcript.CallC.completeness
#print axioms FlashVerify.Transcript.QueryC.soundness
#print axioms FlashVerify.Transcript.QueryC.completeness
#print axioms FlashVerify.Pilot.RoundFactD.idx_toNat
#print axioms FlashVerify.Pilot.RoundFactD.drawn_eq
#print axioms FlashVerify.Pilot.RoundFactD.roundOK_of
#print axioms FlashVerify.Pilot.RoundFactD.words_of_firstTry
#print axioms FlashVerify.Pilot.RoundFactD.soundness
#print axioms FlashVerify.Pilot.RoundFactD.completeness
#print axioms FlashVerify.Pilot.RoundFactD.localLength_eq
#print axioms FlashVerify.Pilot.RoundFactD.K3.rowPSC_localLength

/-! Step 4.5 pilot, the K3 part state with its chain and the log update (`Pilot.K3S`, `Pilot.LogAppend`). -/
#print axioms FlashVerify.Pilot.K3S.k3Compact_inj
#print axioms FlashVerify.Pilot.K3S.k3LogState
#print axioms FlashVerify.Pilot.K3S.tieWs_eq
#print axioms FlashVerify.Pilot.LogAppend.chunks10_append
#print axioms FlashVerify.Pilot.LogAppend.chunks10_slices
#print axioms FlashVerify.Pilot.LogAppend.soundness
#print axioms FlashVerify.Pilot.LogAppend.completeness
#print axioms FlashVerify.Pilot.LogAppend.split_append

/-! Step 4.5 pilot, the K3 tie step's log codes as cells (`Pilot.K3Cells`). -/
#print axioms FlashVerify.Pilot.K3Cells.eq_eOfExt
#print axioms FlashVerify.Pilot.K3Cells.canonE_mulE
#print axioms FlashVerify.Pilot.K3Cells.enc_chal_cells
#print axioms FlashVerify.Pilot.K3Cells.enc_write_cells
#print axioms FlashVerify.Pilot.K3Cells.tieRow_cells
#print axioms FlashVerify.Pilot.K3Cells.tieWs_cells
#print axioms FlashVerify.Pilot.K3Cells.tieEvs_cells
#print axioms FlashVerify.Pilot.K3Cells.k3Stream_tie
#print axioms FlashVerify.Pilot.K3Cells.tieEvs_lt

/-! Step 4.5 pilot, the K3 chunk row: forward step on values (`Pilot.K3Fwd`), row soundness and
completeness (`Pilot.K3Chunk`). -/
#print axioms FlashVerify.Pilot.K3Fwd.rel_pack
#print axioms FlashVerify.Pilot.K3Fwd.step0
#print axioms FlashVerify.Pilot.K3Fwd.step1
#print axioms FlashVerify.Pilot.K3Fwd.step2
#print axioms FlashVerify.Pilot.K3Fwd.fwd
#print axioms FlashVerify.Pilot.K3Chunk.dig_of
#print axioms FlashVerify.Pilot.K3Chunk.chunk_of_row
#print axioms FlashVerify.Pilot.K3Chunk.chunk_of_env
#print axioms FlashVerify.Pilot.K3Chunk.soundness
#print axioms FlashVerify.Pilot.K3Chunk.log_of_env
#print axioms FlashVerify.Pilot.K3Chunk.honest_log
#print axioms FlashVerify.Pilot.K3Chunk.complete_of
#print axioms FlashVerify.Pilot.K3Chunk.completeness
#print axioms FlashVerify.Pilot.K3Chunk.chunkRow

/-! Step 4 groundwork G1: the log update as its own table (`Pilot.LogTable`); the K3 chunk row
pulls it (`LogTable.Pull`). -/
#print axioms FlashVerify.Pilot.LogTable.soundness
#print axioms FlashVerify.Pilot.LogTable.completeness
#print axioms FlashVerify.Pilot.LogTable.row
#print axioms FlashVerify.Pilot.LogTable.Pull.circuit

/-! Step 4.5 pilot, chunk 0 of the K3 family (the empty start segment, `Pilot.K3Chunk0`): the row
and its ensemble, the `h0` of `K3Ensemble.chunkSoundR`. -/
#print axioms FlashVerify.Pilot.K3Chunk0.zero_words
#print axioms FlashVerify.Pilot.K3Chunk0.rel_s0
#print axioms FlashVerify.Pilot.K3Chunk0.chunk0_of_row
#print axioms FlashVerify.Pilot.K3Chunk0.soundness
#print axioms FlashVerify.Pilot.K3Chunk0.completeness
#print axioms FlashVerify.Pilot.K3Chunk0.chunkRow
#print axioms FlashVerify.Pilot.K3Chunk0.ensemble
#print axioms FlashVerify.Pilot.K3Chunk0.ensemble_soundness

/-! Step 4.5 pilot, K3 chunk-1 ensemble, its export, and the two-chunk family
(`Pilot.K3Ensemble`, `Pilot.ExportK3`, `Pilot.K3Family`). -/
#print axioms FlashVerify.Pilot.K3Ensemble.ensemble_soundness
#print axioms FlashVerify.Pilot.K3Ensemble.chunkSoundR
#print axioms FlashVerify.Pilot.ExportK3.exported_soundness
#print axioms FlashVerify.Pilot.K3Family.chunkSoundR

/-! Step 4 groundwork G2: many-row chunk tables (VM chain), the hash-chip base, the cut-digest
gadget for a hash parameter (PLAN decision 12). -/
#print axioms FlashVerify.Pilot.ChunkVm.Kind.soundness
#print axioms FlashVerify.Pilot.ChunkVm.Kind.vm
#print axioms FlashVerify.Pilot.ChunkVm.name_ok
#print axioms FlashVerify.Pilot.CutDigest.blake2b
#print axioms FlashVerify.Pilot.ChunkVm.Std.kind
#print axioms FlashVerify.Pilot.ChipBase.base
#print axioms FlashVerify.Pilot.ChunkVmEx.ensemble_soundness
#print axioms FlashVerify.Pilot.ExportChunkVmEx.exported_soundness

/-! Shared chunk chain with a public view on the end message (`FlashVerify.Pilot.ChunkVmPub`;
from lane Head K7-1b, shared by lead 8ef3aea). -/
#print axioms FlashVerify.Pilot.ChunkVmPub.chunkSpecR_mono
#print axioms FlashVerify.Pilot.ChunkVmPub.verifier_aux
#print axioms FlashVerify.Pilot.ChunkVmPub.Kind.vm
#print axioms FlashVerify.Pilot.ChunkVmPub.Kind.soundness
#print axioms FlashVerify.Pilot.ChunkVmPub.Std.exitOK
#print axioms FlashVerify.Pilot.ChunkVmPub.Std.kind

-- Pilot/ChunkVmFrame
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameStep_assumptions
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameStep_N
#print axioms FlashVerify.Pilot.ChunkVmFrame.posDuty_frame

-- Pilot/ChunkVmFrameEnds
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameG_digest
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameEntryOK
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameExitOK
#print axioms FlashVerify.Pilot.ChunkVmFrame.toSubcircuit_flat
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameEntryN
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameExitN
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameEntryA
#print axioms FlashVerify.Pilot.ChunkVmFrame.frameExitA

-- Pilot/ChunkVmFrameKind
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.frame_soundness

/-! Added: previously unaudited theorems. -/
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.mid_verifier
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofKind_chain
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofKind_entryC
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofKind_exitC
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofKind_verifier
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind_entryC
#print axioms FlashVerify.Pilot.ChunkVmM.Ends.ofPubKind_exitC
#print axioms FlashVerify.Pilot.ChunkVmM.code_lt
#print axioms FlashVerify.Pilot.ChunkVmM.entryCompletenessR
#print axioms FlashVerify.Pilot.ChunkVmM.entrySoundnessR
#print axioms FlashVerify.Pilot.ChunkVmM.exitCompletenessR
#print axioms FlashVerify.Pilot.ChunkVmM.exitSoundnessR
#print axioms FlashVerify.Pilot.ChunkVmM.guarR_begin
#print axioms FlashVerify.Pilot.ChunkVmM.guarR_end
#print axioms FlashVerify.Pilot.ChunkVmM.guarR_state
#print axioms FlashVerify.Pilot.ChunkVmM.key_val
#print axioms FlashVerify.Pilot.ChunkVmM.le_of_guarR
#print axioms FlashVerify.Pilot.ChunkVmM.linP_mono
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.names_eq
#print axioms FlashVerify.Pilot.ChunkVmM.ofKind_chain
#print axioms FlashVerify.Pilot.ChunkVmM.ofKind_names
#print axioms FlashVerify.Pilot.ChunkVmM.ofKind_step
#print axioms FlashVerify.Pilot.ChunkVmM.ofPubKind_step
#print axioms FlashVerify.Pilot.ChunkVmM.progOf_le
#print axioms FlashVerify.Pilot.ChunkVmM.progOf_zero
#print axioms FlashVerify.Pilot.ChunkVmM.pubGuar_le
#print axioms FlashVerify.Pilot.ChunkVmM.reachR_entry
#print axioms FlashVerify.Pilot.ChunkVmM.reachR_lin
#print axioms FlashVerify.Pilot.ChunkVmM.slice_length
#print axioms FlashVerify.Pilot.ChunkVmM.soundness_of_ends
#print axioms FlashVerify.Pilot.ChunkVmM.specR_exit
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.stepC_guar
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.stepC_ok
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.stepC_req
#print axioms FlashVerify.Pilot.ChunkVmM.stepRowM_guar
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.vm_tables
#print axioms FlashVerify.Pilot.ChunkVmM.MKind.vm_verifier
#print axioms FlashVerify.Pilot.ChunkVmMPubEx.eval_lastOut
