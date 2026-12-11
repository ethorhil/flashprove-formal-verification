import FlashVerify.Lane.Prox.K12ChunkPlan
import FlashVerify.Lane.Prox.K12Boundary
import FlashVerify.Lane.Prox.K12Front
import FlashVerify.Lane.Prox.K12ChunkRead
import FlashVerify.Lane.Prox.K12ChunkRefine
import FlashVerify.Lane.Prox.K12ChunkFold
import FlashVerify.Lane.Prox.K12ChunkCarry
import FlashVerify.Lane.Prox.K12ChunkPending
import FlashVerify.Lane.Prox.K12ChunkFoldHistory
import FlashVerify.Lane.Prox.K12ChunkRoots
import FlashVerify.Lane.Prox.K12ChunkForward
import FlashVerify.Lane.Prox.K12ChunkSchedule
import FlashVerify.Lane.Prox.K12ChunkRootWrite
import FlashVerify.Lane.Prox.K12ChunkBase
import FlashVerify.Lane.Prox.K12ChunkBaseRead
import FlashVerify.Lane.Prox.K12ChunkDuties
import FlashVerify.Lane.Prox.K12ChunkAssembly
import FlashVerify.Lane.Prox.K12ChunkReaderSeq
import FlashVerify.Lane.Prox.K12ChunkCells
import FlashVerify.Lane.Prox.K12ChunkStageRel
import FlashVerify.Lane.Prox.K12ChunkViewSound
import FlashVerify.Lane.Prox.K12ChunkBaseCommit
import FlashVerify.Lane.Prox.K12ChunkValueLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-!
K12-C phase 1 integration: authenticated MS-1 plans, executable whole-part
sequence and its Segment-to-PartSteps refinement, physical cut-cell blocks,
hash-parametric entry/exit gadgets, concrete RC-1 reader/tree wiring, and
reader-wired small fold arithmetic rows, collision-tolerant semantic record
split, pending-fold invariant and executable final fold commit. The full per-shape duties and in-chunk
representation are not assembled into a concrete MKind yet, so the concrete
`K12Chunk.chunkSoundR` (K12ChunkValueLaw) still takes that MKind and its closure.
K12ChunkAssembly now supplies a relation-parametric MKind/ensemble scaffold
and conditional soundness, explicitly awaiting the concrete Rows and Closure.
Contract 18 r2b (value law, on 4.4's main files): `K12ChunkValueLaw` has the chunk relation
(E = erased equality; record handle, Inv, carry, beside one hist handle over a tied hist) and
`K12Chunk.chunkSoundR`, the forward clause, conditional on K12-C's own MKind (nine shape
rows with PosDuty) and closure. The settle-chunk kind is the Encoding lane's
(K12ChunkSettleCarry/SettleStep are no longer imported).
K12ChunkViewParts composes the six named K12-CI view congruences;
K12ChunkViewSound lifts class execution to actual raw-state execution.
Its ensemble soundness is still conditional on concrete Rows/Ends/Closure.
Contract 17's replacement schedule is K12ChunkSchedule.chunks: shape-only
stage rows, baseRead, settle chunks, then BASE by value. K12ChunkPlan's
whole-part progress is the historical pre-contract-17 refinement and is not
a proof of this new schedule. K12ChunkForward supplies the forward-only
entry rule, with global placement owned by 4.7. The unconnected duties and
remaining decoder and shape duties are listed in docs/lane-notes/K12-C.md.
-/
namespace FlashVerify.Lane.Prox.K12Chunk

open FlashVerify.Contract FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.E3 (Ext)
open VerifiableInference.Desc VerifiableInference.Desc.K12

section Ends

variable {C : TypeMap} [ProvableType C] {H : CutHashI} (G : CutDigest.Gadget H C)

/-- Hash all cut cells through the selected gadget, retaining exactly those cells. -/
def entryMain (x : Var C (F P)) : Circuit (F P) (Var (EOut C) (F P)) := do
  let d ← G.circuit x
  return ⟨d, x⟩

instance entryElaborated : ElaboratedCircuit (F P) C (EOut C) (entryMain G) := by
  elaborate_circuit

def entry : GeneralFormalCircuit (F P) C (EOut C) where
  main := entryMain G
  elaborated := entryElaborated G
  Spec x o data := G.circuit.Spec x o.d data ∧ o.x = x
  ProverAssumptions x data hint := G.circuit.ProverAssumptions x data hint
  ProverSpec x o hint := G.circuit.ProverSpec x o.d hint ∧ o.x = x
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [entryMain]
    exact ⟨h_holds (G.assume _ _), Or.inr (G.assume _ _)⟩
  completeness := by
    circuit_proof_start [entryMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

def exitMain (x : Var (XH C unit) (F P)) : Circuit (F P) (Var Digest32 (F P)) :=
  G.circuit x.x

instance exitElaborated : ElaboratedCircuit (F P) (XH C unit) Digest32 (exitMain G) := by
  elaborate_circuit

def exit : GeneralFormalCircuit (F P) (XH C unit) Digest32 where
  main := exitMain G
  elaborated := exitElaborated G
  Spec a d data := G.circuit.Spec a.x d data
  ProverAssumptions a data hint := G.circuit.ProverAssumptions a.x data hint
  ProverSpec a d hint := G.circuit.ProverSpec a.x d hint
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [exitMain]
    exact ⟨h_holds (G.assume _ _), Or.inr (G.assume _ _)⟩
  completeness := by
    circuit_proof_start [exitMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

theorem entry_digest (x : C (F P)) (o : EOut C (F P)) (data : ProverData (F P))
    (hs : (entry G).Spec x o data) :
    digestOf o.d = (Ledger.BlobFor.ofProvable C).handle H x ∧ o.x = x :=
  ⟨G.sound x o.d data hs.1, hs.2⟩

theorem exit_digest (a : XH C unit (F P)) (d : Digest32 (F P)) (data : ProverData (F P))
    (hs : (exit G).Spec a d data) :
    digestOf d = (Ledger.BlobFor.ofProvable C).handle H a.x := G.sound a.x d data hs

/-- Every cut cell is authenticated, including HistB, stage history and roots.
This theorem does not assert correctness of their semantic decoding. -/
theorem cut_cells_pinned (hH : H.InStatement) (a b : C (F P))
    (hh : (Ledger.BlobFor.ofProvable C).handle H a =
      (Ledger.BlobFor.ofProvable C).handle H b) : a = b ∨ HashCollision :=
  ((Ledger.BlobFor.ofProvable C).eq_or_collision H hh).imp_right hH

end Ends

/-- PX-R2's front assertion (RowLOk discharged inside RecordFront's circuit) -> the actual
roundless front part on the fixed input projection of the carried front cells. -/
theorem front_step (p : P12) (t : T12) {w : PartState.FrontSize}
    (codes : OnBytes.Codes) (bounds : RecordFront.FrontBounds w codes)
    (capacity : Record.RowCapacity w.row) (codeBounds : RecordFront.RowCodeBounds codes)
    (layout : PartState.FrontCells w (F P)) (frame : T12) (x : PartState.FrontCells w (F P))
    (state : t = PartState.frontAbs codes frame x) (d : ProverData (F P))
    (hs : K12Front.Spec p w codes bounds capacity layout (RecordFront.fullInputOf codes x) () d)
    (ft : Nat) :
    blockStep ft ((guardedProximityTestParts.front p).at "the front" p.place [] : Block T12 Unit)
      t ([], []) = some t := by
  rw [K12Stages.blockStep_partAt_nil]
  rw [(K12Front.guarded_front_of_spec p codes bounds capacity codeBounds layout frame x t state d
    hs [] []).2]
  rfl

/-- K12-9's exact whole-kind conclusion, available once row integration has
constructed all PartSteps; it is not ensemble or chunk soundness. -/
theorem whole_step (i : K12Kind.Instance) {ft : Nat} {ws : List FlashVerify.Compose.BWit}
    {t : T12} (parts : K12Kind.Parts i ft ws t) :
    blockStep ft (K12Kind.kind i) t parts.wit = some parts.last :=
  K12Kind.step_of_parts i parts

end FlashVerify.Lane.Prox.K12Chunk
