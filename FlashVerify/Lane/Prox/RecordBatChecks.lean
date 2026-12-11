import FlashVerify.Lane.Prox.RecordBatBegin
import FlashVerify.Lane.Prox.RecordBatRows
import FlashVerify.Lane.Prox.RecordBatSource
import FlashVerify.Lane.Prox.RecordBatFrame
import FlashVerify.Lane.Prox.RecordBatTrees

/-! BAT's group, beginning, frame, run-row and post-state constraints. This
bundles data readings and actual circuit executions, then derives the complete
record contract. The run array is wired from the carried front and
sample-row cells by `RecordBatSource`; there is no raw run-array reading. -/
namespace FlashVerify.Lane.Prox.RecordBatChecks
open FlashVerify.E3 PartState Record RecordFront RecordExecution
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Witness (p : P12) (t : T12) (G : OnBytes.Group) (n : Nat) (first : Nat × Nat) where
  size : FrontSize
  codes : OnBytes.Codes
  frame : T12
  cells : FrontCells size (F P)
  sampleRowCapacity : Nat
  samples : RecordBatSource.Samples size sampleRowCapacity
  state : t.st = (RecordBatSource.abs codes frame cells samples).st
  index : t.g = cells.group.val
  groupReading : G = RecordGroup.groupValue codes (RecordBatSource.withSamples frame samples) cells
  groups : size.groups ≤ P
  members : size.members ≤ P
  oracles : size.oracles ≤ P
  groupRun : Run ⟨(RecordGroup.circuit size groups members oracles).isGeneralFormalCircuit,
    fun _ _ => trivial⟩ (RecordGroup.inputOf cells)
  sampleCapacity : Nat
  countBound : (sampleCapacity + 2) * 2 ^ 32 < P
  beginCells : K12Group.BeginInputs sampleCapacity (F P)
  beginReading : RecordBatBegin.Reading t.st G beginCells
  beginRun : Run ⟨(RecordBatBegin.circuit sampleCapacity n).isGeneralFormalCircuit,
    fun _ _ => trivial⟩ beginCells
  frameSize : RowContextSize
  frameExpected : RecordBatFrame.Inputs frameSize (F P)
  frameCells : RecordBatFrame.Inputs frameSize (F P)
  frameReading : RecordBatFrame.Reading frameCells t G
  frameRun : Run ⟨RecordBatFrame.circuit frameExpected, fun _ _ => trivial⟩ frameCells
  bounds : FrontBounds size codes
  codeBounds : RowCodeBounds codes
  selected : Fin size.groups
  runLayout : RecordBatSource.Meta size (F P)
  runFits : RecordBatSource.Fits sampleRowCapacity selected runLayout
  runLength : (RecordBatSource.schedule (cap := sampleRowCapacity) runLayout).length = n
  lockRun : Run (RecordBatSource.lockCheck runLayout) (RecordBatSource.metaOf selected cells)
  rowCapacity : RowCapacity size.row
  rowLayouts : Vector (RowInput (rowContextSize size codes) size.row (F P)) n
  rowRun : Run (RecordBatRows.checked n (rowContextSize size codes) size.row rowCapacity rowLayouts)
    (RecordBatSource.runInputs codes selected cells samples runLayout runLength)
  keptCapacity : Nat
  keptBound : keptCapacity ≤ P
  postCells : RecordBatPost.Inputs keptCapacity (F P)
  postReading : RecordBatPost.Reading postCells G
  postRun : Run ⟨(RecordBatPost.circuit keptCapacity keptBound first).isGeneralFormalCircuit,
    fun _ _ => trivial⟩ postCells
  treeSize : FrontSize
  symbols : Nat
  treeCodes : OnBytes.Codes
  treeFrame : T12
  treeExpected : RecordBatTrees.Inputs treeSize symbols (F P)
  treeCells : RecordBatTrees.Inputs treeSize symbols (F P)
  treeState : t = RecordBatTrees.abs treeCodes treeFrame treeCells
  treeRun : Run ⟨RecordBatTrees.circuit p treeCodes treeFrame treeExpected,
    fun _ _ => trivial⟩ treeCells

structure Facts (p : P12) (t : T12) (G : OnBytes.Group) (n : Nat) (first : Nat × Nat) :
    Prop extends RecordBatBegin.Facts t G n where
  frame : OnBytes.Means.combineFrameAt (OnBytes.Slice.begun t.st t.g G) t.g
    (K12Bat.inputFor t G) = true
  rows : ∀ k (hk : k < (K12Bat.inputFor t G).rows.size),
    ((OnBytes.Slice.begun t.st t.g G).groups[t.g]?).any
      (fun H => OnBytes.Means.rowInB (OnBytes.Slice.begun t.st t.g G) H
        (K12Bat.inputFor t G).rows[k]) = true
  post : ∀ x row, Own.batch (OnBytes.Slice.begun t.st t.g G) t.g (K12Bat.inputFor t G) x = some row →
    ((K12Bat.after p t G row).st.groups[t.g]?).any
      (fun H => H.code == first.1 && H.maskCode == first.2) = true ∧
    noKept (K12Bat.after p t G row) = true ∧
    H2K.First.gpOk p (K12Bat.after p t G row) = true ∧
    H2K.First.labelsOk p (K12Bat.after p t G row) = true

theorem facts (p : P12) (t : T12) (G : OnBytes.Group) (n : Nat) (first : Nat × Nat) (hn : n < P)
    (x : Witness p t G n first) : Facts p t G n first := by
  have hg := RecordGroup.groupValue_record x.codes
    (RecordBatSource.withSamples x.frame x.samples) x.cells (spec x.groupRun)
  have hgroup : t.st.groups[t.g]? = some G ∧
      G.members.all (fun o => decide (o < t.st.oracles.size)) = true := by
    simpa only [x.state, x.index, x.groupReading, RecordBatSource.abs] using hg
  have hb := RecordBatBegin.facts_of_spec x.countBound hn p t G x.beginCells
    x.beginReading (spec x.beginRun) hgroup.1 hgroup.2
  have hreading := RecordBatSource.reading x.codes x.bounds x.codeBounds x.frame x.cells
    x.samples x.selected x.runLayout x.runFits
    (RecordBatSource.lockCheck_spec _ _ _ (spec x.lockRun)) x.runLength t G
    x.state x.index hgroup.1 hgroup.2
  have hrows := RecordBatRows.rows_of_spec n (rowContextSize x.size x.codes) x.size.row
    x.rowCapacity x.rowLayouts
    (RecordBatSource.runInputs x.codes x.selected x.cells x.samples x.runLayout x.runLength)
    t G hgroup.1 hreading x.rowRun.env.data (spec x.rowRun)
  refine ⟨hb, RecordBatFrame.frame_of_spec x.frameExpected x.frameCells t G hgroup.1
    x.frameReading x.frameRun.env.data (spec x.frameRun),
    hrows, ?_⟩
  intro draw row hbatch
  have hcodes := RecordBatPost.codes_of_spec first x.postCells G x.postReading (spec x.postRun)
  have hkept := RecordBatPost.kept_of_spec first x.postCells G x.postReading (spec x.postRun)
  have hno := RecordBatPost.noKept_of_batch p t G hkept draw row hbatch
  have hk : row.kept = #[] := by
    have hzero : row.kept.isEmpty = true := by
      change (row.kept.isEmpty && _) = true at hno
      rw [Bool.and_eq_true] at hno
      exact hno.1
    exact Array.isEmpty_iff.mp hzero
  have htrees := RecordBatTrees.trees_of_spec p x.treeCodes x.treeFrame x.treeExpected x.treeCells
    t G x.treeState hgroup.1 x.treeRun.env.data (spec x.treeRun) row hk
  exact ⟨RecordBatPost.codes_after p t G first hgroup.1 hcodes row, hno, htrees⟩

end FlashVerify.Lane.Prox.RecordBatChecks
