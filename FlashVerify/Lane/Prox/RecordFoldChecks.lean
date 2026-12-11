import FlashVerify.Lane.Prox.RecordFoldRow
import FlashVerify.Lane.Prox.RecordFoldArrival
import FlashVerify.Lane.Prox.RecordFoldView
import FlashVerify.Lane.Prox.RecordExecution

/-! Data reads and actual constraints for the residual FOLD record checks.
The bundle groups proof arguments; its semantic Facts are conclusions of
checked circuits, never fields of the supplied bundle. -/
namespace FlashVerify.Lane.Prox.RecordFoldChecks
open FlashVerify.E3 PartState Record RecordFront RecordExecution
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Data where
  id : Nat
  d1 : _root_.Desc.Plain.DState Unit
  d2 : _root_.Desc.Plain.DState Unit
  eE : Fmt.Entry
  eR : List Fmt.Entry
  rE : Fmt.RoundView
  rR : List Fmt.RoundView
  sum : OnBytes.E
  eps : OnBytes.E
  draws : Nat → OnBytes.E

structure Witness (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (a : Data) where
  codes : OnBytes.Codes
  members : Nat
  oracles : Nat
  beforeExpected : RecordFoldShape.Inputs members oracles (F P)
  beforeCells : RecordFoldShape.Inputs members oracles (F P)
  beforeReading : RecordFoldShape.Reading codes beforeCells t.st L
  shapeRun : Run ⟨RecordFoldShape.circuit codes stage beforeExpected false,
    fun _ _ => trivial⟩ beforeCells
  afterExpected : RecordFoldShape.Inputs members oracles (F P)
  afterCells : RecordFoldShape.Inputs members oracles (F P)
  afterReading : RecordFoldShape.Reading codes afterCells a.d1.st L
  maskRun : Run ⟨RecordFoldShape.circuit codes stage afterExpected true,
    fun _ _ => trivial⟩ afterCells
  maskIndex : a.id = afterCells.1.id.val
  arrivalCells : RecordFoldArrival.Inputs (F P)
  arrivalReading : RecordFoldArrival.Reading arrivalCells (lay p cut none t rs gs).d
  arrivalRun : Run ⟨(RecordFoldArrival.circuit codes stage).isGeneralFormalCircuit,
    fun _ _ => trivial⟩ arrivalCells
  maskOption : t.mask = RecordFoldArrival.mask arrivalCells
  arrivalIndex : a.id = RecordFoldArrival.id arrivalCells
  arrivalState : a.d1 = RecordFoldArrival.after (lay p cut none t rs gs).p.firstTree
    codes stage (lay p cut none t rs gs).d arrivalCells
  rowSize : RowSize
  capacity : RowCapacity rowSize
  rowExpected : RecordFoldRow.Inputs rowSize (F P)
  rowCells : RecordFoldRow.Inputs rowSize (F P)
  rowFrame : OnBytes.GroupRow
  rowReading : row = RecordFoldRow.row rowFrame rowCells
  rowState : RecordFoldShape.view a.d2.st = RecordFoldShape.statement codes afterCells
  rowRun : Run (RecordFoldRow.checked rowSize capacity
    (RecordFoldShape.statement codes afterExpected)
    (OnBytes.ioppFoldShape stage (RecordFoldShape.layout afterExpected)) rowExpected) rowCells
  passing : F P
  passRun : Run ⟨RecordFoldRow.passCircuit.isGeneralFormalCircuit,
    fun _ _ => trivial⟩ passing
  passReading : t.pass = if passing = 1 then .claim row L else .nothing
  viewCells : RecordFoldView.Inputs (F P)
  viewReading : RecordFoldView.Reading viewCells t.roots a.d1.roots rs a.rE a.rR a.d2.opened
  sumReading : a.sum = K12Bat.word viewCells.2.1
  epsReading : a.eps = K12Bat.word viewCells.2.2
  viewRun : Run ⟨(RecordFoldView.circuit stage.k a.eE).isGeneralFormalCircuit,
    fun _ _ => trivial⟩ viewCells

structure Facts (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (a : Data) : Prop where
  pass : t.pass = .claim row L
  shapeFits : Own.foldShapeFits t.st (OnBytes.ioppFoldShape stage L) = true
  arrival : K12Fold.MaskReady (lay p cut none t rs gs).p.firstTree (lay p cut none t rs gs).d
    (OnBytes.ioppFoldShape stage L) t.mask a.id a.d1
  maskFits : Own.foldMaskFits a.d1.st (OnBytes.ioppFoldShape stage L) a.id = true
  rowFits : Own.foldRowFits a.d2.st (OnBytes.ioppFoldShape stage L) row = true
  rounds : rs.take (1 + stage.k) = a.rE :: a.rR
  heard : First.Close.heard "FOLD epsilon" 1 a.eE a.rE
    (a.d1.roots - t.roots) = .ok ([a.sum], a.eps)
  roundsDone : rs.drop (1 + stage.k) = []
  opened : a.d2.opened = []

theorem facts (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (a : Data) (x : Witness p cut t rs gs row L stage a) :
    Facts p cut t rs gs row L stage a := by
  have hs := spec x.shapeRun
  have hm := spec x.maskRun
  have shapeFits := RecordFoldShape.shape_of_spec x.codes stage x.beforeExpected x.beforeCells
    t.st L x.beforeReading x.shapeRun.env.data hs
  have maskFits := RecordFoldShape.mask_of_spec x.codes stage x.afterExpected x.afterCells
    a.d1.st L x.afterReading x.maskRun.env.data hm
  have hc : (lay p cut none t rs gs).d.st.codes = x.codes :=
    congrArg (fun S : OnBytes.Statement => S.codes) x.beforeReading.state
  have arrival := RecordFoldArrival.arrival_of_spec (lay p cut none t rs gs).p.firstTree
    x.codes stage L (lay p cut none t rs gs).d x.arrivalCells hc x.arrivalReading
    (spec x.arrivalRun)
  have rowFits := RecordFoldRow.rowFits_of_spec x.rowSize x.capacity
    (RecordFoldShape.statement x.codes x.afterExpected)
    (OnBytes.ioppFoldShape stage (RecordFoldShape.layout x.afterExpected))
    x.rowExpected x.rowCells x.rowFrame x.rowRun.env.data (spec x.rowRun)
  have heq : x.afterCells = x.afterExpected := hm.1
  have rowFits' : Own.foldRowFits a.d2.st (OnBytes.ioppFoldShape stage L) row = true := by
    rw [← RecordFoldShape.row_view a.d2.st, x.rowState,
      RecordFoldShape.row_layout _ stage L (RecordFoldShape.layout x.afterCells) row
        ⟨x.afterReading.layout.1, x.afterReading.layout.2.1⟩, heq]
    exact (congrArg (fun r : OnBytes.GroupRow =>
      Own.foldRowFits (RecordFoldShape.statement x.codes x.afterExpected)
        (OnBytes.ioppFoldShape stage (RecordFoldShape.layout x.afterExpected)) r)
      x.rowReading).trans rowFits
  have viewFacts := RecordFoldView.facts_of_spec stage.k a.eE x.viewCells t.roots a.d1.roots
    rs a.rE a.rR a.d2.opened x.viewReading (spec x.viewRun)
  refine ⟨?_, shapeFits, ?_, ?_, rowFits', viewFacts.rounds, ?_,
    viewFacts.roundsDone, viewFacts.opened⟩
  · have hp : x.passing = 1 := spec x.passRun
    rw [x.passReading, if_pos hp]
  · simpa only [x.maskOption, x.arrivalIndex, x.arrivalState] using arrival
  · simpa only [x.maskIndex] using maskFits
  · simpa only [x.sumReading, x.epsReading] using viewFacts.heard

end FlashVerify.Lane.Prox.RecordFoldChecks
