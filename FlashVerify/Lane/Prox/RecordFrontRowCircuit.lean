import FlashVerify.Lane.Prox.RecordFrontRowView
import FlashVerify.Lane.Prox.RecordRowL
import FlashVerify.Lane.Prox.RecordRowLGeneral

/-! Preserve the front's capacity-parametric API while selecting the general
row checker whenever its numeric layout domain is available. The choice is
made from public capacities, never from witness metadata. -/
namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
open VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option Elab.async false

/-- The additional public layout limits of the varying-metadata checker.
`RowCapacity` already supplies the dense-slot limit. -/
def GeneralRowSize (r : RowSize) : Prop :=
  r.pairs < 2 ^ 32 ∧ r.values < 2 ^ 32 - 1 ∧
    r.own < 2 ^ 32 ∧ r.stretch < 2 ^ 32 - 1

instance (r : RowSize) : Decidable (GeneralRowSize r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def frontRowShapeConfig {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row) : RowShapeConfig (rowContextSize w codes) w.row where
  baseCodes := bounds.base.le
  maskCodes := bounds.mask.le
  oracles := bounds.oracles.le
  members := bounds.members.le
  row := capacity
  shape := ⟨small.1, capacity.denseBits, small.2.1, small.2.2.1, small.2.2.2⟩

def frontRowChecked {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    GeneralFormalCircuit (F P) (RowInput (rowContextSize w codes) w.row) unit :=
  if small : GeneralRowSize w.row then
    rowLGeneral (rowContextSize w codes) w.row
      (frontRowShapeConfig codes bounds capacity small) bounds.groups.le bounds.pads.le
  else
    rowL (rowContextSize w codes) w.row layout bounds.groups.le bounds.oracles.le
      bounds.pads.le bounds.members.le capacity

theorem frontRowChecked_spec {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout i : RowInput (rowContextSize w codes) w.row (F P)) (data : ProverData (F P)) :
    (frontRowChecked codes bounds capacity layout).Spec i () data ↔
      Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true := by
  unfold frontRowChecked
  split <;> rfl

theorem frontRowChecked_assumptions {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout i : RowInput (rowContextSize w codes) w.row (F P)) (data : ProverData (F P)) :
    (frontRowChecked codes bounds capacity layout).Assumptions i data := by
  unfold frontRowChecked
  split <;> trivial

theorem frontRowChecked_general {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    frontRowChecked codes bounds capacity layout =
      rowLGeneral (rowContextSize w codes) w.row
        (frontRowShapeConfig codes bounds capacity small) bounds.groups.le bounds.pads.le := by
  simp only [frontRowChecked, dif_pos small]

/-- Changing the template cannot change any row circuit in the supported domain. -/
theorem frontRowChecked_layout_independent {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row)
    (a b : RowInput (rowContextSize w codes) w.row (F P)) :
    frontRowChecked codes bounds capacity a = frontRowChecked codes bounds capacity b := by
  rw [frontRowChecked_general codes bounds capacity small a,
    frontRowChecked_general codes bounds capacity small b]

/-- Present the common spec explicitly, so callers never unfold the dispatch. -/
def frontRow {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    GeneralFormalCircuit (F P) (RowInput (rowContextSize w codes) w.row) unit where
  main := (frontRowChecked codes bounds capacity layout).main
  elaborated := (frontRowChecked codes bounds capacity layout).elaborated
  channelsWithRequirements := (frontRowChecked codes bounds capacity layout).channelsWithRequirements
  requirementsChannelsLawful := (frontRowChecked codes bounds capacity layout).requirementsChannelsLawful
  Spec i _ _ := Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true
  ProverAssumptions := (frontRowChecked codes bounds capacity layout).ProverAssumptions
  soundness := by
    intro offset env vars input hi ha hh
    have h := (frontRowChecked codes bounds capacity layout).soundness offset env vars input hi
      (frontRowChecked_assumptions codes bounds capacity layout input env.data) hh
    exact ⟨(frontRowChecked_spec codes bounds capacity layout input env.data).mp h.1, h.2⟩
  completeness := (frontRowChecked codes bounds capacity layout).completeness

theorem frontRow_general_main {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    (frontRow codes bounds capacity layout).main =
      rowLGeneralCircuit (rowContextSize w codes) w.row
        (frontRowShapeConfig codes bounds capacity small) bounds.groups.le bounds.pads.le := by
  change (frontRowChecked codes bounds capacity layout).main = _
  rw [frontRowChecked_general codes bounds capacity small layout]
  rfl

theorem frontRow_main_layout_independent {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row)
    (a b : RowInput (rowContextSize w codes) w.row (F P)) :
    (frontRow codes bounds capacity a).main = (frontRow codes bounds capacity b).main := by
  rw [frontRow_general_main codes bounds capacity small a,
    frontRow_general_main codes bounds capacity small b]

theorem frontRow_general_honest {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (small : GeneralRowSize w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    (frontRow codes bounds capacity layout).ProverAssumptions =
      rowLGeneralHonest (rowContextSize w codes) w.row
        (frontRowShapeConfig codes bounds capacity small) bounds.groups.le bounds.pads.le := by
  change (frontRowChecked codes bounds capacity layout).ProverAssumptions = _
  rw [frontRowChecked_general codes bounds capacity small layout]
  rfl

end FlashVerify.Lane.Prox.RecordFront
