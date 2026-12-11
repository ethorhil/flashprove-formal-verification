import FlashVerify.Lane.Prox.RecordProducerStorage
import FlashVerify.Lane.Prox.RecordFrontStored
import Johnson.Desc.Ok.PlanWritten.SizedLit

/-! Concrete numeric certificates and folded-index source coverage.
This is not yet coverage of the complete stores at all nine fronts: later
batch/fold/switch, door and range-row provenance remains separate. -/
namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record OnBytes.Params
open OnBytes (Codes VectorLay vectorLay SampleSeed Row E ceilLog2)
open VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Discharge the word-domain arithmetic for every stored stage. No claim
about row counts or actual producer buffers follows just from this fact. -/
theorem stored_stage_storage_arithmetic (inst : StoredFront) :
    ((storedParams inst).nums.stages.all fun s =>
      decide (max 1 s.k + ceilLog2 s.C.l ≤ 30) &&
      decide (s.h + ceilLog2 s.Z.l ≤ 30) &&
      decide (s.C.r < 2 ^ 32 - 1 ∧ s.Z.r < 2 ^ 32 - 1)) = true := by
  cases inst <;> decide +kernel

inductive StoredFolded where
  | proof | key
  deriving DecidableEq

def storedFoldedCodes : StoredFolded → Codes
  | .proof => VerifiableInference.PlanWritten.proofSizedFull.codes
  | .key => Lk6.AtPlan.keyFull.codes

def storedFoldedShape : StoredFolded → FoldeqShape
  | .proof => VerifiableInference.PlanWritten.proofSizedFull.batch.shape.fold
  | .key => Lk6.AtPlan.keyFull.once.shape.fold

def storedFoldedLay (file : StoredFolded) : VectorLay :=
  vectorLay (storedFoldedCodes file) (storedFoldedShape file).u (storedFoldedShape file).rowsHigh

def storedRecGammaSize (file : StoredFolded) : RowSize :=
  recGammaStorageSize (storedFoldedShape file).index (storedFoldedLay file)

theorem storedRecGamma_capacity (file : StoredFolded) : RowCapacity (storedRecGammaSize file) := by
  cases file <;> constructor <;> decide +kernel

theorem storedRecGamma_general (file : StoredFolded) : GeneralRowSize (storedRecGammaSize file) := by
  cases file <;> constructor <;> decide +kernel

/-- The actual recGamma maker feeding the folded-row front at proof:c2:p9
and key:c2:p9. The source seed-length attachment is explicit; no successful
rowL or fixed metadata equality is a premise. -/
theorem stored_recGamma_storage (file : StoredFolded) (oracle : Nat)
    (seed : SampleSeed) (hs : seed.z.length ≤ (storedFoldedShape file).index.cubeBits)
    (answer : Nat) (weights targets : Array E) (row : Row)
    (h : _root_.Desc.K14.recGamma (storedFoldedShape file).index seed answer weights targets
      ⟨oracle, storedFoldedLay file⟩ = some row) :
    RowStorage (storedRecGammaSize file) row :=
  recGamma_row_storage _ seed hs answer weights targets _ row h

/-- At the checked LAYS call, the key guard supplies every seed's length.
Only the public source shape and the input layout view need attaching. -/
theorem stored_laysRec_storage (file : StoredFolded) (p : _root_.Desc.Plain.Par)
    (d out : _root_.Desc.K14.St) (rs : List Fmt.RoundView)
    (shape : p.S.fold = storedFoldedShape file)
    (lay : d.loc.oU.lay = storedFoldedLay file)
    (h : _root_.Desc.K14.laysRec p d rs = some out) :
    ∃ joined rows,
      Ground.joinP d d.loc.gU d.loc.oU.oracle false = some joined ∧
      (d.loc.key.seeds.zipIdx.mapM fun x => _root_.Desc.K14.recGamma p.S.fold.index
        x.1 x.2 (_root_.Desc.K14.weights p.S d.loc) d.loc.key.record d.loc.oU) = some rows ∧
      (∀ r ∈ rows, RowStorage (storedRecGammaSize file) r) ∧
      Ground.addRowsP joined d.loc.gU rows = some out := by
  obtain ⟨joined, rows, hj, hm, hb, ha⟩ := laysRec_produced_storage p d out rs h
  refine ⟨joined, rows, hj, hm, ?_, ha⟩
  intro row hr
  have hs := hb row hr
  rw [shape, lay] at hs
  exact hs

def storedLocXSize (file : StoredFolded) : RowSize :=
  locXStorageSize (storedFoldedShape file) (storedFoldedLay file)

theorem storedLocX_capacity (file : StoredFolded) : RowCapacity (storedLocXSize file) := by
  cases file <;> constructor <;> decide +kernel

theorem storedLocX_general (file : StoredFolded) : GeneralRowSize (storedLocXSize file) := by
  cases file <;> constructor <;> decide +kernel

theorem stored_locX_storage (file : StoredFolded) (oracle x : Nat)
    (weights : Array E) (column : Array OnBytes.F) (row : Row)
    (h : _root_.Desc.K14.locX (storedFoldedShape file) x weights column
      ⟨oracle, storedFoldedLay file⟩ = some row) : RowStorage (storedLocXSize file) row :=
  locX_row_storage _ x weights column _ row h

/-- For these concrete source layouts the front dispatcher selects general
metadata computation, for every template value. -/
theorem storedRecGamma_no_fallback (file : StoredFolded) (w : FrontSize)
    (hw : w.row = storedRecGammaSize file) (codes : Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row)
    (layout : RowInput (rowContextSize w codes) w.row (F P)) :
    (frontRow codes bounds capacity layout).main =
      rowLGeneralCircuit (rowContextSize w codes) w.row
        (frontRowShapeConfig codes bounds capacity (by rw [hw]; exact storedRecGamma_general file))
        bounds.groups.le bounds.pads.le := by
  exact frontRow_general_main codes bounds capacity
    (by rw [hw]; exact storedRecGamma_general file) layout

end FlashVerify.Lane.Prox.RecordFront
