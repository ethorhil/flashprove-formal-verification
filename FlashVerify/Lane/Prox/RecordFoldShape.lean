import FlashVerify.Lane.Prox.RecordBasePair
import FlashVerify.Lane.Prox.RecordLock

/-! Fixed-metadata FOLD shape specialization, matching rowLCircuit's layout
boundary. Every metadata cell is constrained, including counts, option tags,
sampled flags and selected mask. No coefficients or predicate bits occur in
this input. A varying-metadata checker remains PX-R's separate boundary. -/
namespace FlashVerify.Lane.Prox.RecordFoldShape
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Slot (F : Type) where
  member : F
  kept : F
  mainTag : F
  mainFirst : F
  maskTag : F
  maskFirst : F
deriving ProvableStruct

structure Counts (F : Type) where
  members : F
  kept : F
  main : F
  masks : F
  oracles : F
  id : F
deriving ProvableStruct

abbrev Inputs (n N : Nat) := ProvablePair Counts
  (ProvablePair (ProvableVector Slot n) (ProvableVector RecordBasePair.OracleData N))

def option (tag value : F P) : Option Nat := if tag = 1 then some value.val else none

def layout {n N : Nat} (i : Inputs n N (F P)) : OnBytes.GroupLayout where
  members := ((i.2.1.toList.take i.1.members.val).map (fun x => x.member.val)).toArray
  kept := ((i.2.1.toList.take i.1.kept.val).map (fun x => decide (x.kept = 1))).toArray
  mainFirst := ((i.2.1.toList.take i.1.main.val).map (fun x => option x.mainTag x.mainFirst)).toArray
  maskFirst := ((i.2.1.toList.take i.1.masks.val).map (fun x => option x.maskTag x.maskFirst)).toArray

def oracle (x : RecordBasePair.OracleData (F P)) : OnBytes.Oracle where
  shape := shapeAbs x.shape
  sampled := decide (x.sampled = 1)

def statement {n N : Nat} (codes : OnBytes.Codes) (i : Inputs n N (F P)) : OnBytes.Statement where
  codes := codes
  oracles := ((i.2.2.toList.take i.1.oracles.val).map oracle).toArray

/-- Only the fields read by foldShapeFits/foldMaskFits. -/
def oracleView (o : OnBytes.Oracle) : OnBytes.Oracle := { shape := o.shape, sampled := o.sampled }

def view (S : OnBytes.Statement) : OnBytes.Statement :=
  { codes := S.codes, oracles := S.oracles.map oracleView }

theorem shape_view (S : OnBytes.Statement) (F : OnBytes.FoldShape) :
    Own.foldShapeFits (view S) F = Own.foldShapeFits S F := by
  unfold Own.foldShapeFits
  dsimp only [view]
  cases hc : S.codes.base[F.code]? <;> cases hz : S.codes.mask[F.maskCode]? <;>
    simp only [hc, hz]
  apply congrArg₂ Bool.and
  · apply congrArg (Bool.and _)
    apply congrArg (List.all _)
    funext j
    simp only [Array.getElem?_map]
    cases S.oracles[F.layout.members.getD j OnBytes.noId]? <;> rfl
  · apply congrArg (List.any _)
    funext j
    simp only [Array.getElem?_map]
    cases S.oracles[F.layout.members.getD j OnBytes.noId]? <;> rfl

theorem mask_view (S : OnBytes.Statement) (F : OnBytes.FoldShape) (id : Nat) :
    Own.foldMaskFits (view S) F id = Own.foldMaskFits S F id := by
  unfold Own.foldMaskFits
  dsimp only [view]
  simp only [Array.getElem?_map]
  cases S.oracles[id]? <;> rfl

theorem tableBits_view (S : OnBytes.Statement) (o : Nat) (p : OnBytes.Part) :
    (view S).tableBits o p = S.tableBits o p := by
  simp only [OnBytes.Statement.tableBits, OnBytes.Statement.rowBits,
    OnBytes.Statement.placeBits, view, Array.getElem?_map]
  cases S.oracles[o]? <;> rfl

theorem row_view (S : OnBytes.Statement) (shape : OnBytes.FoldShape) (row : OnBytes.GroupRow) :
    Own.foldRowFits (view S) shape row = Own.foldRowFits S shape row := by
  simp only [Own.foldRowFits, show (view S).codes = S.codes from rfl, tableBits_view]

theorem statement_view {n N : Nat} (codes : OnBytes.Codes) (i : Inputs n N (F P)) :
    view (statement codes i) = statement codes i := by
  simp [view, statement, oracleView, oracle, Array.map_map, List.map_map, Function.comp_def]
  rfl

def shapeCheck {n N : Nat} (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (i : Inputs n N (F P)) : Bool :=
  Own.foldShapeFits (statement codes i) (OnBytes.ioppFoldShape stage (layout i))

def maskCheck {n N : Nat} (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (i : Inputs n N (F P)) : Bool :=
  Own.foldMaskFits (statement codes i) (OnBytes.ioppFoldShape stage (layout i)) i.1.id.val

/-- The public specialization is checked cell by cell before its precomputed
shape test can be used. In particular a different oracle count, missing
lookup, member index, offset, option or sampled mark cannot pass. -/
def circuit {n N : Nat} (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (expected : Inputs n N (F P)) (isMask : Bool) :
    GeneralFormalCircuit (F P) (Inputs n N) unit :=
  projectedLock id id (fun _ _ => rfl) expected
    (if isMask then maskCheck codes stage expected else shapeCheck codes stage expected)

structure Reading {n N : Nat} (codes : OnBytes.Codes) (i : Inputs n N (F P))
    (S : OnBytes.Statement) (L : OnBytes.GroupLayout) : Prop where
  state : view S = statement codes i
  layout : L.members = (layout i).members ∧ L.kept = (layout i).kept ∧
    L.mainFirst = (layout i).mainFirst ∧ L.maskFirst = (layout i).maskFirst

theorem shape_layout (S : OnBytes.Statement) (stage : OnBytes.Params.IoppStage)
    (L L' : OnBytes.GroupLayout)
    (h : L.members = L'.members ∧ L.kept = L'.kept ∧
      L.mainFirst = L'.mainFirst ∧ L.maskFirst = L'.maskFirst) :
    Own.foldShapeFits S (OnBytes.ioppFoldShape stage L) =
      Own.foldShapeFits S (OnBytes.ioppFoldShape stage L') := by
  simp only [Own.foldShapeFits, OnBytes.ioppFoldShape, h.1, h.2.1, h.2.2.1, h.2.2.2]
  rfl

theorem mask_layout (S : OnBytes.Statement) (stage : OnBytes.Params.IoppStage)
    (L L' : OnBytes.GroupLayout) (id : Nat) (h : L.members = L'.members) :
    Own.foldMaskFits S (OnBytes.ioppFoldShape stage L) id =
      Own.foldMaskFits S (OnBytes.ioppFoldShape stage L') id := by
  simp only [Own.foldMaskFits, OnBytes.ioppFoldShape, h]

theorem row_layout (S : OnBytes.Statement) (stage : OnBytes.Params.IoppStage)
    (L L' : OnBytes.GroupLayout) (row : OnBytes.GroupRow)
    (h : L.members = L'.members ∧ L.kept = L'.kept) :
    Own.foldRowFits S (OnBytes.ioppFoldShape stage L) row =
      Own.foldRowFits S (OnBytes.ioppFoldShape stage L') row := by
  simp only [Own.foldRowFits, OnBytes.ioppFoldShape, h.1, h.2]

theorem shape_of_spec {n N : Nat} (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (expected i : Inputs n N (F P)) (S : OnBytes.Statement) (L : OnBytes.GroupLayout)
    (rd : Reading codes i S L) (d : ProverData (F P))
    (h : (circuit codes stage expected false).Spec i () d) :
    Own.foldShapeFits S (OnBytes.ioppFoldShape stage L) = true := by
  obtain ⟨heq, hgood⟩ := h
  change i = expected at heq
  change shapeCheck codes stage expected = true at hgood
  rw [← shape_view S, rd.state, shape_layout _ stage L (layout i) rd.layout]
  simpa only [heq, shapeCheck] using hgood

theorem mask_of_spec {n N : Nat} (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (expected i : Inputs n N (F P)) (S : OnBytes.Statement) (L : OnBytes.GroupLayout)
    (rd : Reading codes i S L) (d : ProverData (F P))
    (h : (circuit codes stage expected true).Spec i () d) :
    Own.foldMaskFits S (OnBytes.ioppFoldShape stage L) i.1.id.val = true := by
  obtain ⟨heq, hgood⟩ := h
  change i = expected at heq
  change maskCheck codes stage expected = true at hgood
  rw [← mask_view S, rd.state, mask_layout _ stage L (layout i) _ rd.layout.1]
  simpa only [heq, maskCheck] using hgood

end FlashVerify.Lane.Prox.RecordFoldShape
