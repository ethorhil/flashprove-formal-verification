import FlashVerify.Lane.Prox.RecordFrontRowView
import FlashVerify.Lane.Prox.RecordFrontCompose
import FlashVerify.Lane.Prox.RecordFrontRowCircuit

namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev RowSelection (w : FrontSize) := ProvablePair field (ProvablePair field (fields w.groups))

def rowSelectionOf {w : FrontSize} {K : Type} (x : FrontCells w K) : RowSelection w K :=
  (x.group, (x.groupCount, x.groups.map (·.rowCount)))

def rowInputOf {w : FrontSize} {K : Type} (codes : OnBytes.Codes) (lift : F P → K)
    (x : FrontCells w K) (j : Fin w.groups) (k : Fin w.rows) :
    RowInput (rowContextSize w codes) w.row K :=
  (rowContextOf codes lift x, x.groups[j].rows[k])

abbrev RowMatrix (w : FrontSize) (codes : OnBytes.Codes) :=
  ProvableVector (ProvableVector (RowInput (rowContextSize w codes) w.row) w.rows) w.groups

abbrev FullInput (w : FrontSize) (codes : OnBytes.Codes) :=
  ProvablePair (FrontInput w) (ProvablePair (RowSelection w) (RowMatrix w codes))

/-- Fixed data projection. The front and every row context/payload are all
projected from the same carried cells; there are no independent verdicts. -/
def fullInputOf {w : FrontSize} (codes : OnBytes.Codes) (x : FrontCells w (F P)) :
    FullInput w codes (F P) :=
  (frontInputOf x, (rowSelectionOf x,
    Vector.ofFn fun j => Vector.ofFn fun k => rowInputOf codes id x j k))

/-- Public, fixed row schedule. The selection lock below prevents any carried
active row from falling outside this list, including the zero-row case. -/
def activeRows {w : FrontSize} (layout : FrontCells w (F P)) : List (Fin w.groups × Fin w.rows) :=
  ((List.finRange w.groups).product (List.finRange w.rows)).filter fun z =>
    decide (z.1.val = layout.group.val ∧ z.1.val < layout.groupCount.val ∧
      z.2.val < layout.groups[z.1].rowCount.val)

theorem mem_activeRows {w : FrontSize} (layout : FrontCells w (F P))
    (j : Fin w.groups) (k : Fin w.rows) :
    (j, k) ∈ activeRows layout ↔ j.val = layout.group.val ∧ j.val < layout.groupCount.val ∧
      k.val < layout.groups[j].rowCount.val := by
  simp [activeRows]

def rowCheck {w : FrontSize} (codes : OnBytes.Codes) (bounds : FrontBounds w codes)
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P))
    (j : Fin w.groups) (k : Fin w.rows) : Checked (RowMatrix w codes) :=
  indexAt j (indexAt k
    ⟨frontRow codes bounds capacity (rowInputOf codes id layout j k),
      fun _ _ => trivial⟩)

def rowChecks {w : FrontSize} (codes : OnBytes.Codes) (bounds : FrontBounds w codes)
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P)) : Checked (RowMatrix w codes) :=
  sequence ((activeRows layout).map fun z => rowCheck codes bounds capacity layout z.1 z.2)

def selectionCheck {w : FrontSize} (layout : FrontCells w (F P)) : Checked (RowSelection w) :=
  ⟨lock (rowSelectionOf layout), fun _ _ => trivial⟩

def headerCheck (w : FrontSize) (p : P12) (codes : OnBytes.Codes) (bounds : FrontBounds w codes) :
    Checked (FrontInput w) :=
  ⟨(frontCircuit w p codes bounds).isGeneralFormalCircuit, fun _ _ => trivial⟩

/-- The complete front includes the nineteen-clause check, the checked fixed
row schedule, and the row checker for every open row in that schedule.
GeneralRowSize selects rowLGeneralCircuit, without locking row geometry. -/
def fullFront (w : FrontSize) (p : P12) (codes : OnBytes.Codes) (bounds : FrontBounds w codes)
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P)) : Checked (FullInput w codes) :=
  both (left (headerCheck w p codes bounds))
    (right (both (left (selectionCheck layout)) (right (rowChecks codes bounds capacity layout))))

theorem rows_of_fullFront {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row) (codeBounds : RowCodeBounds codes)
    (layout : FrontCells w (F P)) (frame : T12) (x : FrontCells w (F P)) (d : ProverData (F P))
    (h : (fullFront w p codes bounds capacity layout).circuit.Spec (fullInputOf codes x) () d) :
    RowLOk codes frame x := by
  obtain ⟨_, hs, hr⟩ := h
  change rowSelectionOf x = rowSelectionOf layout at hs
  have hgroup : x.group = layout.group := congrArg Prod.fst hs
  have hcount : x.groupCount = layout.groupCount := congrArg (fun z => z.2.1) hs
  have hrows : x.groups.map (·.rowCount) = layout.groups.map (·.rowCount) :=
    congrArg (fun z => z.2.2) hs
  intro j hj hjc k hkc
  have hjr : x.groups[j].rowCount = layout.groups[j].rowCount := by
    simpa using congrArg (fun v => v[j]) hrows
  simp only [Fin.getElem_fin] at hjr
  have hactive : (j, k) ∈ activeRows layout :=
    (mem_activeRows layout j k).mpr ⟨by simpa [hgroup] using hj,
      by simpa [hcount] using hjc, by simpa only [Fin.getElem_fin, hjr] using hkc⟩
  let matrix : RowMatrix w codes (F P) := (fullInputOf codes x).2.2
  have each := (sequence_spec _ matrix d).mp hr
    (rowCheck codes bounds capacity layout j k) (List.mem_map.mpr ⟨(j, k), hactive, rfl⟩)
  simp only [rowCheck, indexAt, project, fullInputOf, Vector.getElem_ofFn,
    Fin.getElem_fin, matrix] at each
  change Ground.ok (Ground.rowL (rowStatementAbs (rowContextOf codes id x)) x.group.val
    (rowAbs x.groups[j].rows[k])) = true at each
  rw [rowContextOf_abs codes bounds codeBounds frame x, rowView_rowL] at each
  exact each

theorem guarded_front_of_fullFront {w : FrontSize} (p : P12) (codes : OnBytes.Codes)
    (bounds : FrontBounds w codes) (capacity : RowCapacity w.row) (codeBounds : RowCodeBounds codes)
    (layout : FrontCells w (F P)) (frame : T12) (x : FrontCells w (F P)) (d : ProverData (F P))
    (h : (fullFront w p codes bounds capacity layout).circuit.Spec (fullInputOf codes x) () d)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    (guardedProximityTestParts.front p).planOk = true ∧
      (guardedProximityTestParts.front p).decide (frontAbs codes frame x) rs gs =
        .ok (frontAbs codes frame x) :=
  guarded_front_of_spec p codes frame x h.1
    (rows_of_fullFront p codes bounds capacity codeBounds layout frame x d h) rs gs

end FlashVerify.Lane.Prox.RecordFront
