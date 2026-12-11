import FlashVerify.Lane.Batch.K9Carry
import FlashVerify.Lane.Batch.K9DrawChecks
import FlashVerify.Lane.Batch.K9GuardRows

/-!
# K9's authenticated source readers

Each reader carries its scalar view beside a log of the **whole source state** (`other := id`).
`sourceRel` refines K9Carry with that authenticated view. `readC` wires the view cells to the
guard row, allocating no witnesses; its Spec is equality to those cells, not a successful guard.
The five `*_read` theorems derive the old source ties from the relation and this Spec.

This is the K13Statement reader-state pattern. Its extra full-state log is a read-only source
handle, not K9Carry's unchanged rest handle, and cannot be copied across updates. The producer
must establish `sourceRel` (or open the full-source log with the log reader); appending
uninterpreted cells to an old cut does not establish this relation. Entry/run addresses are
fixed layout parameters for the actual claim; no witness-chosen address is trusted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9SourceViews

open FlashVerify.Contract FlashVerify.Serial
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)
open OnBytes.Model
open K9DrawChecks K9GuardRows

def readerParting {V : Type} (view : S → V) : Parting S V S where
  get := view
  other := id
  inj _ _ _ h := h

def readerState {V : Type} (Core : TypeMap) [ProvableType Core]
    (decode : Core (F P) → V) (view : S → V) :=
  wholeLogState Core decode (readerParting view)

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)

/-- The old full-state/draw view and the concrete authenticated source view. -/
def sourceRel {V : Type} (Core : TypeMap) [ProvableType Core]
    (decode : Core (F P) → V) (view : S → V) : StateRelR S where
  Cells := ProvablePair (K9Carry.rel CC absCore).Cells (readerState Core decode view).Cells
  Rel x s := (K9Carry.rel CC absCore).Rel x.1 s ∧
    (readerState Core decode view).rel.Rel x.2 s
  unique x s t hs ht := (K9Carry.rel CC absCore).unique x.1 s t hs.1 ht.1

def readMain (Core : TypeMap) [ProvableType Core]
    (x : Var (ProvablePair (K9Carry.Cells CC absCore) (ProvablePair Core RestCut)) (F P)) :
    Circuit (F P) (Var Core (F P)) := pure x.2.1

instance readElaborated (Core : TypeMap) [ProvableType Core] :
    ElaboratedCircuit (F P)
      (ProvablePair (K9Carry.Cells CC absCore) (ProvablePair Core RestCut)) Core
      (readMain CC absCore Core) := by elaborate_circuit

theorem read_soundness (Core : TypeMap) [ProvableType Core] :
    GeneralFormalCircuit.Soundness (F P) (readMain CC absCore Core)
      (fun _ _ => True) (fun x o _ => o = x.2.1) := by
  circuit_proof_start [readMain]
  exact congrArg (fun z : ProvablePair (K9Carry.Cells CC absCore)
    (ProvablePair Core RestCut) (F P) => z.2.1) h_input

theorem read_completeness (Core : TypeMap) [ProvableType Core] :
    GeneralFormalCircuit.Completeness (F P) (readMain CC absCore Core)
      (fun _ _ _ => True) (fun x o _ => o = x.2.1) := by
  circuit_proof_start [readMain]
  exact congrArg (fun z : ProvablePair (K9Carry.Cells CC absCore)
    (ProvablePair Core RestCut) (F P) => z.2.1) h_input

def readC (Core : TypeMap) [ProvableType Core] :
    GeneralFormalCircuit (F P)
      (ProvablePair (K9Carry.Cells CC absCore) (ProvablePair Core RestCut)) Core where
  main := readMain CC absCore Core
  elaborated := readElaborated CC absCore Core
  Spec x o _ := o = x.2.1
  ProverAssumptions _ _ _ := True
  ProverSpec x o _ := o = x.2.1
  soundness := read_soundness CC absCore Core
  completeness := read_completeness CC absCore Core

theorem read_length (Core : TypeMap) [ProvableType Core]
    (x : Var (ProvablePair (K9Carry.Cells CC absCore) (ProvablePair Core RestCut)) (F P)) :
    (readC CC absCore Core).localLength x = 0 := rfl

theorem source_size {V : Type} (Core : TypeMap) [ProvableType Core]
    (decode : Core (F P) → V) (view : S → V) :
    ProvableType.size (sourceRel CC absCore Core decode view).Cells =
      ProvableType.size CC + 56 + ProvableType.size Core := by
  change ProvableType.size CC + 20 + 16 + (ProvableType.size Core + 20) = _
  omega

theorem binding {V : Type} {Core : TypeMap} [ProvableType Core]
    {decode : Core (F P) → V} {view : S → V}
    {x : (sourceRel CC absCore Core decode view).Cells (F P)} {s : S}
    {o : Core (F P)} {d : ProverData (F P)}
    (hr : (sourceRel CC absCore Core decode view).Rel x s)
    (hs : (readC CC absCore Core).Spec x o d) : decode o = view s := by
  rw [show o = x.2.1 from hs]
  exact wholeRel_core Core decode (readerParting view) hr.2

/-! Moment reader: `actual`, `expected` (two cells), exact natural counts. -/

def momentAbs (x : MomentCells (F P)) : Option (Nat × Nat) :=
  some (x.actual.val, x.expected.val)

def momentView (s : S) : Option (Nat × Nat) :=
  (atS.get? s).map fun p => (p.L.moments, p.L.check.momentsOf p.L.link)

abbrev momentRel := sourceRel CC absCore MomentCells momentAbs momentView

theorem moment_read {x : (momentRel CC absCore).Cells (F P)} {s : S}
    {p : K9Seq.Part} {o : MomentCells (F P)} {d : ProverData (F P)}
    (hr : (momentRel CC absCore).Rel x s) (hp : atS.get? s = some p)
    (hs : (readC CC absCore MomentCells).Spec x o d) :
    MomentTie o p.L ∨ HashCollision := by
  left
  have h := binding CC absCore hr hs
  simpa only [momentAbs, momentView, hp, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, MomentTie] using h

/-! Ledger reader: `n` triples, in exact tree/row/column, slot, constant order. The
word decoding is exact (`eOf`), so a noncanonical source word cannot hide modulo P. -/

def ledgerAbs {n : Nat} (x : Vector (E3.Ext (F P)) n) : Option (List OnBytes.E) :=
  some (x.toList.map K9Batch.eOf)

def ledgerView (s : S) : Option (List OnBytes.E) :=
  (atS.get? s).map fun p => ledgerWords p.F

abbrev ledgerRel (n : Nat) :=
  sourceRel CC absCore (ProvableVector E3.Ext n) ledgerAbs ledgerView

theorem ledger_read {n : Nat} {x : (ledgerRel CC absCore n).Cells (F P)} {s : S}
    {p : K9Seq.Part} {o : Vector (E3.Ext (F P)) n} {d : ProverData (F P)}
    (hr : (ledgerRel CC absCore n).Rel x s) (hp : atS.get? s = some p)
    (hs : (readC CC absCore (ProvableVector E3.Ext n)).Spec x o d) :
    LedgerTie o p.F ∨ HashCollision := by
  left
  have h := binding CC absCore hr hs
  simpa only [ledgerAbs, ledgerView, hp, Option.map_some, Option.some.injEq,
    LedgerTie] using h

/-! Next reader: the six cells are shut, drawn, number, plan, marks, marked. The
mark is read at the same fork's actual `nClaim`, with upstream's default `true`. -/

abbrev NextView := F P × F P × Nat × Nat × Nat × F P

def nextAbs (x : NextCells (F P)) : Option NextView :=
  some (x.shut, x.drawn, x.number.val, x.plan.val, x.marks.val, x.marked)

def nextView (s : S) : Option NextView := (atS.get? s).map fun p =>
  (K9Batch.bitOf p.F.doorShutF, K9Batch.bitOf p.F.thetaDrawnF, p.F.nClaim,
   p.F.planClaimsF, p.F.kapMapF.size, K9Batch.bitOf (p.F.kapMapF.getD p.F.nClaim true))

abbrev nextRel := sourceRel CC absCore NextCells nextAbs nextView

theorem next_read {x : (nextRel CC absCore).Cells (F P)} {s : S}
    {p : K9Seq.Part} {o : NextCells (F P)} {d : ProverData (F P)}
    (hr : (nextRel CC absCore).Rel x s) (hp : atS.get? s = some p)
    (hs : (readC CC absCore NextCells).Spec x o d) : NextTie o p.F ∨ HashCollision := by
  left
  have h := binding CC absCore hr hs
  simpa only [nextAbs, nextView, hp, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, NextTie] using h

/-! Entry reader: presence, absolute idx, row L0 and row width (four cells), at
the fixed claim address `(a.tree,a.row)`. Missing rows have presence zero. -/

abbrev EntryView := F P × Nat × Nat × Nat

def entryAbs (x : EntryCells (F P)) : Option EntryView :=
  some (x.present, x.idx.val, x.l0.val, x.width.val)

def entryView (a : Ent) (s : S) : Option EntryView := (atS.get? s).map fun p =>
  match K9Sums.rowOf p.F.trees a.tree a.row with
  | none => (0, a.idx, 0, 0)
  | some r => (1, a.idx, r.L0, r.L.size)

abbrev entryRel (a : Ent) := sourceRel CC absCore EntryCells entryAbs (entryView a)

theorem entry_read {a : Ent} {x : (entryRel CC absCore a).Cells (F P)} {s : S}
    {p : K9Seq.Part} {o : EntryCells (F P)} {d : ProverData (F P)}
    (hr : (entryRel CC absCore a).Rel x s) (hp : atS.get? s = some p)
    (hs : (readC CC absCore EntryCells).Spec x o d) :
    EntryTie o p.F.trees a ∨ HashCollision := by
  left
  have h := binding CC absCore hr hs
  simp only [entryAbs, entryView, hp, Option.map_some, Option.some.injEq] at h
  unfold EntryTie
  cases he : K9Sums.rowOf p.F.trees a.tree a.row with
  | none => simp only [he, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1⟩
  | some r => simp only [he, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩

/-! Run reader: presence, w0, wSize, n, first, L0, width (seven cells), at the
fixed claim run's tree/row. The vector size comes from the same run as its offset/count. -/

abbrev RunView := F P × Nat × Nat × Nat × Nat × Nat × Nat

def runAbs (x : RunCells (F P)) : Option RunView :=
  some (x.present, x.w0.val, x.wSize.val, x.n.val, x.first.val, x.l0.val, x.width.val)

def runView (a : Run2) (s : S) : Option RunView := (atS.get? s).map fun p =>
  match K9Sums.rowOf p.F.trees a.tree a.row with
  | none => (0, a.w0, a.w.size, a.n, a.first, 0, 0)
  | some r => (1, a.w0, a.w.size, a.n, a.first, r.L0, r.L.size)

abbrev runRel (a : Run2) := sourceRel CC absCore RunCells runAbs (runView a)

theorem run_read {a : Run2} {x : (runRel CC absCore a).Cells (F P)} {s : S}
    {p : K9Seq.Part} {o : RunCells (F P)} {d : ProverData (F P)}
    (hr : (runRel CC absCore a).Rel x s) (hp : atS.get? s = some p)
    (hs : (readC CC absCore RunCells).Spec x o d) :
    RunTie o p.F.trees a ∨ HashCollision := by
  left
  have h := binding CC absCore hr hs
  simp only [runAbs, runView, hp, Option.map_some, Option.some.injEq] at h
  unfold RunTie
  cases he : K9Sums.rowOf p.F.trees a.tree a.row with
  | none => simp only [he, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.1⟩
  | some r => simp only [he, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.1, h.2.2.2.2.2⟩

end FlashVerify.Lane.Batch.K9SourceViews
