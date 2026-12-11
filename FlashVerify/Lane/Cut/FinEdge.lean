import FlashVerify.Serial.Erase
import Johnson.Desc.K12.AtFinish
import FlashVerify.Lane.Prox.RecordFrontRowCircuit
import FlashVerify.Lane.Prox.RecordRowFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The 353/354 export cut (place «F:1» → K12's `enterFinish`)

Route (lead's ruling, 14 Nov): anchor on the chain block edge, as for 339/340. The live relation
at the edge is `ErasedEq` (`Serial/Erase.lean`), the cut relation `FirstRelW`
(`Serial/ValueLawRel.lean`).

**What `ErasedEq` already carries exactly, so 354 checks it itself (class (a)).** `enterFinish`
(upstream `Johnson/Desc/K12/AtFinish.lean:35-41`) reads `here` (`.fin o`: `o.fr.group`, `o.mask`),
`rowsOwed` (via `S.noneWaits`), `failed`, `st`, `book`, `roots`. Every one of these except `st` is
exact under `ErasedEq` (`eraseForms` touches only `st`, `check` and `here`, and `eraseHere .fin`
only `fr.rows`' forms and `row`'s forms), and `st` is exact up to `stErase`
(`enterFinish_erased`). `enterFinish`'s three refusals are tests the verifier PERFORMS at 354, so
the 354 chunk performs them on its own record (class (a)); they are not part of the export.

**What `ErasedEq` does NOT carry, and so the export carries explicitly: the row forms of the group
under test.** K12 asks `Ground.rowL t.st t.g row` of every row of group `t.g = o.fr.group`
(upstream `Johnson/Desc/K12/SeatLaws.lean:132-133,158-159`), and `rowL`'s forms clause reads each
form's `c` (`Own.formFits f.c …`, `Johnson/Desc/First/Base/Ground.lean:191-213`). `stErase` blanks
exactly those `c`s: across the edge the group's rows agree only after `rowErase`
(`finRows_erased`). So:

* **`FinExport s rows`**: the group under test's rows at the edge record `s` are `rows`, forms
  included. Class (b), owner Encoding (place 353's chunk at its exit: the front pushes the group
  with no rows, `finishFrontQ`; the switch appends `swRows` to it). Its producer is the F:1 chunk
  instance (not built); this statement is what that instance must export.
* **`seatRows_of_export`**: the export at `s`, `enterFinish s = .ok t`, and for each exported row a
  run of Prox's row circuit `frontRowChecked` (class (a), premise-free: `Assumptions` defaults to
  `True`, `frontRowChecked_assumptions`) whose row cells represent that row exactly and whose
  context cells read the 354 chunk's own record `s'` (`ErasedEq s s'`), give K12's seat premise:
  `∃ G, t.st.groups[t.g]? = some G ∧ ∀ row ∈ G.rows.toList, Ground.ok (Ground.rowL t.st t.g row)`.
  The context crosses exactly (`rowStatementFrame_stErase`); only the row tie needs the export.

Also: `enterFinish_erased` (the K12 entry across the edge: `st` up to `stErase`, all else exact)
and `codes_stErase` (so `codes.lengthsOk` crosses; Prox's `PROX6-ERASE-ENTRY.md`).
-/

namespace FlashVerify.Lane.Cut.FinEdge

open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc
open FlashVerify.Serial
open FlashVerify.E3 FlashVerify.Lane.Prox.PartState FlashVerify.Lane.Prox.Record
  FlashVerify.Lane.Prox.RecordFront

/-! ## 1. The rows of the group under test -/

/-- **The group under test's open rows, forms included**, at a record standing at the finish:
the rows of group `o.fr.group` (the group `enterFinish` hands K12 as `g`). -/
def finRows (s : S) : Option (Array OnBytes.Row) :=
  match s.here with
  | .fin o => (s.st.groups[o.fr.group]?).map (·.rows)
  | _ => none

/-- **The 353/354 export**: at the edge record `s`, the group under test's rows are `rows`,
forms included. Class (b), owner Encoding (place 353's chunk at its exit). -/
def FinExport (s : S) (rows : Array OnBytes.Row) : Prop := finRows s = some rows

/-! ## 2. What `ErasedEq` carries at the finish -/

theorem here_of_erased {s s' : S} (h : ErasedEq s s') : eraseHere s.here = eraseHere s'.here := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.here h'
  exact e

theorem st_of_erased {s s' : S} (h : ErasedEq s s') : stErase s.st = stErase s'.st := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.st h'
  exact e

theorem book_of_erased {s s' : S} (h : ErasedEq s s') : s.book = s'.book := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.book h'
  exact e

theorem roots_of_erased {s s' : S} (h : ErasedEq s s') : s.roots = s'.roots := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.roots h'
  exact e

theorem rowsOwed_of_erased {s s' : S} (h : ErasedEq s s') : s.rowsOwed = s'.rowsOwed := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.rowsOwed h'
  exact e

theorem failed_of_erased {s s' : S} (h : ErasedEq s s') : s.failed = s'.failed := by
  have h' : eraseForms s = eraseForms s' := h
  have e := congrArg S.failed h'
  exact e

theorem noneWaits_of_erased {s s' : S} (h : ErasedEq s s') : s.noneWaits = s'.noneWaits := by
  unfold S.noneWaits
  rw [rowsOwed_of_erased h]

/-- **The finish's own part across the edge**: the partner stands at the finish too, and every
field `enterFinish` reads (`fr.group`, `mask`) is exact, as are `G`, `sw`, `answers`, `stages`,
`L`, `st`; only `fr.rows`' forms and `row`'s forms are erased. -/
theorem fin_of_erased {s s' : S} (h : ErasedEq s s')
    {o : VerifiableInference.Desc.First.FinOwn} (ho : s.here = .fin o) :
    ∃ o' : VerifiableInference.Desc.First.FinOwn, s'.here = .fin o' ∧
      o'.fr.group = o.fr.group ∧ o'.mask = o.mask ∧ o'.G = o.G ∧ o'.sw = o.sw ∧
      o'.answers = o.answers ∧ o'.stages = o.stages ∧ o'.L = o.L ∧ o'.st = o.st ∧
      eraseFrame o'.fr = eraseFrame o.fr := by
  have hh := here_of_erased h
  rw [ho] at hh
  cases hs' : s'.here with
  | fin o' =>
    rw [hs'] at hh
    simp only [eraseHere, VerifiableInference.Desc.First.Here.fin.injEq] at hh
    refine ⟨o', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun a : VerifiableInference.Desc.First.FinOwn => a.fr.group) hh
      exact this.symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.mask hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.G hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.sw hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.answers hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.stages hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.L hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.st hh).symm
    · exact (congrArg VerifiableInference.Desc.First.FinOwn.fr hh).symm
  | _ => rw [hs'] at hh; simp [eraseHere] at hh

/-- The Statement's codes are untouched by `stErase` (so `codes.lengthsOk` crosses the edge). -/
theorem codes_stErase (st : OnBytes.Statement) : (stErase st).codes = st.codes := rfl

/-- A group of the erased Statement is the erased group. -/
theorem groups_stErase (st : OnBytes.Statement) (g : Nat) :
    (stErase st).groups[g]? = (st.groups[g]?).map groupErase := by
  simp only [stErase, Array.getElem?_map]

/-- **Why the rows must be exported**: across the edge, the group under test's rows agree only
after erasing their forms. -/
theorem finRows_erased {s s' : S} (h : ErasedEq s s') {rows : Array OnBytes.Row}
    (hr : finRows s = some rows) :
    ∃ rows', finRows s' = some rows' ∧ rows'.map rowErase = rows.map rowErase := by
  unfold finRows at hr ⊢
  cases ho : s.here with
  | fin o =>
    simp only [ho] at hr
    obtain ⟨o', ho', hg, -⟩ := fin_of_erased h ho
    simp only [ho', hg]
    have hst := st_of_erased h
    have e1 := groups_stErase s.st o.fr.group
    have e2 := groups_stErase s'.st o.fr.group
    rw [hst, e2] at e1
    cases hG : s.st.groups[o.fr.group]? with
    | none => rw [hG] at hr; simp at hr
    | some G =>
      rw [hG] at hr e1
      simp only [Option.map_some, Option.some.injEq] at hr
      cases hG' : s'.st.groups[o.fr.group]? with
      | none => rw [hG'] at e1; simp at e1
      | some G' =>
        rw [hG'] at e1
        simp only [Option.map_some, Option.some.injEq] at e1
        refine ⟨G'.rows, rfl, ?_⟩
        have := congrArg OnBytes.Group.rows e1
        simp only [groupErase] at this
        rw [this, hr]
  | _ => simp [ho] at hr

/-! ## 3. The K12 entry across the edge -/

/-- `enterFinish` on success: the record stands at the finish and `t` is read off it. -/
theorem enterFinish_ok_iff {s : S} {t : VerifiableInference.Desc.K12.T12} :
    VerifiableInference.Desc.K12.enterFinish s = .ok t ↔
      ∃ o, s.here = .fin o ∧ s.noneWaits = true ∧ s.failed.isNone = true ∧
        t = { st := s.st, book := s.book, roots := s.roots, g := o.fr.group, pass := .nothing,
              mask := o.mask } := by
  unfold VerifiableInference.Desc.K12.enterFinish
  cases ho : s.here with
  | fin o =>
    simp only [VerifiableInference.Desc.need]
    by_cases h1 : s.noneWaits = true <;> by_cases h2 : s.failed.isNone = true <;>
      (simp [h1, h2, bind, Except.bind, pure, Except.pure] <;> exact eq_comm)
  | _ => simp

/-- **`enterFinish_erased`**: across the edge the K12 entry succeeds on the partner too, with the
same `book`, `roots`, `g`, `pass` and `mask`, and the Statement up to `stErase`. -/
theorem enterFinish_erased {s s' : S} (h : ErasedEq s s') {t : VerifiableInference.Desc.K12.T12}
    (ht : VerifiableInference.Desc.K12.enterFinish s = .ok t) :
    ∃ t' : VerifiableInference.Desc.K12.T12,
      VerifiableInference.Desc.K12.enterFinish s' = .ok t' ∧ stErase t'.st = stErase t.st ∧
        t'.book = t.book ∧ t'.roots = t.roots ∧ t'.g = t.g ∧ t'.pass = t.pass ∧
        t'.mask = t.mask := by
  obtain ⟨o, ho, hw, hf, rfl⟩ := enterFinish_ok_iff.mp ht
  obtain ⟨o', ho', hg, hm, -⟩ := fin_of_erased h ho
  refine ⟨_, enterFinish_ok_iff.mpr ⟨o', ho', ?_, ?_, rfl⟩, (st_of_erased h).symm,
    (book_of_erased h).symm, (roots_of_erased h).symm, hg, rfl, hm⟩
  · rw [← noneWaits_of_erased h]; exact hw
  · rw [← failed_of_erased h]; exact hf

/-- The export, read through the entry: K12's group under test has exactly the exported rows. -/
theorem enterFinish_rows {s : S} {rows : Array OnBytes.Row} (e : FinExport s rows)
    {t : VerifiableInference.Desc.K12.T12}
    (ht : VerifiableInference.Desc.K12.enterFinish s = .ok t) :
    (t.st.groups[t.g]?).map (·.rows) = some rows := by
  obtain ⟨o, ho, -, -, rfl⟩ := enterFinish_ok_iff.mp ht
  unfold FinExport finRows at e
  rw [ho] at e
  exact e

/-! ## 4. The row check, cited from the circuit -/

/-- The row circuit's statement context reads no form: it crosses the edge exactly. -/
theorem rowStatementFrame_stErase (st : OnBytes.Statement) :
    rowStatementFrame (stErase st) = rowStatementFrame st := by
  simp only [rowStatementFrame, stErase, Array.map_map]
  rfl

/-- **One run of Prox's row circuit on `row`** (`frontRowChecked`, `RecordFrontRowCircuit.lean`):
its Spec holds on input `i`, its context cells read the Statement `ctx` (through the row frame,
which reads no form), its group cell is `g`, and its row cells represent `row` exactly, forms
included (`rowAbs`; the target is framed out because `rowL` never reads it).
These three ties are class (a); whether they hold for the cells the 354 chunk actually holds is the
cell-binding design question (UNOWNED). Register row: "FrontChecked's ties at the 354 chunk", shared
with `FinEdgeSeat.FrontChecked`, the front circuit's equivalent. -/
def RowChecked {w : FrontSize} (codes : OnBytes.Codes) (bounds : FrontBounds w codes)
    (capacity : RowCapacity w.row) (layout : RowInput (rowContextSize w codes) w.row (F P))
    (ctx : OnBytes.Statement) (g : Nat) (row : OnBytes.Row) : Prop :=
  ∃ (i : RowInput (rowContextSize w codes) w.row (F P)) (data : ProverData (F P)),
    (frontRowChecked codes bounds capacity layout).Spec i () data ∧
    rowStatementFrame ctx = rowStatementFrame (rowStatementAbs i.1) ∧
    g = i.1.group.val ∧
    { row with target := OnBytes.zeroE } = rowAbs i.2

/-- A run of the circuit gives `rowL` at the Statement it reads (class (a), no premise). -/
theorem rowL_of_checked {w : FrontSize} {codes : OnBytes.Codes} {bounds : FrontBounds w codes}
    {capacity : RowCapacity w.row} {layout : RowInput (rowContextSize w codes) w.row (F P)}
    {ctx : OnBytes.Statement} {g : Nat} {row : OnBytes.Row}
    (h : RowChecked codes bounds capacity layout ctx g row) :
    Ground.ok (Ground.rowL ctx g row) = true := by
  obtain ⟨i, data, hs, hc, hg, hr⟩ := h
  exact rowL_of_read_view i ctx g row hc hg hr
    ((frontRowChecked_spec codes bounds capacity layout i data).mp hs)

/-- **`seatRows_of_export`: K12's seat premise at 354 from the export and the row circuit.**
`s` is the edge record (where `enterFinish s = .ok t`), `s'` the 354 chunk's own record behind the
same cut (`ErasedEq s s'`). For every exported row, a run of the row circuit whose context cells
read `s'.st` and whose row cells represent the row exactly gives, for the group under test,
`rowL t.st t.g row` on every row: upstream's `SeatLaws.lean:132-133` premise. -/
theorem seatRows_of_export {w : FrontSize} {codes : OnBytes.Codes} {bounds : FrontBounds w codes}
    {capacity : RowCapacity w.row} {layout : RowInput (rowContextSize w codes) w.row (F P)}
    {s s' : S} (hE : ErasedEq s s') {rows : Array OnBytes.Row} (e : FinExport s rows)
    {t : VerifiableInference.Desc.K12.T12}
    (ht : VerifiableInference.Desc.K12.enterFinish s = .ok t)
    (hrows : ∀ row ∈ rows.toList, RowChecked codes bounds capacity layout s'.st t.g row) :
    ∃ G : OnBytes.Group, t.st.groups[t.g]? = some G ∧
      ∀ row ∈ G.rows.toList, Ground.ok (Ground.rowL t.st t.g row) = true := by
  have hr := enterFinish_rows e ht
  have hst : t.st = s.st := by
    obtain ⟨o, -, -, -, rfl⟩ := enterFinish_ok_iff.mp ht
    rfl
  cases hG : t.st.groups[t.g]? with
  | none => rw [hG] at hr; simp at hr
  | some G =>
    rw [hG] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    refine ⟨G, rfl, fun row hrow => ?_⟩
    rw [hr] at hrow
    obtain ⟨i, data, hs, hc, hg, hrr⟩ := hrows row hrow
    have hc' : rowStatementFrame t.st = rowStatementFrame (rowStatementAbs i.1) := by
      rw [hst, ← rowStatementFrame_stErase s.st, st_of_erased hE, rowStatementFrame_stErase]
      exact hc
    exact rowL_of_checked ⟨i, data, hs, hc', hg, hrr⟩

end FlashVerify.Lane.Cut.FinEdge
