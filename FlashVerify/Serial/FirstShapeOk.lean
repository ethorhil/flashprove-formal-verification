import FlashVerify.Serial.ValueLaw
import FlashVerify.Lane.Prox.K12SourceTransfer

/-!
# The first chain's `ShapeOk`, and the 353/354 cut's form obligation from `InvF`

Front 4.4, `FirstRelW` instantiation (register row "`FirstRelW` instantiation", brief
`docs/lanes/firstrelw-inst-brief.md`). `InvF ShapeOk RowsValid` (`Serial/ValueLaw.lean`) leaves
`ShapeOk` a parameter. This file fixes it and proves that it pays Prox's `CutFormObligation`
(`Lane/Prox/K12SourceTransfer.lean`) at any state satisfying `InvF`.

* **`ShapeOk s p c`** reads the stored MAIN form at `p` in `s.st` (its oracle and its `c`):
  at an open row (`.open g r m`) the form fits its table, `c.fits (s.st.tableBits oracle .main)`;
  at a sample row (`.sample o r m`) it fits AND is plain (`PlainForm c`); at the 14 frame paths
  nothing (`True`). `formAt` drops `MainForm.oracle`, so the oracle is read from `s.st` at `p`
  (`stMainAt`); `ShapeOk` does not read its `c` argument, which `formAt s p` determines.
* **The width is computed from the state** (`s.st.tableBits`), never fixed as a parameter, so no
  per-proof or per-commitment value enters a circuit family through it (circuit-family rule).
* **`cutFormObligation_of_invF`**: `InvF ShapeOk RowsValid s → CutFormObligation s.st`, for any
  `RowsValid`.

**Why this can be an invariant** (READ upstream, not proved here): every group-row write goes
through `addRowP` (`Johnson/Desc/First/Base/Ground.lean:215`), whose clause checks
`Own.formFits f.c (S.tableBits f.oracle .main)` (`:208-210`); the only sample-row writer `admitP`
(`:160`) stores `formMade` rows (`Own/Send.lean:72-84`), which have no forms. **Not proved yet:
the start state and the preservation by each first-chain block.**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes
open VerifiableInference.Desc.First (S)
open FlashVerify.Serial (FPos formAt stFormAt rowFormAt)
open FlashVerify.Serial.ValueLaw (InvF)
open FlashVerify.Lane.Prox.K12Shape (CutFormObligation)

/-- The stored main form (oracle and coefficients) `m` of row `r`. -/
def rowMainAt (rs : Array Row) (r m : Nat) : Option MainForm :=
  rs[r]?.bind fun x => x.forms[m]?

/-- A Statement's stored main forms at paths 1–2; `none` at the frame paths. -/
def stMainAt (st : Statement) : FPos → Option MainForm
  | .sample o r m => (st.oracles[o]?).bind fun x => rowMainAt x.sampleRows r m
  | .open g r m => (st.groups[g]?).bind fun x => rowMainAt x.rows r m
  | _ => none

/-- What a stored main form owes at its position: its oracle is there and it `fits` its table at
an open row; the same and `PlainForm` at a sample row; nothing elsewhere. The oracle conjunct is
what keeps `fits` true when later steps append oracles (`tableBits` of an absent oracle is 0 and
would change); `addRow`'s `placeFits` supplies it (`FirstShapeKeep.oracle_of_placeFits`). -/
def MainOk (st : Statement) : FPos → MainForm → Prop
  | .sample _ _ _, f => (st.oracles[f.oracle]?).isSome = true ∧
      f.c.fits (st.tableBits f.oracle .main) = true ∧ OnBytes.Slice.PlainForm f.c
  | .open _ _ _, f => (st.oracles[f.oracle]?).isSome = true ∧
      f.c.fits (st.tableBits f.oracle .main) = true
  | _, _ => True

/-- **The first chain's `ShapeOk`**: the stored main form at `p` owes `MainOk`.

**Deliberate scope (Lead 3, 15 Nov 2026): frame-path forms are NOT covered.** At the 14 frame paths
(`rowsC`, `rowsKept`, `finRowC`, `finRowKept`) this is `True`. r2's `ShapeOkAll`
(`docs/lane-notes/value-law-r2.md`) would put `FormOk` on all 16 paths; no consumer needs the frame
forms as of 15 Nov (the only named one, `CutFormObligation` at the 353/354 edge, reads open and
sample rows of `st`). A later consumer that needs frame forms must add them here and pay their
preservation (`ReqFrame.close`, batching), not assume coverage. -/
def ShapeOk (s : S) (p : FPos) (_c : Form) : Prop :=
  ∀ f, stMainAt s.st p = some f → MainOk s.st p f

/-- A stored form is the `c` of the stored main form at the same position. -/
theorem stFormAt_eq (st : Statement) (p : FPos) : stFormAt st p = (stMainAt st p).map (·.c) := by
  cases p with
  | sample o r m =>
    simp only [stFormAt, stMainAt, rowFormAt, rowMainAt]
    cases st.oracles[o]? <;> simp
  | «open» g r m =>
    simp only [stFormAt, stMainAt, rowFormAt, rowMainAt]
    cases st.groups[g]? <;> simp
  | rowsC _ => rfl
  | rowsKept _ _ => rfl
  | finRowC => rfl
  | finRowKept _ => rfl

/-- Under `InvF`, every stored main form owes `MainOk`. -/
theorem mainOk_of_invF {RowsValid : S → Prop} {s : S} (h : InvF ShapeOk RowsValid s)
    (p : FPos) (f : MainForm) (hf : stMainAt s.st p = some f) : MainOk s.st p f := by
  cases p with
  | sample o r m =>
    have hc : formAt s (.sample o r m) = some f.c := by
      simp only [formAt]
      rw [stFormAt_eq, hf]; rfl
    exact h.2.1 _ _ hc f hf
  | «open» g r m =>
    have hc : formAt s (.open g r m) = some f.c := by
      simp only [formAt]
      rw [stFormAt_eq, hf]; rfl
    exact h.2.1 _ _ hc f hf
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

/-- An element of an array's list is at some index. -/
theorem exists_getElem?_of_mem_toList {α : Type} {xs : Array α} {a : α} (h : a ∈ xs.toList) :
    ∃ i : Nat, xs[i]? = some a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact ⟨i, by rw [← Array.getElem?_toList]; exact hi⟩

/-- **The 353/354 cut's form obligation from `InvF`** (any `RowsValid`). -/
theorem cutFormObligation_of_invF {RowsValid : S → Prop} {s : S}
    (h : InvF ShapeOk RowsValid s) : CutFormObligation s.st := by
  refine ⟨?_, ?_⟩
  · intro g G hG row hrow f hf
    obtain ⟨ri, hri⟩ := exists_getElem?_of_mem_toList hrow
    obtain ⟨mi, hmi⟩ := exists_getElem?_of_mem_toList hf
    have hm : stMainAt s.st (.open g ri mi) = some f := by
      simp only [stMainAt, rowMainAt, hG, Option.bind_some, hri, hmi]
    exact (mainOk_of_invF h _ f hm).2
  · intro o x hx row hrow f hf
    obtain ⟨ri, hri⟩ := exists_getElem?_of_mem_toList hrow
    obtain ⟨mi, hmi⟩ := exists_getElem?_of_mem_toList hf
    have hm : stMainAt s.st (.sample o ri mi) = some f := by
      simp only [stMainAt, rowMainAt, hx, Option.bind_some, hri, hmi]
    exact (mainOk_of_invF h _ f hm).2

/-- **The `ShapeOk` part of `InvF` is a statement about `s.st` alone**: `StOk s.st` gives it, so
a step that changes `st` only through the ground functions keeps it by `StOk` lemmas. -/
def StOk (st : Statement) : Prop := ∀ p f, stMainAt st p = some f → MainOk st p f

theorem shapeOkAll_of_stOk {s : S} (h : StOk s.st) : ∀ p c, formAt s p = some c → ShapeOk s p c :=
  fun p _ _ f hf => h p f hf

theorem stOk_of_invF {RowsValid : S → Prop} {s : S} (h : InvF ShapeOk RowsValid s) : StOk s.st :=
  mainOk_of_invF h

end FlashVerify.Serial.FirstShapeOk
