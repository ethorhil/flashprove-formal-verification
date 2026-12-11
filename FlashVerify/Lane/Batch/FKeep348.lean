import Johnson.Desc.First.TailClaims.SelfRows
import Johnson.Desc.First.Close.TailHead
import Johnson.Desc.First.Walk.Frame

/-!
# The F layout at place 348: `testsP` can change only `F.trees`

Batch's answer to Head's F-layout question for place 348 half B
(`docs/lanes/head/frame348-cuts.md`, "F layout (Batch)").

**The decision: no new layout. `Fork` stays as it is, and half B's writes go through the existing
upstream `HTailF2.onRow`.** The point of this file is that Head's condition — "half B's writes stay
confined to `F.trees[_].rows[_]`" — then stops being a *requirement on a layout we might choose* and
becomes a *theorem about the writer that already exists*.

## Why this is provable rather than stipulated (measured, upstream pin 9e2bdd8f)

The write chain into `F` at half B is a single path with no branches:

* `testsP` (`TailClaims/SelfRows.lean:29`) is `selfTestP` then `coefficientsP` then `rkSelfTestP`.
  `selfTestP` (`SelfTests.lean:74`) and `rkSelfTestP` (`SelfTests.lean:83`) both return
  `Except String Unit` — they are tests and produce no `Fork`. So the only `F` that leaves `testsP`
  is `coefficientsP`'s.
* `coefficientsP` (`Coefficients.lean:64`) is `.ok (coefBody tl g F)` on `tl.heard = some g`, and an
  error otherwise. One writer.
* `coefBody` (`Coefficients.lean:32`) assigns `F` nine times and **every one is
  `F := onRow F _ _ _`**; the only other binding is the initial `let mut F := F`. Checked by
  grepping every `F :=` in its body and subtracting the `onRow` ones: the remainder is the
  initialiser alone.
* `HTailF2.onRow` (`OnBytes/Model/Tail.lean:1186`) is
  `{ F with trees := F.trees.modify t fun X => { X with rows := X.rows.modify r f } }` —
  a structure update touching the `trees` field and nothing else.

So no step of half B can reach a non-`trees` field of `Fork`, and that is a fact about upstream's
definitions, not a constraint we are imposing.

## What it buys place 352, which is the reason Head asked

Place 352 reads the record through `countsHead` and `leftHead`
(`Close/TailHead.lean:47`, `:57`). Their inputs are:

| read | where it lives |
|---|---|
| `a.opened` | the record, not `F` |
| `a.F.nClaim = a.F.planClaimsF` | `Fork` scalars, **not** `trees` |
| `weightsOut a.F` (`Walk/Frame.lean:150` = `kapMapF.size == planClaimsF && kapMapF.all id`) | `Fork` scalars/arrays, **not** `trees` |
| `foldsOut a.tl` (`Walk/Frame.lean:154`) | `tl`, which `testsP` never writes at all |
| `leftHead` = `a.wo` | the record, not `F` |

**Not one of them is a `trees` field.** So all of 352's readings survive half B, and
"352 is not gated on 348 half B" is provable — which is exactly the implication Head wanted.
`F.nClaim` and `F.kapMapF` are also on half B's own "not read" list (`frame348-cuts.md`), so half B
neither reads nor writes them; this file proves the writing half.

## Status of each statement below — read this before relying on any of it

`OnlyTrees` and everything down to `weightsOut_eq` is proved here, and is about **one `onRow` step**
plus the algebra for chaining steps.

**`coefBody`/`testsP` themselves are NOT proved here.** Lifting the single-step lemma over
`coefBody` needs an invariant argument through its five `for` loops — two of which (`c.pieces`, and
`mu` over `NM`) are over run-time-length lists and so need genuine induction, not unfolding. That is
the remaining obligation and it is Batch's. **Until it is discharged, "half B changes only `trees`"
is established for the single writer and ARGUED, not proved, for the whole of `coefBody`** — the
argument being the write-chain audit above. I am not recording it as proved, and there is no `sorry`
standing in for it.
-/

-- `lake env lean` ignores the lakefile's `leanOptions` (docs/lean-pitfalls.md), so set them here.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.FKeep348

open OnBytes.Model (Fork HTree HRow)
open Johnson.Desc.First.Walk (weightsOut)

/-- `F'` differs from `F` at most in `trees`: putting `F`'s `trees` back into `F'` recovers `F`.

Stated this way on purpose rather than as a list of field equations: it is exhaustive by
construction, so a field added to `Fork` later is covered without touching this file. -/
def OnlyTrees (F F' : Fork) : Prop := { F' with trees := F.trees } = F

namespace OnlyTrees

theorem refl (F : Fork) : OnlyTrees F F := rfl

/-- The single write point. Every `F`-write in half B is one of these. -/
theorem onRow (F : Fork) (t r : Nat) (f : HRow → HRow) :
    OnlyTrees F (OnBytes.Model.HTailF2.onRow F t r f) := rfl

theorem trans {F G H : Fork} (h₁ : OnlyTrees F G) (h₂ : OnlyTrees G H) : OnlyTrees F H := by
  unfold OnlyTrees at h₁ h₂ ⊢
  cases F; cases G; cases H
  simp_all

/-- Chaining the step lemma over a `foldl`, which is the shape each of `coefBody`'s loops takes
once its `for` is unfolded. -/
theorem foldl {α : Type} (g : Fork → α → Fork)
    (hg : ∀ (F : Fork) (a : α), OnlyTrees F (g F a)) :
    ∀ (l : List α) (F : Fork), OnlyTrees F (l.foldl g F)
  | [], F => refl F
  | a :: as, F => trans (hg F a) (foldl g hg as (g F a))

/-! ### The fields place 352 reads -/

theorem nClaim_eq {F F' : Fork} (h : OnlyTrees F F') : F'.nClaim = F.nClaim :=
    by
  unfold OnlyTrees at h
  have h2 : ({ F' with trees := F.trees } : Fork).nClaim = F.nClaim :=
    congrArg Fork.nClaim h
  exact h2

theorem planClaimsF_eq {F F' : Fork} (h : OnlyTrees F F') : F'.planClaimsF = F.planClaimsF :=
    by
  unfold OnlyTrees at h
  have h2 : ({ F' with trees := F.trees } : Fork).planClaimsF = F.planClaimsF :=
    congrArg Fork.planClaimsF h
  exact h2

theorem kapMapF_eq {F F' : Fork} (h : OnlyTrees F F') : F'.kapMapF = F.kapMapF :=
    by
  unfold OnlyTrees at h
  have h2 : ({ F' with trees := F.trees } : Fork).kapMapF = F.kapMapF :=
    congrArg Fork.kapMapF h
  exact h2

/-- `F.LS`, which half B reads (`selfSlots`) and Batch's `LsOk` at 347 is about. -/
theorem LS_eq {F F' : Fork} (h : OnlyTrees F F') : F'.LS = F.LS :=
    by
  unfold OnlyTrees at h
  have h2 : ({ F' with trees := F.trees } : Fork).LS = F.LS :=
    congrArg Fork.LS h
  exact h2

theorem theta_eq {F F' : Fork} (h : OnlyTrees F F') : F'.theta = F.theta :=
    by
  unfold OnlyTrees at h
  have h2 : ({ F' with trees := F.trees } : Fork).theta = F.theta :=
    congrArg Fork.theta h
  exact h2

/-- **The composite 352 actually reads.** `weightsOut` is `kapMapF`/`planClaimsF` only, so it is
untouched by any `trees` write. -/
theorem weightsOut_eq {F F' : Fork} (h : OnlyTrees F F') : weightsOut F' = weightsOut F := by
  unfold weightsOut
  rw [kapMapF_eq h, planClaimsF_eq h]

end OnlyTrees

end FlashVerify.Lane.Batch.FKeep348
