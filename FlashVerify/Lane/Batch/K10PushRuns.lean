import FlashVerify.Lane.Batch.FKeep348

/-!
# `Fork.pushRuns` changes only `trees` — and it needs no loop induction

## Why this is not the lemma I set out to write

The plan of record (mine, and the lead's sequencing from it) was a `foldlM` canonicality lemma:
lift a single-write confinement lemma over upstream's loops by induction, because
`FKeep348.OnlyTrees.foldl` is over `List.foldl` and upstream's real loops are `foldlM`, `forIn`
and `Array.foldl`.

For `Fork.pushRuns` that induction is unnecessary. Upstream (U `OnBytes/Model/Trees.lean:318-322`)
writes it as

    let trees := F.trees
    let G := { F with trees := #[] }
    (runs.foldlM (pushRun k) trees).map fun trees' => { G with trees := trees' }

— the arrays are taken **out** of the state before the loop and put back after, so that the compiled
program can change them in place. The loop therefore never has a `Fork` to damage: whatever it
returns is placed into `G`, which is `F` with `trees` blanked. Confinement is **syntactic in the
reassembly**, and `OnlyTrees F ·` of the result is `rfl`. The loop body `pushRun` is not even
mentioned below.

**So the general loop-induction lemma is not needed here.** Where it *is* needed — `coefBody`'s five
`forIn` loops — the general part is also already proved: `K10Seq.foldlM_keep` (`Option`, invariant
through a `foldlM`) and `K9AddRows.foldlM_eq_foldl` (`Except`, `foldlM` to `foldl`) are in this
lane already, and `Q := OnlyTrees F₀` instantiates the first. What is missing there is the
per-writer step lemma, not the induction.

## What this does NOT say

`t2Lin` (U `Tail.lean:323-326`) is `SubM.push k a` **then** `SubM.change (·.pushRuns k runs)`.
`SubM.push` is `Fork.push`, which writes `LS` through `pushSlot` (U `Hide.lean:301-302`) and is
**not** confined to `trees`. So this lemma covers the *runs* half of adding a claim and not the
claim-adding step as a whole. `OnlyTrees` is false of `t2Lin`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10PushRuns

open OnBytes (E)
open OnBytes.Model (Fork Run2)
open FlashVerify.Lane.Batch.FKeep348 (OnlyTrees)

/-- **The runs half of a claim stays in `trees`.** No induction over `runs`: the result is built by
putting the loop's output into `F` with `trees` blanked, so this is `rfl` after the `Option.map` is
destructured. -/
theorem onlyTrees_pushRuns {F F' : Fork} {k : E} {runs : Array Run2}
    (h : Fork.pushRuns F k runs = some F') : OnlyTrees F F' := by
  unfold Fork.pushRuns at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨trees', _, rfl⟩ := h
  rfl

end FlashVerify.Lane.Batch.K10PushRuns
