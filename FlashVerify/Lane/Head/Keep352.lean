/-
FlashVerify/Lane/Head/Keep352.lean: the two fields place 352 reads that this lane writes, and
their keeping across place 348.

Place 352 (`.clear 24` = upstream `tailHead`) reads the record twice: `countsHead` (the head open,
`F.nClaim = F.planClaimsF`, `weightsOut F`, `foldsOut tl`) and `leftHead` (`a.wo`). Two of those
inputs are written by THIS lane's K11 merge at place 346 (`l24:p9`): `headMergeDecide`
(Johnson/Desc/First/Fork/MergeKind.lean:155) sets `wo := some wo` and `F.planClaimsF := P.nLin`.
Between 346 and 352 lie 347 and 349-351 (Batch's) and 348 (this lane's frame, `Link.runBehind`).
A field dropped in the middle is as lost as one never written, so:

* `decided_pins`: K11's accepted decision at 346 delivers both fields at its exit -- `leftHead` is
  `some` there, and `planClaimsF` is the plan's `nLin`. The K11 cut needs no new cells for this:
  its cells are the record in `firstRelHS`'s form (the erased core's handle `K11Chunk.Cut.core`, the
  rest's log, `K11Chunk.Holds`; re-stated 15 Nov, head-6), so the exit cut pins the record up to
  `ErasedEq` and a hash collision. `eraseHere` at `.head` changes only `L` and `fr`, so `wo` and
  `F.planClaimsF` are pinned exactly; and `K11Chunk.accepted_decide` already carries the new-record
  equation out of the chunk.
* `laid_keeps_*`, `keeps_through_348`: place 348 half A (`Behind348Tie.behindA_sound`) returns
  `s' = { s with here := .head (laid a) }`, and `laid` writes `tl.lsTail` and nothing else. So
  BOTH of 352's readings are unchanged across 348 half A -- not just the two fields K11 wrote.

Half B of 348 (`testsP`) is not covered here: it is on hold. CORRECTED 15 Nov (head-5): this said
its writes are confined to `F.trees[_].rows[_]` by a field list, "not a proved statement". That is
stale for the single writer: `FlashVerify/Lane/Batch/FKeep348.lean` proves `OnlyTrees` and
`OnlyTrees.onRow` (every `F`-write in half B goes through `HTailF2.onRow`, which changes only
`trees`), with `nClaim_eq`, `planClaimsF_eq`, `kapMapF_eq`, `LS_eq`, `weightsOut_eq`. STILL NOT
PROVED: that the whole of `coefBody`/`testsP` is `OnlyTrees` (needs induction through its `for`
loops; Batch's, argued by the write-chain audit only).

No premises beyond the hypotheses shown; no honest-run or completeness lemma.
-/
import FlashVerify.Lane.Head.K11Chunk
import FlashVerify.Lane.Head.Behind348Tie
import FlashVerify.Lane.Head.TailHead352

set_option autoImplicit false

namespace FlashVerify.Lane.Head.Keep352

open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.First.Close (countsHead leftHead)
open Johnson.Desc.First.ForkMerge (HeadMergeP)
open OnBytes.Model (Fork WsForkOut)

/-! ## 1. Place 346: what K11's accepted decision pins at its exit -/

/-- **K11's exit pins `wo` and `planClaimsF`** (place 346, `l24:p9`). On an accepted K11 chunk
(`K11Chunk.accepted_decide` gives `Decided`), the record behind the exit cut has its merge output
laid -- so 352's `leftHead` is already `some` there -- and its `F.planClaimsF` is the plan's
`nLin`. Both are the fields `headMergeDecide` writes; nothing downstream has to re-derive them. -/
theorem decided_pins {mp : HeadMergeP} {s s' : S} {rs : List Fmt.RoundView}
    (h : K11Chunk.Decided mp s s' rs) :
    (∃ w, leftHead s' = some w) ∧
      ∃ a', s'.here = .head a' ∧ a'.wo.isSome = true ∧ a'.F.planClaimsF = mp.nLin := by
  obtain ⟨a, t, u, cl, x, wo, G, ha, -, -, -, -, -, -, -, -, rfl⟩ := h
  refine ⟨⟨wo, ?_⟩, ⟨_, rfl, rfl, rfl⟩⟩
  simp [leftHead]

/-! ## 2. Place 348 half A: both of 352's readings survive it -/

/-- `laid` does not touch `wo`. -/
theorem laid_keeps_wo (a : HeadOwn) : (Behind348Tie.laid a).wo = a.wo := rfl

/-- `laid` does not touch the fork, so not `planClaimsF`, `nClaim` or `kapMapF` either. -/
theorem laid_keeps_F (a : HeadOwn) : (Behind348Tie.laid a).F = a.F := rfl

/-- `laid` writes `tl.lsTail` only, so the fold flags and `NM` stand. -/
theorem laid_keeps_folds (a : HeadOwn) :
    (Behind348Tie.laid a).tl.foldTakenF = a.tl.foldTakenF ∧
      (Behind348Tie.laid a).tl.NM = a.tl.NM := ⟨rfl, rfl⟩

/-- **Place 348 half A keeps every field place 352 reads.** With `s.here = .head a` and half A's
exit record `s' = { s with here := .head (laid a) }` (`Behind348Tie.behindA_sound`), both of the
head's readings at 352 are unchanged: the counts pass at `s'` exactly when they pass at `s`, and
the head leaves the same `wo`. In particular the two fields K11 wrote at 346 cross 348. -/
theorem keeps_through_348 {s s' : S} {a : HeadOwn} (ha : s.here = .head a)
    (hs : s' = { s with here := .head (Behind348Tie.laid a) }) :
    countsHead s' = countsHead s ∧ leftHead s' = leftHead s := by
  subst hs
  constructor
  · simp only [countsHead, ha]
    rfl
  · simp only [leftHead, ha]
    rfl

end FlashVerify.Lane.Head.Keep352
