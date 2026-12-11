/-
FlashVerify/Lane/Head/TailHead352.lean: place 352 (`.clear 24` = upstream `tailHead`,
Johnson/Desc/First/Close/TailHead.lean:47-66). The head's two readings of the record that the
link's `clearWith` takes, characterised as cell conditions a circuit checks one by one:
  `countsHead_iff`: the counts pass iff the record stands in the head's link, its sub-proof opened,
    the claims are the plan's number, and both flag arrays (`kapMapF`, `foldTakenF`) have the plan's
    size and every flag set.
  `leftHead_iff`: the head leaves `w` iff the record stands in the head's link with `a.wo = some w`.
Pure definitional lemmas; no premises beyond the state. Batch's `clearWith_step`
(Lane/Batch/K13Pile.lean) instantiates `counts := countsHead`, `left := leftHead`.
-/
import Johnson.Desc.First.Close.TailHead

set_option autoImplicit false

namespace FlashVerify.Lane.Head.TailHead352

open OnBytes OnBytes.Model VerifiableInference.Desc.First
open VerifiableInference.Desc.First.Close (countsHead leftHead)
open Johnson.Desc.First.Walk (weightsOut foldsOut)

/-- `weightsOut` as cells: the plan's size and every flag set. -/
theorem weightsOut_iff (F : Fork) :
    weightsOut F = true ↔
      F.kapMapF.size = F.planClaimsF ∧ ∀ i (h : i < F.kapMapF.size), F.kapMapF[i] = true := by
  simp [weightsOut, Array.all_eq_true]

/-- `foldsOut` as cells: the plan's size and every flag set. -/
theorem foldsOut_iff (tl : HTailF2) :
    foldsOut tl = true ↔
      tl.foldTakenF.size = tl.NM ∧ ∀ i (h : i < tl.foldTakenF.size), tl.foldTakenF[i] = true := by
  simp [foldsOut, Array.all_eq_true]

/-- **The head's counts, cell by cell.** -/
theorem countsHead_iff (s : S) :
    countsHead s = .ok () ↔
      ∃ a, s.here = .head a ∧ a.opened = true ∧ a.F.nClaim = a.F.planClaimsF ∧
        (a.F.kapMapF.size = a.F.planClaimsF ∧
          ∀ i (h : i < a.F.kapMapF.size), a.F.kapMapF[i] = true) ∧
        (a.tl.foldTakenF.size = a.tl.NM ∧
          ∀ i (h : i < a.tl.foldTakenF.size), a.tl.foldTakenF[i] = true) := by
  simp only [← weightsOut_iff, ← foldsOut_iff]
  unfold countsHead
  cases s.here with
  | head a =>
    simp only [VerifiableInference.Desc.need, bind, Except.bind]
    cases hO : a.opened <;> by_cases hC : a.F.nClaim = a.F.planClaimsF <;>
      cases hW : weightsOut a.F <;> cases hF : foldsOut a.tl <;> simp [hO, hC, hW, hF]
  | _ => simp

/-- **What the head leaves for its row.** -/
theorem leftHead_iff (s : S) (w : WsForkOut) :
    leftHead s = some w ↔ ∃ a, s.here = .head a ∧ a.wo = some w := by
  unfold leftHead
  cases s.here <;> simp

end FlashVerify.Lane.Head.TailHead352
