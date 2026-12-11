import FlashVerify.Lane.Batch.K9GuardRows
import FlashVerify.Lane.Batch.K9AddRows

/-! The guard checks for an entire ordered addition list. The intermediate forks are the exact
`oneWords` updates, not freely supplied states. This discharges the refusal guards of `Adds`
from row specs and source ties. A concrete chunk must still constrain those word updates and
the ties; this is not a substitute for the routed MAdd/Mul trace.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9GuardAdds

open FlashVerify.Contract (P)
open K9GuardRows
open K9AddRows (oneWords listWords)
open OnBytes.Model (Fork)
open VerifiableInference.Desc (Claim)

structure ClaimRows (f : Fork) (cl : Claim) : Prop where
  next : ∃ x : NextCells (F P), NextTie x f ∧ NextSpec x
  entries : ∀ a ∈ cl.form.ents.toList, ∃ x : EntryCells (F P), EntryTie x f.trees a ∧ EntrySpec x
  slots : ∀ a ∈ cl.form.slots.toList, ∃ x : K9Bounds.Input (F P),
    (x.a.val = a.1 ∧ x.b.val = f.ns) ∧ K9Bounds.Spec true x
  runs : ∀ a ∈ cl.runs.toList, ∃ x : RunCells (F P), RunTie x f.trees a ∧ RunSpec x

theorem claimFits {f : Fork} {cl : Claim} (h : ClaimRows f cl) : K9Sums.ClaimFits f cl := by
  obtain ⟨x, ht, hs⟩ := h.next
  exact claimFits_of_rows ht hs h.entries h.slots h.runs

/-- One upstream addition returns exactly the word update once every refusal has been checked. -/
theorem addOne {f : Fork} {cl : Claim} (h : ClaimRows f cl) :
    VerifiableInference.Desc.K9.addOne f cl = .ok (oneWords f cl) := by
  obtain ⟨g, hg, -, -⟩ := K9Sums.addOne_ok_of_fits (claimFits h)
  rw [← K9AddRows.addOne_word hg]
  exact hg

/-- Checks at every step's actual word state, in list order. Empty lists have no guard. -/
def Checks : Fork → List Claim → Prop
  | _, [] => True
  | f, cl :: cs => ClaimRows f cl ∧ Checks (oneWords f cl) cs

theorem addList : ∀ (cs : List Claim) (f : Fork), Checks f cs →
    VerifiableInference.Desc.K9.addList f cs = .ok (listWords f cs)
  | [], _, _ => rfl
  | cl :: cs, f, h => by
    change (VerifiableInference.Desc.K9.addOne f cl).bind
      (fun g => VerifiableInference.Desc.K9.addList g cs) = _
    rw [addOne h.1]
    exact addList cs (oneWords f cl) h.2

/-- Ready for the existing `BatchRows` consumer, with its arithmetic/word-source wiring still
required in the physical chunk. No `NextOk`, `entryThere` or run-success premise remains. -/
theorem adds {cs : List Claim} {f : Fork} (h : Checks f cs) :
    K9AddRows.Adds f cs (listWords f cs) := K9AddRows.adds_complete (addList cs f h)

end FlashVerify.Lane.Batch.K9GuardAdds
