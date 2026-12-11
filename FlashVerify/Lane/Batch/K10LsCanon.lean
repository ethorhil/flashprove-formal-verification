import FlashVerify.Lane.Batch.Codec
import FlashVerify.Lane.Batch.K9Sums
import FlashVerify.Lane.Batch.K10Seq
import Johnson.Desc.First.Batch.Add

/-!
# `LS` stays canonical through both slot installers — read (i)'s remaining content

The lead's read (i) (`docs/lane-notes/LSOK-B-READ-I.md`, four passes) narrowed the `LS` installers
from 54 raw grep hits to **two sites in two functions**, both outside the three claim runs, and
concluded that one canonicality lemma about `LS'` covers both. This is that lemma.

## Why it is one lemma and not two

`pushSlot` (U `OnBytes/Model/Hide.lean:301`) and `addSlot` (U `Johnson/Desc/First/Batch/Add.lean:75`)
have **byte-identical bodies** — `LS.modify x.1 fun v => addE v (mulE w x.2)` — and differ only in
the monad they report failure in (`Option` against `Ans`/`Except`). So the arithmetic content is one
array fact, stated once in `canon_modify_add`, and each installer is that fact plus a destructuring.

## Why the step is free, which I had wrong earlier

I first said this needed no invariant, then corrected myself to "`pushSlot` modifies one index, so it
IS an invariant". Both were half right. **`canonE_addE` is unconditional** — `addE` reduces mod
`P`, so the written entry is canonical whatever was there before, with no hypothesis. The invariant
is needed only for the entries the `modify` does **not** touch, which keep whatever they had. So the
induction carries an invariant but its step costs nothing.

## The loop induction is reused, not rebuilt

`K10Seq.foldlM_keep` (`Option`) and `K9Sums.foldlM_steps` (`Except`) already do the fold, and both
are in this lane. Nothing here re-derives a `foldlM` induction. This was not free advice: on this
lane's Ψ adder I asserted the adder was missing without searching, and it was already proved in
`DoorClosed` (`docs/lane-notes/psi-adder-already-built.md`).

## What this does and does not settle

It closes the **canonicality** half of `LsOk` (b) for both installers. It says nothing about
**reachability**: the lead's read (i) establishes "outside the three claim runs" at one level only —
the runs' own files plus their four immediate callee files — and the transitive closure is not
computed. A deeper chain could still reach `SubM.push`. So this lemma is the obligation's content,
not its discharge.

`Canon` is stated in the convention already used by `Lane/Prox/K12Boundary.CanonArr` and
`Lane/Enc/SwitchState.CanonD`, so it composes with those rather than introducing a third spelling.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10LsCanon

open OnBytes (E addE mulE)
open OnBytes.Model (Fork Aff)
open OnBytes.Model.Fork (pushSlot)
open FlashVerify.Log (canonE)

/-- Every entry is canonical. Same spelling as `K12Boundary.CanonArr` / `SwitchState.CanonD`. -/
def Canon (L : Array E) : Prop := ∀ e ∈ L.toList, canonE e

/-- **The one arithmetic fact.** An `addE` write keeps the array canonical: the written entry is
canonical unconditionally (`canonE_addE`, since `addE` reduces mod `P`), and every other entry
is untouched. -/
theorem canon_modify_add (L : Array E) (i : Nat) (y : E) (hL : Canon L) :
    Canon (L.modify i fun v => addE v y) := by
  intro e he
  rw [Array.mem_toList_iff] at he
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 he
  rw [Array.getElem_modify]
  split
  · exact canonE_addE _ _
  · refine hL _ ?_
    rw [Array.mem_toList_iff]
    exact Array.mem_iff_getElem.2 ⟨j, by simpa using hj, rfl⟩

/-- `pushSlot`'s step (`Option`). -/
theorem canon_pushSlot {w : E} {ns : Nat} {L L' : Array E} {x : Nat × E}
    (hL : Canon L) (h : pushSlot w ns L x = some L') : Canon L' := by
  unfold pushSlot at h
  split at h
  · obtain rfl := Option.some.inj h
    exact canon_modify_add L x.1 (mulE w x.2) hL
  · exact absurd h (by simp)

/-- `addSlot`'s step (`Except`). Identical body to `pushSlot`, different monad. -/
theorem canon_addSlot {w : E} {ns : Nat} {L L' : Array E} {x : Nat × E}
    (hL : Canon L) (h : VerifiableInference.Desc.K9.addSlot w ns L x = .ok L') : Canon L' := by
  unfold VerifiableInference.Desc.K9.addSlot at h
  simp only [K9Sums.bind_ok_iff, K9Sums.need_ok_iff, K9Sums.pure_ok_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact canon_modify_add L x.1 (mulE w x.2) hL

/-! ### The two installers, whole

Both folds are `Array.foldlM`, so each goes through `Array.foldlM_toList` before the list induction.
Neither induction is written here: `K10Seq.foldlM_keep` and `K9Sums.foldlM_steps` already exist.
-/

/-- **`Fork.push` keeps `LS` canonical** (U `OnBytes/Model/Hide.lean:307`). -/
theorem canon_push {F G : Fork} {w : E} {a : Aff} (hF : Canon F.LS)
    (h : Fork.push F w a = some G) : Canon G.LS := by
  simp only [Fork.push] at h
  split at h
  · simp at h
  · cases hT : Array.foldlM (Fork.pushEnt w) F.trees a.ents with
    | none => rw [hT] at h; simp at h
    | some trees' =>
      cases hLS : Array.foldlM (pushSlot w F.ns) F.LS a.slots with
      | none => rw [hT, hLS] at h; simp at h
      | some LS' =>
        rw [hT, hLS] at h
        obtain rfl := Option.some.inj h
        rw [← Array.foldlM_toList] at hLS
        exact K10Seq.foldlM_keep Canon (pushSlot w F.ns)
          (fun _ _ _ hb hs => canon_pushSlot hb hs) _ _ _ hF hLS

/-- **`addForm` keeps `LS` canonical** (U `Johnson/Desc/First/Batch/Add.lean:80`). -/
theorem canon_addForm {F G : Fork} {w : E} {a : Aff} (hF : Canon F.LS)
    (h : VerifiableInference.Desc.K9.addForm F w a = .ok G) : Canon G.LS := by
  unfold VerifiableInference.Desc.K9.addForm at h
  simp only [K9Sums.bind_ok_iff, K9Sums.pure_ok_iff] at h
  obtain ⟨trees', _, LS', hLS, rfl⟩ := h
  rw [← Array.foldlM_toList] at hLS
  exact (K9Sums.foldlM_steps (VerifiableInference.Desc.K9.addSlot w F.ns) Canon
    (fun _ _ => True) (fun _ _ _ hb hs => ⟨trivial, canon_addSlot hb hs⟩) _ _ _ hF hLS).1

/-! ### Control: `Canon` is not vacuous

A canonicality lemma whose predicate held of everything would say nothing. `UInt64`'s maximum is
`18446744073709551615`, above `P = 18446744069414584321`, so an array holding it is **not** `Canon`.
-/

theorem ctlCanonNotVacuous : ¬ Canon #[OnBytes.E.mk3 18446744073709551615 0 0] := by
  intro hc
  have h1 := hc (OnBytes.E.mk3 18446744073709551615 0 0) (by simp)
  simp only [canonE, OnBytes.E.mk3] at h1
  rw [P_eq] at h1
  exact absurd h1.1 (by decide)

end FlashVerify.Lane.Batch.K10LsCanon
