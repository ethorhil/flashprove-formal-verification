import FlashVerify.Front.LbStored

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The head's `Zp` is `ZStored` (Front run stack (4); Composition's PrefixReach plan, instantiation obligation I1)

`docs/lane-notes/composition-prefixreach-plan.md` §5 I1 asks `P.Z = head's Zp`. The head (upstream `AtMgA … Zp …`,
`P5J/MgAtAll.lean:31-36`) fixes `Zp` by `laid.pub : pureRoad.pub o Z.pol Z.lay Z.KL = .ok Zp`; `ZStored`
(`Front/LbStored.lean`) is `pubPlain`'s value at the stored files. `pureRoad.pub` IS `pubPlain` (upstream
`pureRoad := { …, pub := pubPlain, … }`), a function, so any `Zp` it returns at the stored files is `ZStored`.
With `lbZ_stored`, an `ArmLbPub` with `Z := ZStored` then meets I1 by `zp_eq_ZStored`.

**Non-vacuity.** The conclusion pins `Zp` to one value; it would be false of any `Zp` the stored files do not yield.

**First caller (ruling 216): none yet.** Owed by Composition's PrefixReach wiring (I1); noted by Front run stack.
-/

namespace FlashVerify.Front.RunSt.Bnd

open VerifierAndGoals (storedPublicFiles)

/-- **Any public part the description reads at the stored files is `ZStored`.** -/
theorem zp_eq_ZStored {Zp : _root_.ProofFile.Pub}
    (h : _root_.ProofFile.pureRoad.pub OnBytes.secondHashFunction storedPublicFiles.pol storedPublicFiles.lay
      storedPublicFiles.KL = .ok Zp) : Zp = ZStored := by
  have h2 := ZStored_spec
  have e := h.symm.trans h2
  cases e
  rfl

/-- **I1 at an instance with `Z := ZStored`**: its `Z` is the head's `Zp`. -/
theorem lbZ_eq_zp {WLb : Type} {P : ArmLbPub WLb} (hZ : P.Z = ZStored) {Zp : _root_.ProofFile.Pub}
    (h : _root_.ProofFile.pureRoad.pub OnBytes.secondHashFunction storedPublicFiles.pol storedPublicFiles.lay
      storedPublicFiles.KL = .ok Zp) : P.Z = Zp :=
  hZ.trans (zp_eq_ZStored h).symm

end FlashVerify.Front.RunSt.Bnd
