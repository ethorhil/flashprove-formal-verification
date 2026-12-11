import FlashVerify.Front.LbFacts
import FlashVerify.Front.BlocksStored
import Johnson.IMR.RecRun

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `lb`'s two instantiation obligations, discharged from field equations (Front run stack (4), ruling 305)

`Front/LbFacts.lean`'s `lb_makes_posR₁` takes two hypotheses on `ArmLbPub`, both instantiation obligations
(facts about public fields). This file turns each into the field equation an instance construction states:

* `ZStored`: the proof file's public part at the stored files, `pubPlain secondHashFunction pol lay KL = .ok ZStored`
  (chosen from `onlineDescription_chain` at `pseat_name`'s `.ok`; `pubPlain` is a function, so it is THE value).
  `lbZ_stored`: an `ArmLbPub` with `Z = ZStored` satisfies `LbZ` at the stored files.
* `lbOkReq_of_okBy`: an `ArmLbPub` whose `okStart` is upstream's `fun x => okBy o mk Z x && a x`
  (`fileDescBy`, upstream `Johnson/Desc/ProofFile/Frames1.lean:216`) satisfies `LbOkReq`, by upstream
  `Meaning.K2.okBy_reqOk` (`Johnson/IMR/RecRun.lean:133`).
* `lb_makes_posR₁_stored`: `lb_makes_posR₁` with only those two field equations left.

**Provenance (circuit-family rule).** `ZStored` is a function of the three public files (policy, layout, words);
`o`, `mk`, `a` are the description's functions. No per-proof value enters.

**Non-vacuity.** `lbZ_stored` would be false for a `Z` other than the stored public part (e.g. `S.blank`-based
junk), and `lbOkReq_of_okBy` for an `okStart` that does not test `okBy` (e.g. `fun _ => true`).

**First caller (ruling 216): none yet.** Owed by whoever instantiates `ArmLbPub` at the stored files (Front run
stack, with the boundary records) and by Composition's `PrefixReach` consumer.
-/

namespace FlashVerify.Front.RunSt.Bnd

open VerifierAndGoals (storedPublicFiles)

/-- The stored public part exists (from the proof description's `.ok`). -/
theorem pubPlain_stored_ok : ∃ Z : _root_.ProofFile.Pub,
    _root_.ProofFile.pubPlain OnBytes.secondHashFunction storedPublicFiles.pol storedPublicFiles.lay
      storedPublicFiles.KL = .ok Z := by
  obtain ⟨Z, -, -, -, hZ, -, -⟩ :=
    onlineDescription_chain
      (FlashProve.pseat_name storedPublicFiles Front.liveStored).choose_spec.1
  exact ⟨Z, hZ⟩

/-- **The proof file's public part at the stored files.** -/
noncomputable def ZStored : _root_.ProofFile.Pub := pubPlain_stored_ok.choose

/-- `ZStored` is `pubPlain`'s value at the stored files. -/
theorem ZStored_spec :
    _root_.ProofFile.pubPlain OnBytes.secondHashFunction storedPublicFiles.pol storedPublicFiles.lay
      storedPublicFiles.KL = .ok ZStored :=
  pubPlain_stored_ok.choose_spec

/-- **`LbZ` from the field equation `P.Z = ZStored`.** -/
theorem lbZ_stored {WLb : Type} {P : ArmLbPub WLb} (hZ : P.Z = ZStored) :
    LbZ P OnBytes.secondHashFunction storedPublicFiles.pol storedPublicFiles.lay storedPublicFiles.KL := by
  unfold LbZ
  rw [hZ]
  exact ZStored_spec

/-- **`LbOkReq` from the field equation `okStart = okBy … && …`** (upstream's `okStart`). -/
theorem lbOkReq_of_okBy {WLb : Type} {P : ArmLbPub WLb} {o : _root_.ProofFile.SecondHashFunctionArgument}
    {mk : _root_.ProofFile.LinksBy} {a : _root_.ProofFile.InstPub → Bool}
    (hok : ∀ x, P.okStart x = (_root_.ProofFile.okBy o mk P.Z x && a x.pub)) : LbOkReq P := by
  intro x hx
  rw [hok x, Bool.and_eq_true] at hx
  exact Meaning.K2.okBy_reqOk hx.1

/-- **Chain 1's fact 0 at `lb`, at the stored files**, from the two field equations. -/
theorem lb_makes_posR₁_stored {WLb : Type} {P : ArmLbPub WLb}
    {o : _root_.ProofFile.SecondHashFunctionArgument} {mk : _root_.ProofFile.LinksBy}
    {a : _root_.ProofFile.InstPub → Bool} (hZ : P.Z = ZStored)
    (hok : ∀ x, P.okStart x = (_root_.ProofFile.okBy o mk P.Z x && a x.pub))
    {w : LbW WLb} {s s' : RunSt} (h : stepLb P w s = some s')
    {Cl : Type} (bs : List (VerifiableInference.Desc.Block VerifiableInference.Desc.First.S Cl)) :
    ∃ st c r ctx, s'.armB = .p1 st c r ctx ∧ (∃ p, st = _root_.ProofFile.startS P.Z p) ∧
      FlashVerify.Front.PosInv.posR₁ (FlashVerify.Contract.ArmCut.roundsBefore bs) 0 (st, c) :=
  lb_makes_posR₁ (lbZ_stored hZ) (lbOkReq_of_okBy hok) h bs

end FlashVerify.Front.RunSt.Bnd
