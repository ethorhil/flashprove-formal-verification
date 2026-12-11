import FlashVerify.Front.BndSteps
import FlashVerify.Contract.ArmCut
import Johnson.IMR.EndFive

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chain 1's local fact 0, made at `lb` (Front run stack (4), ruling 305)

`ArmCut.facts₁` is `Facts.pos (posR₁ (roundsBefore bs))`: at each boundary `k`, chain 1's round counter is the
rounds before block `k`, and `failed = none`. `ArmCut.hmakes₁` makes the fact at `k + 1` from the block step;
**nothing made the fact at `0`**, which sits at the output of the boundary step `lb` (`Front/BndSteps.lean`
`stepLb`), the step that writes `armB := .p1 (startS P.Z x.pub) c₁ (XRec.of x) ctx₁` (`:297`). This file is that
maker: after `stepLb`, the chain-1 state read through the `.p1` phase (the `St.C.LB .one` lens, `Front/QChains.lean`
`slotB₁.get?`) satisfies `posR₁ (roundsBefore bs) 0`, for every block list `bs`.

* the round counter: `headOf`'s carry is fresh, `round = 0` (`headOf_round`); and `roundsBefore bs 0 = 0`.
* the state is `startS P.Z x.pub` (exported: `PrefixReach`'s fact 0 is `ReachPos.reachR_zero` of it).
* `failed = none`: upstream `Meaning.K2.start_noMark` (`Johnson/IMR/EndFive.lean:43`): the start state bears no
  mark where the request passes its test, which `okStart` asks (`stepLb` refuses otherwise).

**Two named INSTANTIATION OBLIGATIONS on `ArmLbPub`** (owner Front run stack; both are facts about public
fields, discharged when the fields are instantiated by copying upstream):
* `LbZ P o pol lay KL`: `P.Z` is the public part the description reads, `pureRoad.pub o pol lay KL = .ok P.Z`
  (at the stored files: `Front/BlocksStored.lean`'s `onlineDescription_chain` gives `pubPlain … = .ok Z`).
* `LbOkReq P`: `okStart` implies the request test. Upstream's `okStart` is `okBy o mk Z x && A.okInst x.pub`
  (`Frames1.lean:216`), and `Meaning.K2.okBy_reqOk` (`Johnson/IMR/RecRun.lean:133`) gives the request test from
  `okBy`, so it holds of the instantiated field.

**Non-vacuity.** `posR₁ … 0` would be false of a chain-1 start with a nonzero round counter or a set `failed`
mark; `stepLb` could write either if `headOf` or `startS` were other than they are. The two obligations are
hypotheses here; with them dropped, `failed = none` is not provable (`startS` returns `S.blank` or a state built
from `Z.s₀`, and a free `Z` may carry a mark).

**First caller (ruling 216): none yet.** Owed by Composition (`PrefixReach`, ruling 301 step 3, and the
`facts₁` consumer at the B arm's entry); noted by Front run stack.
-/

namespace FlashVerify.Front.RunSt.Bnd

open FlashVerify.Contract (ChainCarry)
open FlashVerify.Front.PosInv (PosPart₁ posR₁)
open FlashVerify.Contract.ArmCut (roundsBefore)

/-- **`P.Z` is the description's public part** (instantiation obligation, module doc). -/
def LbZ {WLb : Type} (P : ArmLbPub WLb) (o : _root_.ProofFile.SecondHashFunctionArgument)
    (pol lay KL : ByteArray) : Prop :=
  _root_.ProofFile.pureRoad.pub o pol lay KL = .ok P.Z

/-- **`okStart` implies the request test** (instantiation obligation, module doc). -/
def LbOkReq {WLb : Type} (P : ArmLbPub WLb) : Prop :=
  ∀ x : _root_.ProofFile.Inst, P.okStart x = true →
    (P.Z.s₀.withReq (OnBytes.Model.Verify.words32 x.pub.request)).reqOk P.Z.p.X.T P.Z.p.X.P.h.V = true

/-- `headOf`'s carry is fresh: round `0`. -/
theorem headOf_round {lab : ℕ} {pd st : ByteArray} {rnd : Option ByteArray} {c : ChainCarry}
    {r : ByteArray} (h : headOf lab pd st rnd = some (c, r)) : c.round = 0 := by
  unfold headOf at h
  split at h
  · cases h
  · obtain ⟨r', -, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    rfl

/-- No rounds before block `0`. -/
theorem roundsBefore_zero {St Cl : Type} (bs : List (VerifiableInference.Desc.Block St Cl)) :
    roundsBefore bs 0 = 0 := by
  simp [roundsBefore]

/-- **Chain 1's fact 0 at `lb`'s output**: after `stepLb`, arm B stands at chain 1's phase `.p1` and its
chain state is a START state `startS P.Z p` and satisfies `posR₁ (roundsBefore bs) 0`, for every block list
`bs`. The start equation is what `PrefixReach`'s fact 0 needs: with it, Composition's `ReachPos.reachR_zero`
(`reachR (ProofFile.startS P.Z) bs 0`) applies directly. -/
theorem lb_makes_posR₁ {WLb : Type} {P : ArmLbPub WLb} {o : _root_.ProofFile.SecondHashFunctionArgument}
    {pol lay KL : ByteArray} (hZ : LbZ P o pol lay KL) (hok : LbOkReq P) {w : LbW WLb} {s s' : RunSt}
    (h : stepLb P w s = some s')
    {Cl : Type} (bs : List (VerifiableInference.Desc.Block VerifiableInference.Desc.First.S Cl)) :
    ∃ st c r ctx, s'.armB = .p1 st c r ctx ∧ (∃ p, st = _root_.ProofFile.startS P.Z p) ∧
      posR₁ (roundsBefore bs) 0 (st, c) := by
  obtain ⟨l, c, R, x, st₁, c₁, run₁, -, -, -, -, -, hok', -, hhead, rfl⟩ := (stepLb_eq_some P w s s').1 h
  refine ⟨_, c₁, _, _, rfl, ⟨x.pub, rfl⟩, ?_⟩
  show PosPart₁ (roundsBefore bs) 0 _ c₁
  refine ⟨?_, ?_⟩
  · show c₁.round = roundsBefore bs 0
    rw [roundsBefore_zero, headOf_round hhead]
  · exact Meaning.K2.start_noMark hZ (hok x hok')

end FlashVerify.Front.RunSt.Bnd
