import FlashVerify.Lane.Lookup.K8Self
import FlashVerify.Lane.Lookup.K8Claims
import FlashVerify.Lane.Lookup.K8Second

namespace FlashVerify.Lane.Lookup.K8Claims.Self
open OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The first self-test success premise has been removed: it follows from the
proved circuit. Equation generation, coefficient updates and RkOK remain
explicit; this is not a whole-door circuit theorem. Batch remains abstract. -/
theorem consume_of_self_rows (B : BatchRows)
    (x : FlashVerify.Lane.Batch.ClaimPos (ZMod Code.pGold))
    (logged k8 : List VerifiableInference.Desc.Claim) (nU : Array Nat)
    (middle : K8Part → Except String K8Part) (p q : K8Part)
    (tl : HTailF2) (F A D G H : Fork)
    (hb : doorBase x ≤ logged.length)
    (he : equations (p.F.nClaim + doorBase x) p.tl p.funs p.F = .ok (tl, F, k8))
    (hp : B.Adds F (logged.take (doorBase x)) A) (hk : B.Adds A k8 D)
    (hs : B.Adds D (logged.drop (doorBase x)) G)
    (hm : middle (layTail { p with tl := tl, F := G }) = .ok q)
    (cn : ∀ v ∈ (selfPlan q.tl nU q.F).words, okE v = true)
    (cw : ∀ v ∈ slotWindow q.tl q.F, okE v = true)
    (cs : ∀ v ∈ q.tl.lsTail, okE v = true)
    (hself : Spec (selfValid q.tl nU q.F) (selfInput q.tl nU q.F))
    (hcoef : ∃ g, q.tl.heard = some g ∧ H = coefBody q.tl g q.F)
    (hrk : RkOK q.tl H) :
    consume (logged.take (doorBase x)) (logged.drop (doorBase x)) nU middle p =
      .ok { q with F := H } := by
  exact consume_of_rows B x logged k8 nU middle p q tl F A D G H hb he hp hk hs hm
    ((selfTest_ok_iff _ _ _).1 ((spec_iff_selfTest _ _ _ cn cw cs).1 hself)) hcoef hrk

end FlashVerify.Lane.Lookup.K8Claims.Self

namespace FlashVerify.Lane.Lookup.K8Claims.Second
open OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc.First.TailClaims

/-- Adds the checked point and coefficient-power guards to the existing
consumer. Other second-test guards, equations and coefficient updates remain
named obligations; Batch is used only through BatchRows. -/
theorem consume_of_second_rows (B : BatchRows)
    (x : FlashVerify.Lane.Batch.ClaimPos (ZMod Code.pGold))
    (logged k8 : List VerifiableInference.Desc.Claim) (nU : Array Nat)
    (middle : K8Part → Except String K8Part) (p q : K8Part)
    (tl : HTailF2) (F A D G H : Fork)
    (hb : doorBase x ≤ logged.length)
    (he : equations (p.F.nClaim + doorBase x) p.tl p.funs p.F = .ok (tl, F, k8))
    (hp : B.Adds F (logged.take (doorBase x)) A) (hk : B.Adds A k8 D)
    (hs : B.Adds D (logged.drop (doorBase x)) G)
    (hm : middle (layTail { p with tl := tl, F := G }) = .ok q)
    (cn : ∀ v ∈ (Self.selfPlan q.tl nU q.F).words, okE v = true)
    (cw : ∀ v ∈ Self.slotWindow q.tl q.F, okE v = true)
    (cs : ∀ v ∈ q.tl.lsTail, okE v = true)
    (hself : Self.Spec (Self.selfValid q.tl nU q.F) (Self.selfInput q.tl nU q.F))
    (hcoef : ∃ g, q.tl.heard = some g ∧ H = coefBody q.tl g q.F)
    (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : q.tl.heard = some g) (hj : q.tl.joinObj9 = some jo)
    (hw : q.tl.wants = some (nbW,W))
    (cp : PointsCanon q.tl g) (cc : PowersCanon q.tl H nbW)
    (hpoints : PointsSpec (pointsInput q.tl g))
    (hpowers : PowersSpec (powersInput q.tl H nbW))
    (hother : Other q.tl H g jo nbW W) :
    consume (logged.take (doorBase x)) (logged.drop (doorBase x)) nU middle p =
      .ok { q with F := H } := by
  have hrk := (rk_iff_components q.tl H g jo nbW W hg hj hw cp cc).2
    ⟨hother,hpoints,hpowers⟩
  exact Self.consume_of_self_rows B x logged k8 nU middle p q tl F A D G H
    hb he hp hk hs hm cn cw cs hself hcoef ((rkSelfTest_ok_iff _ _).1 hrk)

end FlashVerify.Lane.Lookup.K8Claims.Second
