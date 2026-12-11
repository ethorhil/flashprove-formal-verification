import FlashVerify.Lane.Lookup.K8SelfCompose
import FlashVerify.Lane.Lookup.K8SecondShape

/-! Consumer composition with every second-test value guard replaced by the
single arithmetic circuit, indexed by the public numbers only (`secondCircuitP`,
K8SecondShape): the circuit family's one parameter holds no per-proof value or size. This does not assert equation generation or the
coefficient update stage: those two obligations are explicitly retained.
Batch is used only through its existing BatchRows interface. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 500000

/-- The door through the P-indexed second circuit (`secondCircuitP`, whose only family
parameter is the public numbers `P`). Its premises on the second test:
`hP`, an INSTANTIATION OBLIGATION: the public numbers of `SecondPub`, to be tied by the caller
to the parameter bytes the strict reader hashes; tracing each P field to R4.3/R4.9 at the stored
files is STILL OPEN.
`hS`, a CLASS (b) tie. It is NOT checkable inside this circuit, because sizes fix the layout;
it is discharged by the cut that carries the K8 record (UNOWNED). The verifier's own shape
guards establish it only on the verifier's run, which may not be cited.
`binds`, the CLASS (b) cut obligations of `SecondBindingR` for the plan `secondPlanOf P`, whose
field-element operands are all source cells (`secondPlanOf_sources`); and `hsecond`, the
circuit's Spec. -/
theorem consume_of_second_pub (P : SecondPub) (xs : Vector E (cells P + 1))
    (hx : ∀ j : Fin (cells P + 1), okE xs[j] = true)
    (B : BatchRows) (x : FlashVerify.Lane.Batch.ClaimPos (ZMod Code.pGold))
    (logged k8 : List VerifiableInference.Desc.Claim) (nU : Array Nat)
    (middle : K8Part → Except String K8Part) (p q : K8Part)
    (tl : HTailF2) (F A D G H : Fork)
    (hb : doorBase x ≤ logged.length)
    (he : equations (p.F.nClaim+doorBase x) p.tl p.funs p.F = .ok (tl,F,k8))
    (hp : B.Adds F (logged.take (doorBase x)) A) (hk : B.Adds A k8 D)
    (hs : B.Adds D (logged.drop (doorBase x)) G)
    (hm : middle (layTail {p with tl := tl,F := G}) = .ok q)
    (cn : ∀ v ∈ (Self.selfPlan q.tl nU q.F).words, okE v = true)
    (cw : ∀ v ∈ Self.slotWindow q.tl q.F, okE v = true)
    (cs : ∀ v ∈ q.tl.lsTail, okE v = true)
    (hself : Self.Spec (Self.selfValid q.tl nU q.F) (Self.selfInput q.tl nU q.F))
    (hcoef : ∃ g, q.tl.heard = some g ∧ H = coefBody q.tl g q.F)
    (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : q.tl.heard = some g) (hj : q.tl.joinObj9 = some jo)
    (hw : q.tl.wants = some (nbW,W))
    (hP : pubOf q.tl H jo nbW W = P) (hS : sizesOf q.tl H g nbW W = sizesFor P)
    (binds : SecondBindingR xs (secondPlanOf P) q.tl H g nbW W)
    {o : Ext (ZMod Code.pGold)} {d : ProverData (ZMod Code.pGold)}
    (hsecond : (secondCircuitP P).Spec (xs.map Self.readExt) o d) :
    consume (logged.take (doorBase x)) (logged.drop (doorBase x)) nU middle p =
      .ok {q with F := H} := by
  have hrk := secondP_soundness P xs hx q.tl H g jo nbW W hg hj hw hP hS binds hsecond
  exact Self.consume_of_self_rows B x logged k8 nU middle p q tl F A D G H
    hb he hp hk hs hm cn cw cs hself hcoef ((rkSelfTest_ok_iff _ _).1 hrk)

end FlashVerify.Lane.Lookup.K8Claims.Weights
