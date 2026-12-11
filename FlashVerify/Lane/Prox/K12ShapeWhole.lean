import FlashVerify.Lane.Prox.K12ShapeFirstPlan
import FlashVerify.Lane.Prox.K12ShapePlan
import FlashVerify.Lane.Prox.K12Instances

/-! Public first-chain entry to the carried-form shape interpreter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open ProofFile.Honest.Sh
open Johnson.AtFull.Shape
open Johnson.Desc.First.Walk.Tied (Reach reach_raw)
open VerifiableInference.Desc.Sound (below)

def finishThin (a : ShA) : Option ThinSh := do
  let f ← a.1.fin
  pure ⟨a.1.core, f.fr.group, .nothing, f.mask⟩

def firstPublicPlan (Zp : ProofFile.Pub) (B : ProofFile.PureBase) (p : K12.P12) :
    Option PlanTrace := do
  let a ← firstShapeAt Zp B 354
  let t ← finishThin a
  publicPlan p t a.2

theorem finishThin_enter (s : First.S) (t : K12.T12)
    (he : K12.enterFinish s = .ok t) :
    finishThin (shA s) = some (thinSh t) ∧ t.st = s.st := by
  obtain ⟨o, hh, _, _, rfl⟩ := K12.Seat.enterFinish_ok s t he
  refine ⟨?_, rfl⟩
  unfold finishThin shA chainF chainSh ChainSh.fin First.Shape.finOf
  rw [hh]
  rfl

/-- Compose the actual 25-link plan interpretation, the entry invariant
and the complete internal-stage interpretation. No store shape/order,
producer coverage, draw list or per-stage premise is left to the caller. -/
theorem firstPublicPlan_of {D : OnBytes.Maker.WholeD} {run : LPFD.Full.RunPF}
    {Zp : ProofFile.Pub} {Np : H2U.Places4} {cF : Chain First.S ProofFile.Cl}
    {x : First.Look.Place} {B : ProofFile.PureBase}
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp) 354 (pub, s))
    {t : K12.T12} (he : K12.enterFinish s = .ok t)
    (p : K12.P12) (hp : p.early = true) (ha : p.answers = 1)
    (t' : K12.T12) (rs : List Fmt.RoundView) (gs : H2K.JointK.Gs)
    (ht : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t rs gs = .ok t') :
    ∃ out, firstPublicPlan Zp B p = some out := by
  obtain ⟨out, hout⟩ := publicPlan_of p hp ha t t' rs gs (handoff_storeOrder h hr he) ht
  obtain ⟨hentry, hst⟩ := finishThin_enter s t he
  refine ⟨out, ?_⟩
  unfold firstPublicPlan
  rw [firstShapeAt_reached h hB hq (by decide) (reach_raw hr)]
  dsimp only [bind, Option.bind]
  rw [hentry]
  dsimp only [bind, Option.bind]
  change publicPlan p (thinSh t) (formsOf s.st) = _
  rw [← hst]
  exact hout

end FlashVerify.Lane.Prox.K12Shape
