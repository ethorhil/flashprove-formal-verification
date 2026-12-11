import FlashVerify.Lane.Prox.K12ShapeStages
import FlashVerify.Lane.Prox.K12ShapeClosing
import Johnson.AtFull.Shape.TakenRowsAt354
import Johnson.AtFull.Shape.CloseInOrder

/-! The first chain's order invariant, from its actual start, including the
last K2 switch (border 354). The upstream reach includes canonical field words;
it is not an arbitrary bare-block run. No LinkProducers assumption is used.

The open-row part uses upstream's ground row-validity guards (Tensor.ok),
whereas stored samples use their actual SEND producers. In particular these
are not proofs of public-plan shape evaluation or of removing those guards.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderRow)
open VerifiableInference.Desc.First.Shape
open Johnson.AtFull.Shape
open Johnson.Desc.First.Walk.Tied (Reach reach_raw)
open VerifiableInference.Desc.Sound (below)

/-- The two upstream producer invariants imply our full store invariant,
not merely the rows of the currently tested group. -/
theorem storeOrder_of_open_samples {S : Statement} (hg : OpenOrd S)
    (hs : SamplesPlain S) : StoreOrder S := by
  constructor
  · intro G hG row hr
    obtain ⟨g, hget⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hG)
    exact orderRow_of_rowOrd (hg g G hget row hr)
  · intro o ho row hr
    obtain ⟨i, hget⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp ho)
    exact OnBytes.Slice.ProxRun.orderRow_of_plain (hs i o hget row hr)

variable {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
  {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
  {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}

/-- All 25 links, their intervening seated blocks, and the final K2 hand-off
are covered by one invariant derived from the chain's own start. -/
theorem first_chain_storeOrder
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {k : Nat} (hk : k ≤ 354) {pub : ProofFile.InstPub} {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp) k (pub, s)) :
    StoreOrder s.st := by
  apply storeOrder_of_open_samples (openOrd_reach h (reach_raw hr))
  by_cases he : k = 354
  · subst k
    exact samplesPlain_at_354 h hr
  · exact samplesPlain_reached h (by omega) hr

/-- The indexed closing locations are the actual first-chain locations,
including the head link, not an uninstantiated list of 25 links. -/
theorem first_chain_closing_storeOrder
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {l : Nat} (hl : l < 25) {pub : ProofFile.InstPub} {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp)
      (LPFK10.ixK10 l) (pub, s)) : StoreOrder s.st :=
  first_chain_storeOrder h ((ixK10_le l hl).trans (by decide)) hr

/-- No store-order premise at the K2 -> K12 hand-off: enterFinish preserves
the statement established by the first-chain induction. -/
theorem handoff_storeOrder
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {pub : ProofFile.InstPub} {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp) 354 (pub, s))
    {t : K12.T12} (he : K12.enterFinish s = .ok t) : StoreOrder t.st := by
  obtain ⟨o, _, _, _, rfl⟩ := K12.Seat.enterFinish_ok s t he
  exact first_chain_storeOrder h (by decide) hr

/-- Every internal fold, G28 boundary and terminal theta/BASE boundary now
has its order/check identity without an assumed StoreOrder at K12 entry. -/
theorem guarded_order_trace_from_start
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {pub : ProofFile.InstPub} {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp) 354 (pub, s))
    {t : K12.T12} (he : K12.enterFinish s = .ok t)
    (p : K12.P12) (hp : p.early = true) (ha : p.answers = 1)
    (t' : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (ht : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t rs gs = .ok t') :
    ∃ first rest t1, p.nums.stages = first :: rest ∧
      TestOrder t1 ∧ StageOrderTrace p rest 0 first t1 t' :=
  guarded_order_trace p hp ha t t' rs gs (handoff_storeOrder h hr he) ht

end FlashVerify.Lane.Prox.K12Shape
