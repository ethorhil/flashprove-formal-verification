import FlashVerify.Lane.Prox.K12ShapeReach
import Johnson.AtFull.Shape.Scope.BlockYesClosed
import ShapeLines.FirstChainRuns

/-! The public first-chain interpreter, attached at all 25 real closing
locations. The interpreter is upstream's table on ChainF, including FormsSh;
its return is not defined from a successful run's live forms.

The head identifies the actual seated chain and public files. ReqPasses is
the initial request's public shape check. These are upstream integration
premises, not per-link producer or shape hypotheses.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.Shape
open Johnson.AtFull.Shape
open Johnson.Desc.First.Walk.Tied (Reach reach_raw)
open VerifiableInference.Desc.Sound (below)

/-- Only public plan data and the requested border enter this computation. -/
def firstShapeAt (Zp : ProofFile.Pub) (B : ProofFile.PureBase) (border : Nat) : Option ShA :=
  ((firstZA (Tab.g Zp B.G₀) (Tab.vals Zp B.G₀)).run border startShA).toOption

/-- Resolve a closing before its batch clears the open rows. The real
first-chain location function includes the head link's longer body. -/
def firstClosingRecipe (Zp : ProofFile.Pub) (B : ProofFile.PureBase)
    (link count : Nat) : Option ClosingPlan := do
  let a ← firstShapeAt Zp B (LPFK10.ixK10 link)
  storeClosing a.1.core.st a.2 a.1.live.frame.group count

/-- All 25 carried c shapes, at the real closing outputs. In particular
the head link uses ixK10 rather than a fictitious uniform link length. -/
def firstChainShapes (Zp : ProofFile.Pub) (B : ProofFile.PureBase) :
    List (Option FormShape) :=
  (List.range 25).map fun l =>
    (firstShapeAt Zp B (LPFK10.ixK10 l + 1)).map fun a => a.1.live.frame.rows.c

variable {D : OnBytes.Maker.WholeD} {run : LPFD.Full.RunPF}
  {Zp : ProofFile.Pub} {Np : H2U.Places4}
  {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place} {B : ProofFile.PureBase}

/-- The upstream whole-table induction and its stored-plan evaluation
identify the complete coefficient-free stores at every border. -/
theorem firstShapeAt_reached
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {border : Nat} (hb : border ≤ 358) {s : First.S}
    (hr : Reach 0 cF.blocksInOrder (ProofFile.startS Zp) border (pub, s)) :
    firstShapeAt Zp B border = some (shA s) := by
  have hs := Scope.shape_of_reached h hB 0
    (ShapeLines.runOnShapes_yes_underHead h hB) (Scope.block_yes_all h hB) hq hb hr
  exact congrArg Except.toOption hs

theorem firstChainShapes_at
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 cF.blocksInOrder (ProofFile.startS Zp)
      (LPFK10.ixK10 link + 1) (pub, s)) :
    (firstChainShapes Zp B)[link]? = some (some (shape s.live.frame.rows.c)) := by
  unfold firstChainShapes
  rw [List.getElem?_map, List.getElem?_range hl]
  dsimp only [Option.map]
  rw [firstShapeAt_reached h hB hq (by have := ixK10_le link hl; omega) hr]
  dsimp only [Option.map]
  rw [show (shA s).1.live = First.Shape.checkSh s.live from First.Shape.chainSh_live s]
  rfl

/-- No incoming FormsSh, InputsMatch or StoreOrder is assumed for any link. -/
theorem firstClosingRecipe_reached
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 cF.blocksInOrder (ProofFile.startS Zp) (LPFK10.ixK10 link) (pub, s))
    (count : Nat) :
    firstClosingRecipe Zp B link count =
      storeClosing (Ground.Sh.stSh s.st) (formsOf s.st) (K9.recOf s).frame.group count := by
  unfold firstClosingRecipe
  rw [firstShapeAt_reached h hB hq ((ixK10_le link hl).trans (by decide)) hr]
  simp only [bind, Option.bind]
  have hg := congrArg First.Shape.FrameSh.group (ProofFile.Honest.K10.YesFree.live_frame s)
  change (chainSh s).live.frame.group = (K9.recOf s).frame.group at hg
  change storeClosing _ _ (chainSh s).live.frame.group count = _
  rw [hg]
  rfl

/-- The public recipe and actual carried c agree at every one of the
25 closings; its form checks use that public recipe and the derived order. -/
theorem firstClosing_certificate
    (h : P5J.AtMgA OnBytes.secondHashFunction VerifierAndGoals.storedPublicFiles
      D run Zp Np cF x)
    (hB : ProofFile.baseOf Zp (ProofFile.pureSeat OnBytes.secondHashFunction Zp) = .ok B)
    {pub : ProofFile.InstPub} (hq : Scope.ReqPasses Zp pub)
    {link : Nat} (hl : link < 25) {s : First.S}
    (hr : Reach 0 (cF.blocksInOrder.map below) (ProofFile.startS Zp)
      (LPFK10.ixK10 link) (pub, s))
    (P : First.Close.Par) (s' : First.Close.Rec) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (hc : (First.Close.kind (Cl := ProofFile.Cl) P).decide (K9.recOf s) rs cols = .ok s') :
    ∃ p, firstClosingRecipe Zp B link P.k = some p ∧
      p.closed = some (shape s'.frame.rows.c) ∧
      OnBytes.Slice.ProxRun.OrderForm s'.frame.rows.c ∧
      (∀ v, Own.formFits s'.frame.rows.c v =
        (p.closed.map (fun sh => formFitsS sh v)).getD false) ∧
      (∀ v, Own.formFits (s'.frame.rows.c.fixLow [zeroE]) v =
        (p.closed.map (fun sh => formFitsS (sh.fixLow 1) v)).getD false) := by
  rw [firstClosingRecipe_reached h hB hq hl (reach_raw hr)]
  exact closing_kind_certificate P (K9.recOf s) s' rs cols
    (first_chain_closing_storeOrder h hl hr) hc

end FlashVerify.Lane.Prox.K12Shape
