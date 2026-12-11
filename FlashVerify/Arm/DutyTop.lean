import FlashVerify.Arm.StepDuty
import FlashVerify.Arm.Top

/-!
# Arm ties: `armBAt = some true` from the arm step's duty records

`armBAt_of_duties`: `armBAt_of_six` (`Arm/Top.lean`) at its concrete `QW`/`SLW`, with h1, h2, h5
from `armDuty_bridge` (records `ArmStepDuty` (a), `ArmPublic` (c), `ArmFromChain` (b)) and h6 from
`armDuty_accept` (records `ArmStepDuty6` (a), `ArmPublic6` (c), `ArmFromChain6` (b)). The forests
h3/h3n/h3w/h4 stay named inputs. Further inputs:
* `DP = WholeD.of a₀ (Whole.of R₁ R₂ R₃)` is taken as the file's data (`DP.at frS.P.T.a` is then
  `WholeD.of frS.P.T.a …` by `rfl`), and the run check is the file description's (`runP := Fd.run`): public facts (c);
* `hπw`: the parsed proof `πB` is the one typed from the witnesses (`toBPrfW … = some πB`), (b):
  `armDuty_pi` gives such a `π`; the parsed file is `carrierOf root π` (PiFile route, step 3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (SOf)
open PV.EntryFive
open OnBytes.Maker.Page (Pd3)

section Duties
variable (G : FilesParameters XF RecFull) (c : ByteArray) (DK : WholeD)
  (a₀ : ℕ) (R₁ R₂ R₃ : OnBytes.Params.Rounds)
  (runK : RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (Fd : VerifiableInference.Desc.FileDescription (XF × RecFull))
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → _root_.Fmt.View → Bool)

set_option quotPrecheck false in
local notation "DPc" => OnBytes.Maker.WholeD.of a₀ (OnBytes.Three.Whole.of R₁ R₂ R₃)
set_option quotPrecheck false in
local notation "Kb" => KF DK DPc
set_option quotPrecheck false in
local notation "CKe" => ckP _root_.Fmt.Fld.two
set_option quotPrecheck false in
local notation "LKs" => linkProtocolOfRoundData CKe ds frS.P.T.a xs dec
set_option quotPrecheck false in
local notation "ALs" => _root_.Run.Twin.allLo (SOf CKe ds)
set_option quotPrecheck false in
local notation "LVe" => LvOf DK DPc runK Fd.run G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "ATe" => aTOf DK DPc runK Fd.run G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "CVe" => carrierV LVe (List Bool) ATe ALs
set_option quotPrecheck false in
local notation "Pe" => PV.MFull.prepF DK DPc runK Fd.run G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs (saltG G)
set_option quotPrecheck false in
local notation "Fq" => PV.MFull.famFQ DK DPc runK Fd.run G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs
set_option quotPrecheck false in
local notation "Bq" => W4M.shoutAt (PV.MFull.bkF DK DPc runK Fd.run G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs Kb PV.SerReq.sXF (serLAt ds))
set_option quotPrecheck false in
local notation "QW" => (wholeDesc (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
  ByteArray.empty silP Fd.run).batch
set_option quotPrecheck false in
local notation "SLW" => lessWhole (ckP .two) Kb (chalP .two Kb) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
  (join₀ G.z₀.2) ByteArray.empty
set_option quotPrecheck false in
local notation "RdW" => (fun (_ : XF × RecFull) ρ (_ : Plains (QW).loc.shape) => rdWhole (ckP .two)
  ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ)
set_option quotPrecheck false in
local notation "RdEW" => (fun (_ : XF × RecFull) ρ => rdEWhole (ckP .two) ((DPc).at frS.P.T.a)
  (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ)
set_option quotPrecheck false in
local notation "EmbS" => SCode.emb _ (scWhole (saltG G) (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
  (join₀ G.z₀.2) ByteArray.empty)
set_option quotPrecheck false in
local notation "EmbE" => (TypedOracleCompiler.Run.PQ.bodyS frS.P.T.a (saltG G)).embE
set_option quotPrecheck false in
local notation "Xin" => (fun a : XF × RecFull => some (some a.1, PV.Front.r0Full, PV.Front.r0Full))

/-- **The proof arm from the arm step's duty records** (`armBAt_of_six` at its concrete `QW`/`SLW`):
h1, h2, h5 by `armDuty_bridge`, h6 by `armDuty_accept`; the forests h3/h3n/h3w/h4 are inputs. -/
theorem armBAt_of_duties (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (hx : Flat.buildReq (prompt, output) aux = some x)
    (hπ : piBE DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec fB = some πB)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape) (ph : Phase 256)
    (Fs : List (Forest 256 CVe))
    -- the forests (named inputs)
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (h3n : (flatF Fs).length ≤ nOpenW ((DPc).at frS.P.T.a))
    (h3w : (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepthW ((DPc).at frS.P.T.a)))
      = true)
    (h4 : (runForests (K := Kb + 1) Fs (readsF Fs)).det (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true)
    -- the witnesses and the typed proof (b)
    (w : FlashVerify.Arm.ArmWit)
    (hπw : toBPrfW (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP
      Fd.run w.pF w.pJ w.p3 (w.tabs ((DPc).at frS.P.T.a)) (w.ext ((DPc).at frS.P.T.a)
        (wantsAll (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ)) w.salt w.path
      w.tail = some πB)
    -- h1, h2, h5's records
    (P₁ : _root_.Fmt.Plan) (rs₁ : List _root_.Fmt.Round) (c₁ : _root_.Fmt.Chain)
    (ro₁ : Array ByteArray) (PS : _root_.Fmt.Plan) (rS : _root_.Fmt.Round) (rootsS : Array ByteArray)
    (F : OnBytes.Maker.Page.FileJ CVe .onl) (Q : FbIn 256 CVe .onl → Prop)
    (Qg : JoiningRoundQuery 256 CVe .onl → Prop) (cfgB : ByteArray)
    (XB : FlashVerify.Arm.BCtx) (plan : List FlashVerify.Arm.Slot)
    (hd : FlashVerify.Arm.ArmStepDuty (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) id Xin (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB Qg w
      (sBG G) cfgB (pAt (saltG G)).sMT (leavesOfCarrier fB.k) ρ XB plan)
    (hc : FlashVerify.Arm.ArmPublic (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) O P₁ F Q Qg rs₁ c₁ PS rS (sBG G) cfgB
      (pAt (saltG G)).sFS (wlOne frS.P.T.a) (listedOfCarrier frS.P.T.a fB.k) (RdEW (x, e.rcd) ρ) w ρ)
    (hb : FlashVerify.Arm.ArmFromChain (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) O P₁ id Xin (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB
      (ρ, rts, ph) rs₁ c₁ ro₁ PS rS rootsS w)
    -- h6's records
    (o₁ : TypedOracleCompiler.Joined.Out 256 (chainsOf (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
      (join₀ G.z₀.2) ByteArray.empty).c₁)
    (o₂ : TypedOracleCompiler.Joined.Out 256 (chainsOf (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
      (join₀ G.z₀.2) ByteArray.empty).c₂)
    (o₃ : TypedOracleCompiler.Joined.Out 256 (chainsOf (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
      (join₀ G.z₀.2) ByteArray.empty).c₃)
    (ws₁ ws₂ ws₃ : List FlashVerify.Compose.BWit) (V₁ : List _root_.Fmt.RoundView)
    (e₁ : Fd.S₁) (e₂ : Fd.S₂) (s₃ e₃ : Fd.S₃) (S₁ S₂ S₃ : FlashVerify.Arm.ChainSlots)
    (tl₁ : List _root_.Fmt.DeclaredRound)
    (hd6 : FlashVerify.Arm.ArmStepDuty6 (ckP .two) frS.P.T.a R₁ R₂ R₃ (front₀ G.z₀.2) (join₀ G.z₀.2)
      ByteArray.empty silP Fd o₁ o₂ o₃ πB ((wlOne frS.P.T.a).build fun p => (πB.ext p).map Opening.sym) (x, e.rcd) w ws₁ ws₂ ws₃ V₁ S₁ S₂ S₃)
    (hc6 : FlashVerify.Arm.ArmPublic6 frS.P.T.a R₁ R₂ R₃ Fd tl₁ S₁ S₂ S₃)
    (hb6 : FlashVerify.Arm.ArmFromChain6 (ckP .two) frS.P.T.a R₁ R₂ R₃ (front₀ G.z₀.2)
      (join₀ G.z₀.2) ByteArray.empty Fd (ρ, rts, ph) o₁ o₂ o₃ (x, e.rcd) w ws₁ ws₂ ws₃ V₁ e₁ e₂ s₃
      e₃ S₁ S₂ S₃) :
    armBAt G c DK DPc runK Fd.run ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB =
      some true := by
  obtain ⟨h1, h2, h5⟩ := FlashVerify.Arm.armDuty_bridge (ckP .two) Kb (chalP .two Kb) frS.P.T.a
    R₁ R₂ R₃ (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) O P₁ id Xin (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd)
    w πB (ρ, rts, ph) hπw rs₁ c₁ ro₁ PS rS rootsS F Q Qg (sBG G) cfgB (pAt (saltG G)).sMT
    (pAt (saltG G)).sFS (leavesOfCarrier fB.k) (wlOne frS.P.T.a) (listedOfCarrier frS.P.T.a fB.k)
    (RdEW (x, e.rcd) ρ) XB plan hd hc hb
  obtain ⟨h6, -⟩ := FlashVerify.Arm.armDuty_accept (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
    (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd (ρ, rts, ph) o₁ o₂ o₃ πB ((wlOne frS.P.T.a).build fun p => (πB.ext p).map Opening.sym) (x, e.rcd) w
    hπw hd.sealEmpty ws₁ ws₂ ws₃ V₁ e₁ e₂ s₃ e₃ S₁ S₂ S₃ tl₁ hd6 hc6 hb6
  exact armBAt_of_six G c DK DPc runK Fd.run ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux
    e fB x πB hx hπ ρ rts ph Fs h1 h2 h3 h3n h3w h4 h5 h6

end Duties
end LPFD.Full
