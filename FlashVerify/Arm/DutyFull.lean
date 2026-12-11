import FlashVerify.Arm.DutyTop
import FlashVerify.Arm.DutyArmB
import FlashVerify.Arm.PiFile

/-!
# Arm ties: `theArmB` from the arm step's duty records

* `armDuty_printable`: the arm step's witness-format duties (`ArmStepDuty`) give the typed proof
  `π` (`toBPrfW … = some π`) and that it is `Printable` (`pi_of_file`).
* `hπw_of_file`: where the proof file `fB` is the file printed from that `π`
  (`⟨carrierOf root π, cfg, π's three plain parts⟩`), the parsed `πB` (`piBE fB = some πB`) is `π`
  (`piBE_fileOf`): this discharges `armBAt_of_duties`'s `hπw`.
* `theArmB_of_duties`: `armBAt_of_duties` composed with `theArmB_of_armBAt`, at the stored files.
  The instantiation (`G = letsThe.G Zk`, `c = cStored`, …) is passed as equations; the open facts
  are named premises: `hDP` (`DP = WholeD.of a₀ (Whole.of R₁ R₂ R₃)`), `hFd` (`runP = Fd.run`),
  `hc32` (`cStored.size = 32`), `hfB` (the proof file is the one printed from the witnesses' `π`).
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


open OnBytes.Prover.Print (carrierOf Printable RootsFit)
open TypedOracleCompiler.Joined (pls₁ pls₂ pls₃)

set_option quotPrecheck false in
local notation "WDe" => wholeDesc (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
  ByteArray.empty silP Fd.run
set_option quotPrecheck false in
local notation "TW " ρ:max w:max => toBPrfW (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2)
  (join₀ G.z₀.2) ByteArray.empty silP Fd.run (FlashVerify.Arm.ArmWit.pF w)
  (FlashVerify.Arm.ArmWit.pJ w) (FlashVerify.Arm.ArmWit.p3 w)
  (FlashVerify.Arm.ArmWit.tabs ((DPc).at frS.P.T.a) w)
  (FlashVerify.Arm.ArmWit.ext ((DPc).at frS.P.T.a)
    (wantsAll (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ) w) (FlashVerify.Arm.ArmWit.salt w)
  (FlashVerify.Arm.ArmWit.path w) (FlashVerify.Arm.ArmWit.tail w)
set_option quotPrecheck false in
local notation "FileOf " root:max cfg:max π:max => (⟨carrierOf (ckP .two) ((DPc).at frS.P.T.a)
  (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run root π, cfg, (pls₁ (WDe) π).1,
  (pls₂ (WDe) π).1, (pls₃ (WDe) π).1⟩ : FileIn)

/-- **`hπw` from the file** (`piBE_fileOf`): where the proof file `fB` is the one printed from the
`Printable` proof `π` the witnesses type (`TW ρ w`), the parsed proof `πB` is `π`. -/
theorem hπw_of_file (fB : FileIn) (root cfg : ByteArray) (w : FlashVerify.Arm.ArmWit)
    (ρ : Rho (QW).loc.shape) (π : OneProtocolProof 256 (WDe).batch) (πB : OneProtocolProof 256 (LVe).bat)
    (hR : RootsFit ((DPc).at frS.P.T.a)) (hw : (TW ρ w) = some π)
    (P : Printable (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty
      silP Fd.run cfg (sBG G) π)
    (hfB : fB = FileOf root cfg π)
    (hπ : piBE DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec fB = some πB) :
    (TW ρ w) = some πB := by
  subst hfB
  rw [piBE_fileOf G DK DPc runK Fd.run ds xs dec root cfg π hR P] at hπ
  obtain rfl := Option.some.inj hπ
  exact hw

set_option hygiene false in
set_option quotPrecheck false in
local notation "LinkS" => W4M.linkFF _ (hds ▸ Equiv.refl _) (PV.RunPure.Full.KAll DK DPc) c hc32
  (({} : PV.RunPure.Full.Turn).pdL (PV.RunArgsF.pdLOf FlashVerify.Contract.sevenStored))

-- Elaboration cost (docs/lanes/arm-ties-handoff.md): `subst` of the 16 stored-instantiation
-- equations hit the recursion and heartbeat limits in turn. Cause: `subst h` with `h : x = t` runs
-- `whnf t` first (Lean `substEq`), which evaluates the stored value; the size of the context was
-- not the cause. Fix, no raised limits: every equation is flipped to `t = x` before `subst`, and
-- the closing step runs in two small stages: (1) clear every hypothesis `h` does not mention,
-- then substitute only the small equations (`ds`, `xs`, `h₀`, `O`, `okS`, `sR`, `dK`, `dP`, `e`,
-- `fB`, `c`), so the link term is matched against `armBFullAllAt_of` while `G`, `DK`, `runK`,
-- `dec`, `sp` are still variables;
-- (2) substitute those five into the one small statement `key` and close by `theArmB`'s definition.
/-- **`theArmB = some true` from the arm step's duty records**: `armBAt_of_duties` composed with
`armBFullAllAt_of` (the general form of `theArmB_of_armBAt`); `hπw` is discharged by `hπw_of_file` (`pi_of_file` gives the typed,
`Printable` proof from `hd`). The stored instantiation is passed as equations (`hG` … `hfB₀`); the
open facts are `hDP`, `hFd`, `hc32` (public, (c)) and `hfB` (the file is the printed `π`, (b)). -/
theorem theArmB_of_duties (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (dK dP : Pd3) (O : ByteArray → ByteArray) (prompt output aux : List Token) (e : EntryIn)
    (fB : FileIn) (e₀ : EntryIn) (fB₀ : FileIn)
    -- the stored instantiation
    (hG : G = PV.Ride.letsThe.G FlashVerify.Contract.Zk) (hcS : c = FlashVerify.Contract.cStored)
    (hDK : DK = PV.Ride.letsThe.DK FlashVerify.Contract.Zk)
    (hrunK : runK = PV.Ride.letsThe.runK FlashVerify.Contract.Zk)
    (hdec : dec = PV.Ride.letsThe.dec FlashVerify.Contract.Zk)
    (hds : ds = PV.EntryFive.dsF) (hxs : xs = PV.EntryFive.xsF)
    (hh₀ : h₀ = _root_.Fmt.HO _root_.Fmt.oracle)
    (hsp : sp = PV.MFull.spI (PV.Ride.letsThe.it FlashVerify.Contract.Zk))
    (hokS : okS = PV.OkOwn.okOwnF) (hsR : sR = G.k.oneTime.binding.saltBytes)
    (hdK : dK = ({} : PV.RunPure.Full.Turn).dK (PV.RunArgsF.pd3At FlashVerify.Contract.sevenStored 4))
    (hdP : dP = ({} : PV.RunPure.Full.Turn).dP (PV.RunArgsF.pd3At FlashVerify.Contract.sevenStored 1))
    (hO : O = _root_.Fmt.oracle) (he : e = { e₀ with cfg := FlashVerify.Contract.cStored })
    (hfB₀ : fB = { fB₀ with cfg := FlashVerify.Contract.cStored })
    -- public facts (c)
    (hDP : PV.Ride.letsThe.DP FlashVerify.Contract.Zk = DPc)
    (hFd : PV.Ride.letsThe.runP FlashVerify.Contract.Zk = Fd.run) (hc32 : c.size = 32)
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
    (h4 : (runForests (K := Kb + 1) Fs (readsF Fs)).det (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR LinkS dK dP)) = true)
    -- the witnesses and the typed proof (b)
    (w : FlashVerify.Arm.ArmWit)
    (root : ByteArray) (hR : RootsFit ((DPc).at frS.P.T.a))
    (hfB : ∀ π : OneProtocolProof 256 (WDe).batch, (TW ρ w) = some π → fB = FileOf root w.cfg π)
    -- h1, h2, h5's records
    (P₁ : _root_.Fmt.Plan) (rs₁ : List _root_.Fmt.Round) (c₁ : _root_.Fmt.Chain)
    (ro₁ : Array ByteArray) (PS : _root_.Fmt.Plan) (rS : _root_.Fmt.Round) (rootsS : Array ByteArray)
    (F : OnBytes.Maker.Page.FileJ CVe .onl) (Q : FbIn 256 CVe .onl → Prop)
    (Qg : JoiningRoundQuery 256 CVe .onl → Prop) (cfgB : ByteArray)
    (XB : FlashVerify.Arm.BCtx) (plan : List FlashVerify.Arm.Slot)
    (hd : FlashVerify.Arm.ArmStepDuty (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR LinkS dK dP)) id Xin (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB Qg w
      (sBG G) cfgB (pAt (saltG G)).sMT (leavesOfCarrier fB.k) ρ XB plan)
    (hc : FlashVerify.Arm.ArmPublic (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR LinkS dK dP)) O P₁ F Q Qg rs₁ c₁ PS rS (sBG G) cfgB
      (pAt (saltG G)).sFS (wlOne frS.P.T.a) (listedOfCarrier frS.P.T.a fB.k) (RdEW (x, e.rcd) ρ) w ρ)
    (hb : FlashVerify.Arm.ArmFromChain (ckP .two) Kb (chalP .two Kb) frS.P.T.a R₁ R₂ R₃
      (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR LinkS dK dP)) O P₁ id Xin (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB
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
    FlashVerify.Contract.Ledger.theArmB prompt output aux e₀ fB₀ = some true := by
  obtain ⟨π, hw, -, -, -, -, P⟩ := FlashVerify.Arm.pi_of_file (ckP .two) ((DPc).at frS.P.T.a)
    (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run hR w.cfg (sBG G) w.pF w.pJ w.p3
    w.trees
    (FlashVerify.Arm.StoredZip.storedOf ((wantsAll (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ).zip w.leaves)) w.salt w.path w.run₁ w.ros₁ w.ros₂ w.ros₃ w.sO w.pl hd.sealEmpty hd.k₁ hd.k₂
    hd.k₃ hd.z₁ hd.z₂ hd.z₃ hd.zc hd.hans hd.hslot hd.hpath hd.hplaces hd.hsalt
  have hπw := hπw_of_file G DK a₀ R₁ R₂ R₃ runK Fd ds xs dec fB root w.cfg w ρ π πB hR hw P
    (hfB π hw) hπ
  have h := armBAt_of_duties G c DK a₀ R₁ R₂ R₃ runK Fd ds xs dec h₀ sp okS sR _ dK dP O
    prompt output aux e fB x πB hx hπ ρ rts ph Fs h3 h3n h3w h4 w hπw P₁ rs₁ c₁ ro₁ PS rS rootsS F
    Q Qg cfgB XB plan hd hc hb o₁ o₂ o₃ ws₁ ws₂ ws₃ V₁ e₁ e₂ s₃ e₃ S₁ S₂ S₃ tl₁ hd6 hc6 hb6
  clear hd hc hb hd6 hc6 hb6 h3 h3n h3w h4 hπ hπw hfB hw P hx x πB ρ rts ph Fs w root hR P₁ rs₁ c₁
    ro₁ PS rS rootsS F Q Qg cfgB o₁ o₂ o₃ ws₁ ws₂ ws₃ V₁ e₁ e₂ s₃ e₃ S₁ S₂ S₃ tl₁ π
  -- stage (1): the small equations, into a context of variables, equations and `h` only. Each
  -- equation is flipped to `t = x` first: `subst` on `x = t` runs `whnf t` before it looks for the
  -- variable, and on a stored value that `whnf` evaluates the stored data (the recursion-depth and
  -- heartbeat faults); on `t = x` it is `whnf x`, a variable, and returns at once.
  replace hds := hds.symm; replace hxs := hxs.symm; replace hh₀ := hh₀.symm; replace hO := hO.symm
  replace hokS := hokS.symm; replace hsR := hsR.symm; replace hdK := hdK.symm
  replace hdP := hdP.symm; replace he := he.symm; replace hfB₀ := hfB₀.symm
  replace hcS := hcS.symm
  subst hds hxs hh₀ hO hokS hsR hdK hdP he hfB₀ hcS
  have key := PV.RunPure.Full.armBFullAllAt_of {} G sp _root_.Fmt.oracle FlashVerify.Contract.cStored
    FlashVerify.Contract.sevenStored DK _ runK _ dec a₀ (OnBytes.Three.Whole.of R₁ R₂ R₃) Fd hDP hFd
    hc32 prompt output aux e₀ fB₀ h
  clear h
  -- stage (2): the stored `G`, `DK`, `runK`, `dec`, `sp`, into `key` alone
  replace hG := hG.symm; replace hDK := hDK.symm; replace hrunK := hrunK.symm
  replace hdec := hdec.symm; replace hsp := hsp.symm
  subst hG hDK hrunK hdec hsp
  exact key

end Duties
end LPFD.Full
