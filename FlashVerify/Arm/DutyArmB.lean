import FlashVerify.Arm.AtFull
import FlashVerify.Contract.Ledger

/-!
# Arm ties: `theArmB` from `armBAt` at the file's data

`armBFullAllAt_of` (generic over the files and the oracle): where the proof data `DP` is
`WholeD.of a₀ W` and the proof run `runP` is a file description's `Fd.run`, `armBAt` at those (the
form `armBAt_of_duties` concludes) gives `armBFullAllAt = some true` (`armBFullAllAt_eq`).
`theArmB_of_armBAt`: the same at the stored files (`Ledger.theArmB`), by `exact`. Public facts (c):
`hDP`, `hFd`, `hc` (`cStored.size = 32`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PV.RunPure.Full
open VerifiableInference VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FileIn EntryIn FastSteps)
open OnBytes.Flat (RecFull)
open _root_.Iop (Dig)

/-- **`armBFullAllAt` from `armBAt` at `DP = WholeD.of a₀ W`, `runP = Fd.run`.** -/
theorem armBFullAllAt_of (τ : Turn) (G : OnBytes.Flat.FilesParameters LPFD.Full.XF RecFull)
    (sp : LPFD.Full.XF → ByteArray × ByteArray) (O : ByteArray → ByteArray) (c : ByteArray)
    (seven : List ByteArray) (DK DP : OnBytes.Maker.WholeD) (runK : LPFD.Full.RunKF)
    (runP : LPFD.Full.RunPF) (dec : RecFull × RecFull → _root_.Fmt.View → Bool)
    (a₀ : ℕ) (W : OnBytes.Three.Whole) (Fd : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull))
    (hDP : DP = OnBytes.Maker.WholeD.of a₀ W) (hFd : runP = Fd.run) (hc : c.size = 32)
    (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (h : LPFD.Full.armBAt G c DK (OnBytes.Maker.WholeD.of a₀ W) runK Fd.run PV.EntryFive.dsF
        PV.EntryFive.xsF dec (_root_.Fmt.HO O) sp PV.OkOwn.okOwnF G.k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (KAll DK (OnBytes.Maker.WholeD.of a₀ W)) c hc
          (τ.pdL (PV.RunArgsF.pdLOf seven)))
        (τ.dK (PV.RunArgsF.pd3At seven 4)) (τ.dP (PV.RunArgsF.pd3At seven 1)) O
        prompt output aux { e with cfg := c } { fB with cfg := c } = some true) :
    armBFullAllAt τ G sp O c seven DK DP runK runP dec prompt output aux e fB = some true := by
  subst hDP hFd
  rw [armBFullAllAt_eq τ G sp O c seven DK _ runK _ dec hc]
  exact h

end PV.RunPure.Full

namespace FlashVerify.Contract.Ledger
open FlashVerify.Contract
open VerifiableInference (Token)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FileIn EntryIn)
open OnBytes.Flat (RecFull)

/-- **`theArmB = some true`** from `armBAt` at the stored files, where the stored proof data is
`WholeD.of a₀ W` (`hDP`) and the stored proof run is `Fd.run` (`hFd`). -/
theorem theArmB_of_armBAt (a₀ : ℕ) (W : OnBytes.Three.Whole)
    (Fd : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull))
    (hDP : PV.Ride.letsThe.DP Zk = OnBytes.Maker.WholeD.of a₀ W)
    (hFd : PV.Ride.letsThe.runP Zk = Fd.run) (hc : cStored.size = 32)
    (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (h : LPFD.Full.armBAt (PV.Ride.letsThe.G Zk) cStored (PV.Ride.letsThe.DK Zk)
        (OnBytes.Maker.WholeD.of a₀ W) (PV.Ride.letsThe.runK Zk) Fd.run PV.EntryFive.dsF
        PV.EntryFive.xsF (PV.Ride.letsThe.dec Zk) (_root_.Fmt.HO _root_.Fmt.oracle)
        (PV.MFull.spI (PV.Ride.letsThe.it Zk)) PV.OkOwn.okOwnF
        (PV.Ride.letsThe.G Zk).k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (PV.RunPure.Full.KAll (PV.Ride.letsThe.DK Zk) (OnBytes.Maker.WholeD.of a₀ W))
          cStored hc (({} : PV.RunPure.Full.Turn).pdL (PV.RunArgsF.pdLOf sevenStored)))
        (({} : PV.RunPure.Full.Turn).dK (PV.RunArgsF.pd3At sevenStored 4))
        (({} : PV.RunPure.Full.Turn).dP (PV.RunArgsF.pd3At sevenStored 1)) _root_.Fmt.oracle
        prompt output aux { e with cfg := cStored } { fB with cfg := cStored } = some true) :
    theArmB prompt output aux e fB = some true :=
  PV.RunPure.Full.armBFullAllAt_of {} (PV.Ride.letsThe.G Zk) (PV.MFull.spI (PV.Ride.letsThe.it Zk))
    _root_.Fmt.oracle cStored sevenStored (PV.Ride.letsThe.DK Zk) (PV.Ride.letsThe.DP Zk)
    (PV.Ride.letsThe.runK Zk) (PV.Ride.letsThe.runP Zk) (PV.Ride.letsThe.dec Zk) a₀ W Fd hDP hFd hc
    prompt output aux e fB h

end FlashVerify.Contract.Ledger
