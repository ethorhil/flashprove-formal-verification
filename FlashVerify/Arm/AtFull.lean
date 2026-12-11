import Johnson.Goal.Tie.RunPureFull
import FlashVerify.Arm.Parts

/-!
# Arm ties, piece A2: the executable's arm entries down to `armBET` / `armTET` / `armLE`

`PV.RunPure.Full.armBFullAllAt` checks `c.size = 32` and calls `LPFD.Full.armBAt`, which builds the
instance `x` (`Flat.buildReq`), parses the proof string `πB` (`piBE`) and runs `armBET` at the
family `famFQ … (prepF …)` (`famBound_eq`). Likewise for the key arm (`piTE`, `armTET`) and the link
arm (`piLE`, `armLE`). Each lemma below says: the inner arm's `true` gives the entry's `some true`.
No premise; by unfolding. The family is written as `Fq … (Pe …)`, upstream's own notation.
-/

set_option autoImplicit false

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (SOf)
open PV.EntryFive
open OnBytes.Maker.Page (Pd3)

section At
variable (G : FilesParameters XF RecFull) (c : ByteArray) (DK DP : WholeD)
  (runK : RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (runP : XF × RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → _root_.Fmt.View → Bool)

set_option quotPrecheck false in
local notation "Kb" => KF DK DP
set_option quotPrecheck false in
local notation "CKe" => ckP _root_.Fmt.Fld.two
set_option quotPrecheck false in
local notation "LKs" => linkProtocolOfRoundData CKe ds frS.P.T.a xs dec
set_option quotPrecheck false in
local notation "ALs" => _root_.Run.Twin.allLo (SOf CKe ds)
set_option quotPrecheck false in
local notation "LVe" => LvOf DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "ATe" => aTOf DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "CVe" => carrierV LVe (List Bool) ATe ALs
set_option quotPrecheck false in
local notation "Pe" => PV.MFull.prepF DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs (saltG G)
set_option quotPrecheck false in
local notation "Fq" => PV.MFull.famFQ DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs
set_option quotPrecheck false in
local notation "Bq" => W4M.shoutAt (PV.MFull.bkF DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs Kb PV.SerReq.sXF (serLAt ds))

/-- **A2 (proof arm).** An instance, a parsed proof string and `armBET` at the executable's family
give `armBAt = some true`. -/
theorem armBAt_of (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (hx : Flat.buildReq (prompt, output) aux = some x)
    (hπ : piBE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec fB = some πB)
    (hv : armBET DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec Kb (saltG G)
      PV.Front.r0Full (pAt (saltG G))
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) x e fB πB = true) :
    armBAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB =
      some true := by
  unfold armBAt
  simp only [hx, hπ, Option.map_some]
  rw [← hv]
  rfl

/-- **A2 (key arm).** A parsed key string and `armTET` at the executable's family give
`armTAt = some true`. -/
theorem armTAt_of (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (cm : Dig 256) (rcd : RecFull) (fT : FileIn)
    (πT : OneProtocolProof 256 (batTV LVe ATe))
    (hπ : piTE DK DP runK runP G.rec₀ G.z₀.2 (sTG G) (sBG G) G.early ds xs dec fT = some πT)
    (hv : armTET DK DP runK runP G.rec₀ G.z₀.2 (sTG G) (sBG G) G.early ds xs dec Kb (saltG G)
      (pAt (saltG G))
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) cm rcd fT πT = true) :
    armTAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O cm rcd fT = some true := by
  unfold armTAt
  simp only [hπ, Option.map_some]
  rw [← hv]
  rfl

end At
end LPFD.Full

namespace PV.RunPure.Full
open VerifiableInference VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FileIn EntryIn FastSteps)
open OnBytes.Flat (RecFull)
open _root_.Iop (Dig)

variable (τ : Turn) (G : OnBytes.Flat.FilesParameters LPFD.Full.XF RecFull)
  (sp : LPFD.Full.XF → ByteArray × ByteArray) (O : ByteArray → ByteArray) (c : ByteArray)
  (seven : List ByteArray) (DK DP : OnBytes.Maker.WholeD) (runK : LPFD.Full.RunKF)
  (runP : LPFD.Full.RunPF) (dec : RecFull × RecFull → _root_.Fmt.View → Bool)

/-- **A2 (entry).** At a 32-byte `c`, `armBFullAllAt` is `armBAt` at the arguments it passes. -/
theorem armBFullAllAt_eq (hc : c.size = 32) (prompt output aux : List Token) (e : EntryIn)
    (fB : FileIn) :
    armBFullAllAt τ G sp O c seven DK DP runK runP dec prompt output aux e fB =
      LPFD.Full.armBAt G c DK DP runK runP PV.EntryFive.dsF PV.EntryFive.xsF dec
        (_root_.Fmt.HO O) sp
        PV.OkOwn.okOwnF G.k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (KAll DK DP) c hc (τ.pdL (PV.RunArgsF.pdLOf seven)))
        (τ.dK (PV.RunArgsF.pd3At seven 4)) (τ.dP (PV.RunArgsF.pd3At seven 1)) O
        prompt output aux { e with cfg := c } { fB with cfg := c } := by
  unfold armBFullAllAt
  rw [dif_pos hc]

/-- **A2 (key arm entry).** At a 32-byte `c`, `armTFullAllAt` is `armTAt` at the arguments it passes. -/
theorem armTFullAllAt_eq (hc : c.size = 32) (cm : Dig 256) (rcd : RecFull) (fT : FileIn) :
    armTFullAllAt τ G sp O c seven DK DP runK runP dec cm rcd fT =
      LPFD.Full.armTAt G c DK DP runK runP PV.EntryFive.dsF PV.EntryFive.xsF dec
        (_root_.Fmt.HO O) sp
        PV.OkOwn.okOwnF G.k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (KAll DK DP) c hc (τ.pdL (PV.RunArgsF.pdLOf seven)))
        (τ.dK (PV.RunArgsF.pd3At seven 4)) (τ.dP (PV.RunArgsF.pd3At seven 1)) O
        cm rcd { fT with cfg := c } := by
  unfold armTFullAllAt
  rw [dif_pos hc]

end PV.RunPure.Full

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sT sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **A2 (proof arm, inside).** `armBET` is `verifyBSX` at the whole proof file's arguments, under F.
By `armBET_eq` and unfolding `armBE`, `verifyWholeX`. -/
theorem armBET_eq_verifyBSX (r₀ : (LV).Rec) (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (x : X) (e : EntryIn) (fB : FileIn) (πB : OneProtocolProof 256 (LV).bat) :
    armBET DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x e fB πB =
      (verifyBSX p.sMT p.sFS Tag.onl
        (wholeDesc (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silP runP).batch
        (lessWhole (ckP .two) K (chalP .two K) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty)
        (wlOne (DP.at frS.P.T.a).a) (nOpenW (DP.at frS.P.T.a)) (maxDepthW (DP.at frS.P.T.a))
        (SCode.emb _ (scWhole salt (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP)
          ByteArray.empty)) id (fun a : X × RecFull => some (some a.1, r₀, r₀))
        (bodyS frS.P.T.a salt).embE sB.logLeaves
        (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB
        (ownOfCarrier (DP.at frS.P.T.a) fB.k) (listedOfCarrier (DP.at frS.P.T.a).a fB.k)
        (fun _ ρ _ => rdWhole (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty ρ)
        (fun _ ρ => rdEWhole (ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty ρ)).det F := by
  rw [armBET_eq]
  rfl

/-- **A2 (key arm, inside).** `armTET` is `verifyBSX` at the whole key file's arguments, under F. -/
theorem armTET_eq_verifyBSX (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (cm : Dig 256) (rcd : RecFull) (fT : FileIn) (πT : OneProtocolProof 256 (batTV LV AT)) :
    armTET DK DP runK runP rK rP sT sB early ds xs dec K salt p F cm rcd fT πT =
      (verifyBSX p.sMT p.sFS Tag.test
        (wholeDesc (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty silK runK).batch
        (lessWhole (ckP .two) K (chalP .two K) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty)
        (wlOne (DK.at frS.P.T.a).a) (nOpenW (DK.at frS.P.T.a)) (maxDepthW (DK.at frS.P.T.a))
        (SCode.emb _ (scWhole salt (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK)
          ByteArray.empty)) id (fun _ => none)
        (bodyS frS.P.T.a salt).embE sT.logLeaves
        (cm :: codeA (v := frS.P.v) (s := 1) rcd.2) rcd πT
        (ownOfCarrier (DK.at frS.P.T.a) fT.k) (listedOfCarrier (DK.at frS.P.T.a).a fT.k)
        (fun _ ρ _ => rdWhole (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty ρ)
        (fun _ ρ => rdEWhole (ckP .two) (DK.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty ρ)).det F := by
  rw [armTET_eq]
  rfl

end VerifiableInference.OnPublicFiles.SlotsBehindCutD
