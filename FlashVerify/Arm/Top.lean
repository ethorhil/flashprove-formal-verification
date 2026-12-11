import Johnson.Goal.Tie.RunPureFull
import FlashVerify.Arm.AtFull

/-!
# Arm ties: the proof arm from `verifyBSX`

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


/-- **The proof arm from `verifyBSX`** (`armBAt_of` + `armBET_eq_verifyBSX`): an instance, a parsed
proof string and `verifyBSX` true at the whole file's arguments under the executable's family give
`armBAt = some true`. With `verifyBSX_of_parts`, `armB_of_run`'s body is its six facts. -/
theorem armBAt_of_verify (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (hx : Flat.buildReq (prompt, output) aux = some x)
    (hπ : piBE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec fB = some πB)
    (hv : (verifyBSX (pAt (saltG G)).sMT (pAt (saltG G)).sFS Tag.onl
        (wholeDesc (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty
          silP runP).batch
        (lessWhole (ckP .two) Kb (chalP .two Kb) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty)
        (wlOne (DP.at frS.P.T.a).a) (nOpenW (DP.at frS.P.T.a)) (maxDepthW (DP.at frS.P.T.a))
        (SCode.emb _ (scWhole (saltG G) (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty)) id (fun a : XF × RecFull => some (some a.1, PV.Front.r0Full, PV.Front.r0Full))
        (TypedOracleCompiler.Run.PQ.bodyS frS.P.T.a (saltG G)).embE (sBG G).logLeaves
        (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) (x, e.rcd) πB
        (ownOfCarrier (DP.at frS.P.T.a) fB.k) (listedOfCarrier (DP.at frS.P.T.a).a fB.k)
        (fun _ ρ _ => rdWhole (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty ρ)
        (fun _ ρ => rdEWhole (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
          ByteArray.empty ρ)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true) :
    armBAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB =
      some true :=
  armBAt_of G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB x πB
    hx hπ (by
      rw [VerifiableInference.OnPublicFiles.SlotsBehindCutD.armBET_eq_verifyBSX]
      exact hv)

set_option quotPrecheck false in
local notation "QW" => (wholeDesc (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
  ByteArray.empty silP runP).batch
set_option quotPrecheck false in
local notation "SLW" => lessWhole (ckP .two) Kb (chalP .two Kb) (DP.at frS.P.T.a) (front₀ G.z₀.2)
  (join₀ G.z₀.2) ByteArray.empty
set_option quotPrecheck false in
local notation "RdW" => (fun (_ : XF × RecFull) ρ (_ : Plains (QW).loc.shape) => rdWhole (ckP .two)
  (DP.at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ)
set_option quotPrecheck false in
local notation "RdEW" => (fun (_ : XF × RecFull) ρ => rdEWhole (ckP .two) (DP.at frS.P.T.a)
  (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty ρ)
set_option quotPrecheck false in
local notation "EmbS" => SCode.emb _ (scWhole (saltG G) (ckP .two) (DP.at frS.P.T.a) (front₀ G.z₀.2)
  (join₀ G.z₀.2) ByteArray.empty)
set_option quotPrecheck false in
local notation "EmbE" => (TypedOracleCompiler.Run.PQ.bodyS frS.P.T.a (saltG G)).embE

/-- **The proof arm from the six facts** (`verifyBSX_of_parts` + `armBAt_of_verify`):
`armB_of_run`'s body owes exactly h1 (chain replay, A5b `whole_line`), h2 (strict), h3/h3n/h3w/h4
(forests), h5 (`reqPart`), h6 (`accept`: `accept_of_runs`). -/
theorem armBAt_of_six (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (prompt output aux : List Token) (e : EntryIn) (fB : FileIn)
    (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (hx : Flat.buildReq (prompt, output) aux = some x)
    (hπ : piBE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec fB = some πB)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape) (ph : Phase 256)
    (Fs : List (Forest 256 CVe))
    (h1 : (chainBX Tag.onl (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2)
      ((fun a : XF × RecFull => some (some a.1, PV.Front.r0Full, PV.Front.r0Full)) (x, e.rcd))
      πB.salt πB.rtreq (QW).loc.shape (QW).ann SLW id 0 .first πB.roots πB.plains).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = some (ρ, rts, ph))
    (h2 : strictBBX (pAt (saltG G)).sMT (pAt (saltG G)).sFS QW SLW (wlOne (DP.at frS.P.T.a).a)
      (sBG G).logLeaves πB (ownOfCarrier (DP.at frS.P.T.a) fB.k)
      (listedOfCarrier (DP.at frS.P.T.a).a fB.k)
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts ph
      = true)
    (h3 : forestsOfX QW SLW (wlOne (DP.at frS.P.T.a).a) EmbS EmbE
      (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (h3n : (flatF Fs).length ≤ nOpenW (DP.at frS.P.T.a))
    (h3w : (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepthW (DP.at frS.P.T.a)))
      = true)
    (h4 : (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true)
    (h5 : (reqPart (K := Kb + 1) (L := CVe) (sBG G).logLeaves πB ph).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true)
    (h6 : (QW).loc.accept (x, e.rcd) ((wlOne (DP.at frS.P.T.a).a).build fun p => (πB.ext p).map
      Opening.sym) (mkTrX (QW).loc.shape (QW).ann SLW rts πB.plains ρ πB.opens) = true) :
    armBAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB =
      some true :=
  armBAt_of_verify G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O prompt output aux e fB
    x πB hx hπ (FlashVerify.Arm.verifyBSX_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ h1 h2 h3 h3n h3w h4 h5 h6)

end At
end LPFD.Full
