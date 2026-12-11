import Johnson.Goal.Tie.RunPureFull
import Johnson.RunOne.StrictLinkWL
import Johnson.RunOne.AskShellLaws
import OnBytes.Maker.ListedStepsLaws
import OnBytes.TypedOracleCompiler.Compile.Batch.LessWireLaws
import FlashVerify.Arm.Parts
import FlashVerify.Contract.Ledger

/-!
# Arm ties, seat L: the link arm's A1/A2 (`theArmL` down to B's six checks)

The link arm `armLE` runs upstream's `stagesWL` (one chain at `.link`, under `Ask.runOk`, then the
fourteen lines `behindSteps`). This file shows, **with no premise**, that it is exactly the proof
arm's verifier `verifyBSX` at the link's own arguments (`stagesWL_eq_verifyBSX`): the runner's value
is `.det F` (`Ask.runOk_fst`), the chain over full wire records is `chainBX` over `lessS` of them
(`chainBX_eq`), and the fourteen lines say yes just where `strictBBL && afterBOL` does
(`behindSteps_yes`, `strictBBX_eq`, `afterBOX_eq`). So B's `verifyBSX_of_parts` and every X-form
lemma of seat B (ForestOwn, ForestFrom, Forest, ForestBounds G part, Req G part) apply to L as they
stand, at `sl := lessS _ _ shW`.

* `stagesWL_eq_verifyBSX`: the equation (generic over the letters `C ds a xs dec K chal L …`).
* `reqPart_none`: where the chain's phase has no slot value the request part says yes. L's chain
  ends in a local phase (upstream `chain_one`: `.loc v'`), so L's check 5 is free.
* `assembleW_req`: the entry string (`piLE` is `assembleW`) has slot 0, no path, no slot salt, and its
  salt is the run value's bits.
* `stagesWL_of_parts` (**A1-L**): the six checks (five, with the phase) give the link arm's yes.
* `armLE_eq_verifyBSX`, `armLAt_of`, `armLFullAllAt_eq`, `armLFullAllAt_of`, `theArmL_of_armLAt`
  (**A2-L**): the executable's entry down to `armLE`, and `armLE` as `verifyBSX`.

Premises: none in the equations. `theArmL_of_armLAt`'s `hc : cStored.size = 32` is (c), closed at the stored
files by `Front.cStoredSize`. The six facts of `stagesWL_of_parts` are its decomposition, owed by later L
pieces (see `docs/lanes/arm-l.md` §2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm

open TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop Rom
open _root_.Compile
open _root_.Iop hiding BatchProtocol

/-- **The request part at a phase with no slot value says yes.** -/
theorem reqPart_none {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X} {Y : Type}
    {E : ExtSpec} {Q : BatchInteractiveOracleProof Y E} (g : Fam (typedOracleFamily lam K L))
    (d : ℕ) (π : OneProtocolProof lam Q) (ph : Phase lam) (h : ph.slotVal = none) :
    (reqPart (K := K) (L := L) d π ph).det g = true := by
  unfold reqPart
  rw [h]
  rfl

end FlashVerify.Arm

noncomputable section

namespace Johnson.RunOne.StrictW

open Rom Prob _root_.Compile TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open TypedOracleCompiler.Run.PQ (wqX SOf)
open _root_.Run.PQ (View SgX weX CK XO)
open _root_.Run (bytesToBits)
open TypedOracleCompiler.Slice
open OnBytes.Flat (linkSkeletonOfRoundData linkProtocolOfRoundData)
open OnBytes.Maker (Steps behindSteps)
open Johnson.RunOne.StrictB

section
variable (C : CK) (ds : List PQ.RD) (a : ℕ) (xs : List XO) {X : Type} (dec : X → View → Bool)

/-- **The entry string's request fields.** Where `assembleW` (which `piLE` is) gives `π`: slot 0, no
path, no slot salt, and the salt is the bits of the run value that was read. By unfolding. -/
theorem assembleW_req (cfg : ByteArray) (o : _root_.Fmt.ChainOut) (tab tx : Tab)
    (π : OneProtocolProof 256 (linkSkeletonOfRoundData C ds a xs dec).up)
    (h : assembleW C ds a xs dec cfg o tab tx = some π) :
    π.slot = 0 ∧ π.path = [] ∧ π.rsalt = [] ∧ ∃ run, o.run = some run ∧ π.salt = bytesToBits run := by
  unfold assembleW at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, _, by assumption, rfl⟩
  · cases h

variable (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
variable {I XC : Type} (L : BatchProtocolWithLeafBody I XC) (sMT sFS : ℕ)
  (embS : (p : OPos (linkSkeletonOfRoundData C ds a xs dec).up.loc.shape) →
    OSym (linkSkeletonOfRoundData C ds a xs dec).up.loc.shape p → Body L)
  (embP : PlainPart (linkSkeletonOfRoundData C ds a xs dec).up.loc.shape
      (linkSkeletonOfRoundData C ds a xs dec).up.ann →
    PlainPart (shapeOf L .link) (annOf L .link))
  (xin : X → Option XC) (embE : (twoExternalStrings (2 ^ a) SgX).Sym → Body L) (depthReq : ℕ)

set_option quotPrecheck false in
local notation "QL" => (linkSkeletonOfRoundData C ds a xs dec).up
set_option quotPrecheck false in
local notation "SLL" => TypedOracleCompiler.Compile.Batch.lessS _ _ (shW C ds a xs dec K chal)

/-- **The link arm is `verifyBSX`.** The yes of `stagesWL`'s fourteen lines is the value, under
`F`, of the proof arm's verifier over the lesser wire records `lessS shW`, at the link's tag, wiring,
bounds, own and listed places and read lists. No premise. -/
theorem stagesWL_eq_verifyBSX
    (F : Fam (TypedOracleCompiler.Compile.Batch.typedOracleFamily 256 (K + 1) L))
    (cms : List (Dig 256)) (x : X) (π : OneProtocolProof 256 QL) (tab tx : Tab) :
    ((stagesWL C ds a xs dec K chal L sMT sFS embS embP xin embE depthReq F cms x π tab tx).map
        Steps.yes).getD false =
      (TypedOracleCompiler.Compile.Batch.verifyBSX (K := K + 1) (L := L) sMT sFS .link QL SLL
        (weXL a []).less (nOpenW ds xs) (maxDepthW ds a) embS embP xin embE depthReq cms x π
        (ownW ds tab) (listedOfTx a tx) (mkRdWL C ds a xs dec K chal)
        (lstW C ds a xs dec)).det F := by
  unfold stagesWL TypedOracleCompiler.Compile.Batch.verifyBSX
  rw [Johnson.RunOne.Ask.runOk_fst, OComp.det_bind,
    ← TypedOracleCompiler.Compile.Batch.chainBX_eq]
  cases (TypedOracleCompiler.Compile.Batch.chainBX (L := L) (K := K + 1) .link cms (xin x) π.salt
      π.rtreq (QL).loc.shape (QL).ann SLL embP 0 .first π.roots π.plains).det F with
  | none => rfl
  | some r =>
    obtain ⟨ρ, rts, ph⟩ := r
    simp only [Option.map_some, Option.getD_some]
    rw [OnBytes.Maker.behindSteps_yes, TypedOracleCompiler.Compile.Batch.strictBBX_eq,
      TypedOracleCompiler.Compile.Batch.afterBOX_eq]
    split
    · rename_i hb
      rw [hb, Bool.true_and]
    · rename_i hb
      rw [Bool.not_eq_true] at hb
      rw [hb, Bool.false_and]
      try rfl

/-- **A1-L. The link arm's yes from B's six checks** at the link's arguments (the request part
replaced by the chain's phase having no slot value, `reqPart_none`). Each fact is in the X-form of
`verifyBSX_of_parts`, so seat B's X-form lemmas discharge them as they stand. -/
theorem stagesWL_of_parts
    (F : Fam (TypedOracleCompiler.Compile.Batch.typedOracleFamily 256 (K + 1) L))
    (cms : List (Dig 256)) (x : X) (π : OneProtocolProof 256 QL) (tab tx : Tab)
    (ρ : Rho (QL).loc.shape) (rts : RootsOfChain 256 (QL).loc.shape) (ph : Phase 256)
    (Fs : List (Forest 256 L))
    (h1 : (TypedOracleCompiler.Compile.Batch.chainBX (L := L) (K := K + 1) .link cms (xin x) π.salt
      π.rtreq (QL).loc.shape (QL).ann SLL embP 0 .first π.roots π.plains).det F = some (ρ, rts, ph))
    (h2 : TypedOracleCompiler.Compile.Batch.strictBBX sMT sFS QL SLL (weXL a []).less depthReq π
      (ownW ds tab) (listedOfTx a tx)
      (mkRdWL C ds a xs dec K chal x ρ (effPlains (QL).loc.shape (QL).ann rts π.plains))
      (lstW C ds a xs dec x ρ) rts ph = true)
    (h3 : TypedOracleCompiler.Compile.Batch.forestsOfX QL SLL (weXL a []).less embS embE cms π
      (mkRdWL C ds a xs dec K chal x ρ (effPlains (QL).loc.shape (QL).ann rts π.plains))
      (lstW C ds a xs dec x ρ) rts = some Fs)
    (h3n : (flatF Fs).length ≤ nOpenW ds xs)
    (h3w : (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepthW ds a)) = true)
    (h4 : (runForests (K := K + 1) Fs (readsF Fs)).det F = true)
    (hph : ph.slotVal = none)
    (h6 : (QL).loc.accept x ((weXL a []).less.build fun p => (π.ext p).map Opening.sym)
      (TypedOracleCompiler.Compile.Batch.mkTrX (QL).loc.shape (QL).ann SLL rts π.plains ρ π.opens) = true) :
    ((stagesWL C ds a xs dec K chal L sMT sFS embS embP xin embE depthReq F cms x π tab tx).map
        Steps.yes).getD false = true := by
  rw [stagesWL_eq_verifyBSX]
  exact FlashVerify.Arm.verifyBSX_of_parts sMT sFS .link QL SLL (weXL a []).less (nOpenW ds xs)
    (maxDepthW ds a) embS embP xin embE depthReq cms x π (ownW ds tab) (listedOfTx a tx)
    (mkRdWL C ds a xs dec K chal) (lstW C ds a xs dec) F ρ rts ph Fs h1 h2 h3 h3n h3w h4
    (FlashVerify.Arm.reqPart_none F depthReq π ph hph) h6

end

end Johnson.RunOne.StrictW

end

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **A2-L (inside).** `armLE` is `verifyBSX` at the entry's arguments, under F: depth of the request
tree 0, tag `.link`, the two outer roots `cm`, `e.cm` and the two records' codes. -/
theorem armLE_eq_verifyBSX (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (cm : Dig 256) (rcd : RecFull) (e : EntryIn) (πL : OneProtocolProof 256 (batLV LV ALe)) :
    armLE DK DP runK runP rK rP sB early ds xs dec K salt p F cm rcd e πL =
      (TypedOracleCompiler.Compile.Batch.verifyBSX (K := K + 1) (L := CV) p.sMT p.sFS Tag.link
        (linkSkeletonOfRoundData (ckP .two) ds frS.P.T.a xs dec).up
        (TypedOracleCompiler.Compile.Batch.lessS _ _
          (Johnson.RunOne.StrictW.shW (ckP .two) ds frS.P.T.a xs dec K (chalP .two K)))
        (TypedOracleCompiler.Slice.weXL frS.P.T.a []).less (Johnson.RunOne.StrictW.nOpenW ds xs)
        (Johnson.RunOne.StrictW.maxDepthW ds frS.P.T.a)
        (TypedOracleCompiler.StringsList.embT salt (ckP .two) ds) id (fun _ => none)
        (bodyS frS.P.T.a salt).embE 0
        (cm :: e.cm :: (codeA (v := frS.P.v) (s := 1) rcd.2 ++
          codeA (v := frS.P.v) (s := 1) e.rcd.2))
        (rcd, e.rcd) πL (Johnson.RunOne.StrictW.ownW ds e.tab)
        (Johnson.RunOne.StrictB.listedOfTx frS.P.T.a e.tx)
        (Johnson.RunOne.StrictW.mkRdWL (ckP .two) ds frS.P.T.a xs dec K (chalP .two K))
        (Johnson.RunOne.StrictW.lstW (ckP .two) ds frS.P.T.a xs dec)).det F := by
  unfold armLE
  rw [Johnson.RunOne.StrictW.stagesWL_eq_verifyBSX]
  try rfl

end VerifiableInference.OnPublicFiles.SlotsBehindCutD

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

/-- **A2-L (link arm).** A parsed entry string and `armLE` at the executable's family give
`armLAt = some true`. -/
theorem armLAt_of (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (cm : Dig 256) (rcd : RecFull) (e : EntryIn)
    (πL : OneProtocolProof 256 (batLV LVe ALs))
    (hπ : piLE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec e = some πL)
    (hv : armLE DK DP runK runP G.rec₀ G.z₀.2 (sBG G) G.early ds xs dec Kb (saltG G)
      (pAt (saltG G))
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) cm rcd e πL = true) :
    armLAt G c DK DP runK runP ds xs dec h₀ sp okS sR linkF dK dP O cm rcd e = some true := by
  unfold armLAt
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

/-- **A2-L (entry).** At a 32-byte `c`, `armLFullAllAt` is `armLAt` at the arguments it passes. -/
theorem armLFullAllAt_eq (hc : c.size = 32) (cm : Dig 256) (rcd : RecFull) (e : EntryIn) :
    armLFullAllAt τ G sp O c seven DK DP runK runP dec cm rcd e =
      LPFD.Full.armLAt G c DK DP runK runP PV.EntryFive.dsF PV.EntryFive.xsF dec
        (_root_.Fmt.HO O) sp
        PV.OkOwn.okOwnF G.k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (KAll DK DP) c hc (τ.pdL (PV.RunArgsF.pdLOf seven)))
        (τ.dK (PV.RunArgsF.pd3At seven 4)) (τ.dP (PV.RunArgsF.pd3At seven 1)) O
        cm rcd { e with cfg := c } := by
  unfold armLFullAllAt
  rw [dif_pos hc]

/-- **`armLFullAllAt` from `armLAt`** at a 32-byte `c`, where the proof data `DP` is `WholeD.of a₀ W`
and the proof run `runP` is a file description's `Fd.run` (the form of seat B's `armBFullAllAt_of`;
generic over the files and the oracle). -/
theorem armLFullAllAt_of (a₀ : ℕ) (W : OnBytes.Three.Whole)
    (Fd : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull))
    (hDP : DP = OnBytes.Maker.WholeD.of a₀ W) (hFd : runP = Fd.run) (hc : c.size = 32)
    (cm : Dig 256) (rcd : RecFull) (e : EntryIn)
    (h : LPFD.Full.armLAt G c DK (OnBytes.Maker.WholeD.of a₀ W) runK Fd.run PV.EntryFive.dsF
        PV.EntryFive.xsF dec (_root_.Fmt.HO O) sp
        PV.OkOwn.okOwnF G.k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _) (KAll DK (OnBytes.Maker.WholeD.of a₀ W)) c hc
          (τ.pdL (PV.RunArgsF.pdLOf seven)))
        (τ.dK (PV.RunArgsF.pd3At seven 4)) (τ.dP (PV.RunArgsF.pd3At seven 1)) O
        cm rcd { e with cfg := c } = some true) :
    armLFullAllAt τ G sp O c seven DK DP runK runP dec cm rcd e = some true := by
  subst hDP hFd
  rw [armLFullAllAt_eq τ G sp O c seven DK _ runK _ dec hc]
  exact h

end PV.RunPure.Full

namespace FlashVerify.Contract.Ledger
open FlashVerify.Contract
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (EntryIn)
open OnBytes.Flat (RecFull)

/-- **`theArmL = some true`** from `armLAt` at the stored files, where the stored proof data is
`WholeD.of a₀ W` (`hDP`) and the stored proof run is `Fd.run` (`hFd`). `hDP`, `hFd`, `hc`: (c) public
facts at the stored files, closed by seat B's `hDP_stored`, the stored description, and
`FlashVerify.Front.cStoredSize` (`hc32_stored`, Arm/Stored.lean) — the same three as `theArmB_of_armBAt`.
(Stated at the variable `WholeD.of a₀ W` and passed by `exact`: at the stored `DP` itself the kernel
times out.) -/
theorem theArmL_of_armLAt (a₀ : ℕ) (W : OnBytes.Three.Whole)
    (Fd : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull))
    (hDP : PV.Ride.letsThe.DP Zk = OnBytes.Maker.WholeD.of a₀ W)
    (hFd : PV.Ride.letsThe.runP Zk = Fd.run) (hc : cStored.size = 32)
    (cm : Iop.Dig 256) (rcd : RecFull) (e : EntryIn)
    (h : LPFD.Full.armLAt (PV.Ride.letsThe.G Zk) cStored (PV.Ride.letsThe.DK Zk)
        (OnBytes.Maker.WholeD.of a₀ W) (PV.Ride.letsThe.runK Zk) Fd.run PV.EntryFive.dsF
        PV.EntryFive.xsF (PV.Ride.letsThe.dec Zk) (_root_.Fmt.HO _root_.Fmt.oracle)
        (PV.MFull.spI (PV.Ride.letsThe.it Zk)) PV.OkOwn.okOwnF
        (PV.Ride.letsThe.G Zk).k.oneTime.binding.saltBytes
        (W4M.linkFF _ (Equiv.refl _)
          (PV.RunPure.Full.KAll (PV.Ride.letsThe.DK Zk) (OnBytes.Maker.WholeD.of a₀ W))
          cStored hc (({} : PV.RunPure.Full.Turn).pdL (PV.RunArgsF.pdLOf sevenStored)))
        (({} : PV.RunPure.Full.Turn).dK (PV.RunArgsF.pd3At sevenStored 4))
        (({} : PV.RunPure.Full.Turn).dP (PV.RunArgsF.pd3At sevenStored 1)) _root_.Fmt.oracle
        cm rcd { e with cfg := cStored } = some true) :
    theArmL cm rcd e = some true :=
  PV.RunPure.Full.armLFullAllAt_of {} (PV.Ride.letsThe.G Zk) (PV.MFull.spI (PV.Ride.letsThe.it Zk))
    _root_.Fmt.oracle cStored sevenStored (PV.Ride.letsThe.DK Zk) (PV.Ride.letsThe.DP Zk)
    (PV.Ride.letsThe.runK Zk) (PV.Ride.letsThe.runP Zk) (PV.Ride.letsThe.dec Zk) a₀ W Fd hDP hFd hc
    cm rcd e h

end FlashVerify.Contract.Ledger

