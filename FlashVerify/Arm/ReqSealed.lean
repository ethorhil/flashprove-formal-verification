import FlashVerify.Arm.Req
import FlashVerify.Arm.Coded
import FlashVerify.Arm.Seal
import OnBytes.Maker.WholeLaws

/-!
# Arm ties: h5 at the file with the family laws and the seal wired in

`reqPart_of_file_speaks`: `reqPart_of_file` (Arm/Req.lean) with `hseal` from h1's whole-chain value
(`Seal.hseal_of_speaks`, `chainsOf_laws`), at any family that speaks by the proof file.
`reqPart_of_file_famFQ`: the same at the executable family `famFQ … (prepF …)` at `Fmt.oracle`,
with `hN`/`hL`/`SpeaksQ` discharged (`Coded.Exec.nodeCoded_famFQ`, `leafCoded_famFQ`,
`SpeaksExec.Exec.famFQ_speaks_onl`).

Premises left at the file: `SealDuty` (a: the arm step checks the closing value against the seal
hash of the first chain's end value, and the joining query passes `QgProof`); `hJ` (c: the page's
joining round is the first chain's length); public facts `c.size = 32`, `Fmt.saltLenOK sR`,
`d < 63`; and `reqPart_of_file`'s own: `hroot` (a), sizes, `place < 2^d`, `path.length = d`,
`places = 2^d` (a: "binding tree fits sB").
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Joined
open TypedOracleCompiler.Joined.K
open _root_.Iop (Dig ExtSpec BatchInteractiveOracleProof)
open OnBytes.TieK (rootOf)

section
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker
variable {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ) (t3 : T3)
  (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)

/-- **h5 at the file, seal from h1**: `reqPart_of_file` whose `hseal` comes from h1's value `z` of the
whole chain (recomputed at `wqWhole`), a family that speaks by the proof file, the page's joining
round and the arm step's `SealDuty`. -/
theorem reqPart_of_file_speaks {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 (K + 1) L))
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf L .onl) (TypedOracleCompiler.Compile.Batch.annOf L .onl))
    (xin : Xi → Option X) (cms : List (Dig 256)) (x : Xi)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext salt path r = some π)
    {z : Out 256 (chainsOf C D tF tJ t3).sh}
    (hz : (recomputeChainOfProof .onl (wholeDesc C D tF tJ t3 silent run).batch
      (wqWhole C K chal D tF tJ t3 silent run) embP xin cms x π).det g = some z)
    {F : OnBytes.Maker.Page.FileJ L .onl} {O : ByteArray → ByteArray}
    {Q : FbIn 256 L .onl → Prop} {Qg : JoiningRoundQuery 256 L .onl → Prop}
    (S : OnBytes.Maker.Page.SpeaksQ g .onl F O Q Qg)
    (hJ : F.J = 0 + (chainsOf C D tF tJ t3).c₁.length)
    {cfg closing : ByteArray} {d n : ℕ}
    (hduty : Seal.SealDuty (D := wholeDesc C D tF tJ t3 silent run) (xin := xin) (x := x)
      (wq := wqWhole C K chal D tF tJ t3 silent run) (embP := embP) (cms := cms) (π := π)
      g F O Qg closing)
    (hN : NodeCoded g cfg)
    (hL : LeafCoded g d cfg n (fun place s => OnBytes.Maker.rsOf (2 ^ d + place) s))
    (hplaces : r.place.places = 2 ^ d) (hcl : closing.size = 32) (hs : salt.size = n)
    (hp : ∀ s ∈ path, s.size = 32) (hlt : r.place.place < 2 ^ d) (hlen : path.length = d)
    (hroot : r.place.root =
      rootOf cfg (Fmt.bindLeaf d r.place.place cfg closing salt) r.place.place path) :
    (reqPart (K := K + 1) (L := L) d π z.2.2).det g = true :=
  reqPart_of_file C D tF tJ t3 silent run g pF pJ p3 tabs ext salt path r run₁ hrun π h z.2.2 hN hL
    hplaces hcl hs hp hlt hlen hroot
    (Seal.hseal_of_speaks S (OnBytes.Maker.chainsOf_laws ..) hz hJ hduty)

end

/-! ### At the executable family -/

section Exec
open Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.RunA OnBytes.Maker
    OnBytes.Maker.Page
open _root_.Compile TypedOracleCompiler.Compile.Batch.Cms
open TypedOracleCompiler.Run TypedOracleCompiler.Run.SerArm OnBytes.K.Arm.Pub
  VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open PV.MFull
open _root_.Run.PQ (CK View SgX)
open _root_.Run (Row3)

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull) (depthReq : ℕ)
  (early : X → X) (lk : InteractiveOracleProof (RecFull × RecFull) (twoExternalStrings (2 ^ frS.P.T.a) _root_.Run.PQ.SgX))
  (aL : RoundSplits (LvOf DK DP runK runP rK rP depthReq early lk).link.shape) (salt : ℕ)
  (K : ℕ) (h₀ : _root_.Run.HId) (k : OnBytes.Params.KeyChains) (c' : OnBytes.Params.ProofChains)
  (sp : X → ByteArray × ByteArray) (okS : X → Bool) (r₀ : RecFull) (c : ByteArray) (sR : ℕ)
  (linkF : FbIn 256 (carF DK DP runK runP rK rP depthReq early lk aL) .link × Fin (K + 1 + 1) →
      Option (List Bool)) (dK dP : OnBytes.Maker.Page.Pd3)
  (bk : AllPts 256 (K + 1) (carF DK DP runK runP rK rP depthReq early lk aL) → List Bool)

set_option quotPrecheck false in
local notation "Cq" => W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
    (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK)
    ByteArray.empty (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k c'
    (fun z => (z.1.map sp).getD default)
    (fun z => (match z.1 with
      | some x => okS x
      | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
    frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL) (serKF DK
        DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF (8 * salt)
        dK dP

set_option quotPrecheck false in
local notation "Fx" => famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
    (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)

/-- **h5 at the file, at the executable family**: `reqPart` holds at `famFQ … (prepF …)` at
`Fmt.oracle` given h1's whole-chain value, the arm step's `SealDuty` (at the proof file's page and
`QgProof`), the page's joining round `hJ`, the public facts (`c.size = 32`, `Fmt.saltLenOK sR`,
`d < 63`) and `reqPart_of_file`'s binding-tree facts, with cfg := c and the salt length sR. -/
theorem reqPart_of_file_famFQ {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ)
    (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
    (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (embP : PlainPart (chainsOf C D tF tJ t3).sh (chainsOf C D tF tJ t3).ann →
      PlainPart (shapeOf (carF DK DP runK runP rK rP depthReq early lk aL) .onl)
        (TypedOracleCompiler.Compile.Batch.annOf (carF DK DP runK runP rK rP depthReq early lk aL) .onl))
    (xin : Xi → Option (LvOf DK DP runK runP rK rP depthReq early lk).XC) (cms : List (Dig 256)) (x : Xi)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3)))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (bsalt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead) (run₁ : ByteArray)
    (hrun : r.first.out.run = some run₁)
    (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)
    (h : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs ext bsalt path r = some π)
    {z : Out 256 (chainsOf C D tF tJ t3).sh}
    (hz : (recomputeChainOfProof .onl (wholeDesc C D tF tJ t3 silent run).batch
      (wqWhole C K chal D tF tJ t3 silent run) embP xin cms x π).det Fx = some z)
    (hJ : (Cq).P.proof.J = 0 + (chainsOf C D tF tJ t3).c₁.length)
    {closing : ByteArray} {d : ℕ}
    (hduty : Seal.SealDuty (D := wholeDesc C D tF tJ t3 silent run) (xin := xin) (x := x)
      (wq := wqWhole C K chal D tF tJ t3 silent run) (embP := embP) (cms := cms) (π := π)
      Fx (Cq).P.proof _root_.Fmt.oracle (OnBytes.K.Arm.QgProof (Cq).proof) closing)
    (hc : c.size = 32) (hR : _root_.Fmt.saltLenOK sR = true) (hd : d < 63)
    (hplaces : r.place.places = 2 ^ d) (hcl : closing.size = 32) (hs : bsalt.size = sR)
    (hp : ∀ s ∈ path, s.size = 32) (hlt : r.place.place < 2 ^ d) (hlen : path.length = d)
    (hroot : r.place.root =
      rootOf c (Fmt.bindLeaf d r.place.place c closing bsalt) r.place.place path) :
    (reqPart (K := K + 1) (L := carF DK DP runK runP rK rP depthReq early lk aL) d π z.2.2).det Fx
      = true :=
  reqPart_of_file_speaks C D tF tJ t3 silent run Fx chal embP xin cms x pF pJ p3 tabs ext bsalt path
    r run₁ hrun π h hz
    (FlashVerify.Transcript.SpeaksExec.Exec.famFQ_speaks_onl DK DP runK runP rK rP depthReq early lk
      aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP bk) hJ hduty
    (Coded.Exec.nodeCoded_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀
      c sR linkF dK dP bk hc)
    (Coded.Exec.leafCoded_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀
      c sR linkF dK dP bk d hd hc hR)
    hplaces hcl hs hp hlt hlen hroot

end Exec

end FlashVerify.Arm
