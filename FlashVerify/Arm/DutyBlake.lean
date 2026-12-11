import FlashVerify.Arm.Checks
import FlashVerify.Lane.Head.MerkleGrid.ForestArm
import FlashVerify.Lane.Head.MerkleGrid.VertexBlake

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# h4 at `Blake2bCollision`

`h4_of_duties` and `h4_of_aligned` are general in `Coll` and take Head's `ForestSideL` as `hS`.
Here `Coll := Blake2bCollision` and `hS` is discharged by `forestSideL_of_head` with
`vertexCollision_blake2b`. Pure instantiation: the originals are unchanged.
-/

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (SOf)
open PV.EntryFive
open OnBytes.Maker.Page (Pd3)
open FlashVerify.Arm.Forest FlashVerify.Arm.H4Duty

section H4Duties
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
local notation "SpA" => FlashVerify.Merkle.LeafLaw.Exec.SpellsLeafAny DK DPc runK Fd.run G.rec₀
  G.z₀.2 (sBG G).logLeaves G.early LKs ALs (saltG G) c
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

open FlashVerify.Arm.Checks
open FlashVerify.Lane.Head.MerkleGrid (forestSideL_of_head vertexCollision_blake2b)
open FlashVerify.Contract (Blake2bCollision)

/-- **`h4_of_duties` at `Blake2bCollision`**: the premise `hS` is Head's bridge
`forestSideL_of_head` with `vertexCollision_blake2b`. -/
theorem h4_of_duties_blake2b (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe))
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32)
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (hchk : ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs, ∃ lf : ByteArray,
      PathOKA c (digToBytes (Fo.treeRoot 0)) Fo.depth ch.2.j lf (ch.2.path.map digToBytes) = true ∧
        SpA ch.2.inp lf) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨
        Blake2bCollision :=
  h4_of_duties (G := G) (c := c) (DK := DK) (a₀ := a₀) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
    (runK := runK) (Fd := Fd) (ds := ds) (xs := xs) (dec := dec) h₀ sp okS sR linkF dK dP O e x πB ρ rts Fs
    hO hc (forestSideL_of_head (fun _ => vertexCollision_blake2b) CVe) h3 hchk

/-- **`h4_of_aligned` at `Blake2bCollision`**: as `h4_of_duties_blake2b`, with `hchk` from the
per-check alignment. -/
theorem h4_of_aligned_blake2b (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe))
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32)
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (hal : ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs, CheckAligned DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G).logLeaves
      G.early LKs ALs (saltG G) c Fo ch) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨
        Blake2bCollision :=
  h4_of_aligned (G := G) (c := c) (DK := DK) (a₀ := a₀) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
    (runK := runK) (Fd := Fd) (ds := ds) (xs := xs) (dec := dec) h₀ sp okS sR linkF dK dP O e x πB ρ rts Fs
    hO hc (forestSideL_of_head (fun _ => vertexCollision_blake2b) CVe) h3 hal

end H4Duties

#print axioms LPFD.Full.h4_of_duties_blake2b
#print axioms LPFD.Full.h4_of_aligned_blake2b

end LPFD.Full
