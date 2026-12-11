/-
FlashVerify/Arm/Coded.lean: h5's family premises (`hN`, `hL` of `reqPart_of_climb` /
`reqPart_of_file`, Arm/Req.lean) at the executable family `famFQ … (prepF …)` at `Fmt.oracle`.

Upstream proves `NodeCoded`/`LeafCoded` for `readBlocks (mProof C H back) g`
(OnBytes/K/Arm/ProofRequest.lean). `famFQ … (prepF …)` is what `mF` reads out of `gOf Fmt.oracle`
(`famFQ_reads`, Johnson/PV/MFullQ.lean), i.e. `PageRun.famRun` at the cut `cutAll (W4M.bothAt …)`
at `oBits` (as `Merkle.NodeLaw.Exec.nodeLaw_famFQ` uses). At the request tree that cut writes the
proof file's rows (`cutAll_proof`, `cutProof_rnode`, `cutProof_rleaf`): the format's calls 178 and
173, whose realised oracle is the format's hash (`Fmt.HO_oracle`, `dom178`, `dom173`).

  `nodeCoded_cutAll`, `leafCoded_cutAll`: the two laws at `famRun (cutAll C) bk oBits`, any C, bk.
  `nodeCoded_famFQ`, `leafCoded_famFQ`: the same at the executable family, cfg := c, n := sR.

Premises left, all public-file facts (kind c): the configuration's digest has 32 bytes
(`c.size = 32`); the request salt length is one the format allows (`Fmt.saltLenOK sR`); the binding
tree's depth is below 63. No hash premise, no honest thread.
-/
import FlashVerify.Merkle.NodeLawExec
import FlashVerify.Transcript.SpeaksExec
import OnBytes.Maker.Page.Request
import OnBytes.TypedOracleCompiler.Joined.K.Request

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm.Coded
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open OnBytes.K.Arm OnBytes.Maker.Page
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- **`NodeCoded` at the one cut of both files**, at the realised oracle on bits (cfg named apart, so
that a caller's cfg is matched by `rfl`). -/
theorem nodeCoded_cutAll {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : BothCut L K) (bk : AllPts 256 K L → List Bool) {cfg : ByteArray} (hcfg : C.P.cfg = cfg)
    (hc : C.P.cfg.size = 32) :
    TypedOracleCompiler.Joined.K.NodeCoded
      (PageRun.famRun (fun _ => L) (cutAll C) bk _root_.Run.oBits) cfg := by
  subst hcfg
  intro x y hx hy
  have ex : _root_.Run.bitsToBytes (List.ofFn (_root_.Run.bytesToDig x)) = x :=
    _root_.Run.TieTree.dig_bytes x hx
  have ey : _root_.Run.bitsToBytes (List.ofFn (_root_.Run.bytesToDig y)) = y :=
    _root_.Run.TieTree.dig_bytes y hy
  have hf : fitTree (List.ofFn (_root_.Run.bytesToDig x), List.ofFn (_root_.Run.bytesToDig y)) =
      true := by
    unfold fitTree
    rw [List.length_ofFn, List.length_ofFn]
    rfl
  have hcall : rnodeCall C.proof.P.cfg
      (List.ofFn (_root_.Run.bytesToDig x), List.ofFn (_root_.Run.bytesToDig y)) =
      some ⟨0, 178, 0, 0, C.P.cfg, x ++ y⟩ := by
    unfold rnodeCall
    rw [ex, ey]
    rfl
  have hd : inDom ⟨0, 178, 0, 0, C.P.cfg, x ++ y⟩ = true := by
    show (((0 : UInt8) == 0 || (0 : UInt8) == 1) && Fmt.hDom 178 0 0 C.P.cfg (x ++ y)) = true
    rw [dom178 C.P.cfg x y hc hx hy]
    rfl
  have hs := cutAll_proof (C := C) _ _ (cutProof_rnode C.proof _ _ hf hcall hd)
  unfold TypedOracleCompiler.Joined.rnodeAt PageRun.famRun
  simp only [PageRun.codeRun, PageRun.strR, hs]
  unfold _root_.Run.strOf
  rw [_root_.Run.oBits_bytes _ (_root_.Run.plain_oStr 0 _ _ _ _ _ (Or.inl rfl))]
  show _root_.Run.bytesToDig (hO Fmt.oracle 178 0 0 C.P.cfg (x ++ y)) = _
  rw [hO_eq_HO Fmt.oracle 178 0 0 _ _ (by decide),
    Fmt.HO_oracle _ _ _ _ _ (dom178 C.P.cfg x y hc hx hy)]
  rfl

/-- **`LeafCoded` at the one cut of both files**, at the realised oracle on bits, with the string
behind the seal `rsOf (2 ^ d + place) salt` (as `reqPart_of_file` asks). -/
theorem leafCoded_cutAll {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : BothCut L K) (bk : AllPts 256 K L → List Bool) (d : ℕ) (hd : d < 63)
    (hc : C.P.cfg.size = 32) (hR : Fmt.saltLenOK C.P.sR = true) :
    TypedOracleCompiler.Joined.K.LeafCoded
      (PageRun.famRun (fun _ => L) (cutAll C) bk _root_.Run.oBits) d C.P.cfg C.P.sR
      (fun place s => OnBytes.Maker.rsOf (2 ^ d + place) s) := by
  intro place closing salt hp hcl hs
  have h1 : (2 : ℕ) ^ d ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hR' : Fmt.saltLenOK salt.size = true := by rw [hs]; exact hR
  have hle : salt.size ≤ 64 := by
    simp only [Fmt.saltLenOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hR'
    exact hR'.2
  have l4 : ((List.range 4).map fun i => Fmt.wordAt closing (8 * i)).length = 4 := rfl
  have hf : Fmt.fillLen 4 salt.size = 0 := by
    unfold Fmt.fillLen
    rw [if_pos (by omega)]
  have z : Fmt.zeroBytes 0 = ByteArray.empty := rfl
  have eb : closing ++ salt =
      Fmt.leafBytes ((List.range 4).map fun i => Fmt.wordAt closing (8 * i)) salt := by
    unfold Fmt.leafBytes
    rw [words32 closing hcl, l4, hf, z, ByteArray.append_empty]
  have hdm := dom173 (2 ^ d + place) C.P.cfg
    ((List.range 4).map fun i => Fmt.wordAt closing (8 * i)) salt (by omega) hc (by rw [l4]; decide)
    (by rw [l4]; decide) hR'
  rw [l4] at hdm
  have hcall : rleafCall C.proof.P.cfg C.proof.P.sR
      (List.ofFn (_root_.Run.bytesToDig closing) ++ OnBytes.Maker.rsOf (2 ^ d + place) salt) =
      some ⟨0, 173, Fmt.leafPlace 0 4 (salt.size / 8), 2 ^ d + place, C.P.cfg,
        closing ++ salt⟩ := by
    show rleafCall C.P.cfg C.P.sR
      (List.ofFn (_root_.Run.bytesToDig closing) ++ OnBytes.Maker.Page.rsOf d place salt) = _
    rw [← hs]
    exact rleafCall_at C.P.cfg d place closing salt hcl (by omega)
  have hin : inDom ⟨0, 173, Fmt.leafPlace 0 4 (salt.size / 8), 2 ^ d + place, C.P.cfg,
      closing ++ salt⟩ = true := by
    show (((0 : UInt8) == 0 || (0 : UInt8) == 1) &&
      Fmt.hDom 173 (Fmt.leafPlace 0 4 (salt.size / 8)) (2 ^ d + place) C.P.cfg
        (closing ++ salt)) = true
    rw [eb, hdm]
    rfl
  have hput := cutAll_proof (C := C) _ _ (cutProof_rleaf C.proof _ _ hcall hin)
  show PageRun.famRun (fun _ => L) (cutAll C) bk _root_.Run.oBits OracleName.rleaf
    (List.ofFn (_root_.Run.bytesToDig closing) ++ OnBytes.Maker.rsOf (2 ^ d + place) salt) = _
  unfold PageRun.famRun
  simp only [PageRun.codeRun, PageRun.strR, hput]
  unfold _root_.Run.strOf
  rw [_root_.Run.oBits_bytes _ (_root_.Run.plain_oStr 0 _ _ _ _ _ (Or.inl rfl))]
  show _root_.Run.bytesToDig (hO Fmt.oracle 173 (Fmt.leafPlace 0 4 (salt.size / 8)) (2 ^ d + place)
    C.P.cfg (closing ++ salt)) = _
  rw [eb, hO_eq_HO Fmt.oracle 173 _ _ _ _ (by decide), Fmt.HO_oracle _ _ _ _ _ hdm]
  rfl

end FlashVerify.Arm.Coded

/-! ### At the executable family (`famFQ … (prepF …)` at `Fmt.oracle`) -/

namespace FlashVerify.Arm.Coded.Exec
open Rom Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.RunA OnBytes.Maker
    OnBytes.Maker.Page
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open TypedOracleCompiler.Run TypedOracleCompiler.Run.SerArm OnBytes.K.Arm.Pub
  VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open PV.MFull

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull) (depthReq : ℕ)
  (early : X → X) (lk : InteractiveOracleProof (RecFull × RecFull) (twoExternalStrings (2 ^ frS.P.T.a) _root_.Run.PQ.SgX))
  (aL : RoundSplits (LvOf DK DP runK runP rK rP depthReq early lk).link.shape) (salt : ℕ)
  (K : ℕ) (h₀ : _root_.Run.HId) (k : OnBytes.Params.KeyChains) (c' : OnBytes.Params.ProofChains)
  (sp : X → ByteArray × ByteArray) (okS : X → Bool) (r₀ : RecFull) (c : ByteArray) (sR : ℕ)
  (linkF : FbIn 256 (carF DK DP runK runP rK rP depthReq early lk aL) .link × Fin (K + 1 + 1) →
      Option (List Bool)) (dK dP : OnBytes.Maker.Page.Pd3)
  (bk : AllPts 256 (K + 1) (carF DK DP runK runP rK rP depthReq early lk aL) → List Bool)

/-- **h5's `hN` at the executable family**: the request tree's node oracle of two 32-byte digests
is the format's vertex hash under the configuration's digest c. Premise: c has 32 bytes (public). -/
theorem nodeCoded_famFQ (hc : c.size = 32) :
    TypedOracleCompiler.Joined.K.NodeCoded
      (famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      c := by
  intro x y hx hy
  have hn := FlashVerify.Arm.Coded.nodeCoded_cutAll (W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
      (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK)
      ByteArray.empty (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k
      c' (fun z => (z.1.map sp).getD default)
      (fun z => (match z.1 with
        | some x => okS x
        | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
      frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL)
      (serKF DK DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF
      (8 * salt) dK dP) bk rfl hc x y hx hy
  unfold TypedOracleCompiler.Joined.rnodeAt at hn ⊢
  rw [FlashVerify.Transcript.SpeaksExec.Exec.famFQ_famRun]
  exact hn

/-- **h5's `hL` at the executable family**: the request tree's leaf oracle at a 32-byte seal and
`rsOf (2 ^ d + place) salt` (salt of sR bytes) is the format's hash of that binding-tree leaf.
Premises (public): depth below 63, c has 32 bytes, sR is a salt length the format allows. -/
theorem leafCoded_famFQ (d : ℕ) (hd : d < 63) (hc : c.size = 32) (hR : _root_.Fmt.saltLenOK sR = true) :
    TypedOracleCompiler.Joined.K.LeafCoded
      (famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      d c sR (fun place s => OnBytes.Maker.rsOf (2 ^ d + place) s) := by
  intro place closing s hp hcl hs
  have h := famFQ_reads DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk _root_.Fmt.oracle OracleName.rleaf
    (List.ofFn (_root_.Run.bytesToDig closing) ++ OnBytes.Maker.rsOf (2 ^ d + place) s)
  rw [h]
  exact FlashVerify.Arm.Coded.leafCoded_cutAll (W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
      (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK)
      ByteArray.empty (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k
      c' (fun z => (z.1.map sp).getD default)
      (fun z => (match z.1 with
        | some x => okS x
        | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
      frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL)
      (serKF DK DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF
      (8 * salt) dK dP) bk d hd hc hR place closing s hp hcl hs

end FlashVerify.Arm.Coded.Exec
