import Johnson.PV.MFullQ
import OnBytes.K.Arm.ProofAtBits
import OnBytes.Maker.Page.ChainsQ
import OnBytes.Maker.Page.RowsAtQ

/-!
# The chain laws (`SpeaksQ`) at the executable family

`executableVerifier`'s arms run under `F = PV.MFull.famFQ … Bq Fmt.oracle (prepF …)`
(Johnson/Top/Fire/Code/Vals/FastFull.lean `stepsFAt`, `famBound_eq`). By `PV.MFull.famFQ_reads`
(Johnson/PV/MFullQ.lean:62) that family is `PageRun.famRun (cutAll C) bk oBits` at the cut
`C = W4M.bothAt …` of both files (the same route as FlashVerify/Merkle/NodeLawExec.lean).

* `famRun_speaks_onl`: at any cut `C` of both files, `famRun (cutAll C) bk oBits` speaks by the
  proof file's data at the format's own oracle, at the queries `QProof C.proof` / `QgProof C.proof`
  (upstream's fitness test `fitFbP`/`fitGP` and `inDom`, OnBytes/K/Arm/ProofCoding.lean).
* `famRun_speaks_test`: the same for the key file's data at `QKey C.key` / `QgKey C.key` (which also
  ask that the seeds' spelling is silent).
* `famFQ_famRun`: the executable family is `famRun (cutAll (bothAt …)) bk oBits`, point by point.
* `famFQ_speaks_onl`, `famFQ_speaks_test`: both at the executable family itself.
* `famFQ_grows`: the nine fields `GRows` of the proof file's tie at the executable family, by
  upstream `rowsQ_fill` (OnBytes/Maker/Page/RowsAtQ.lean:110), under its other premises.
-/

set_option autoImplicit false
set_option maxRecDepth 40000

namespace FlashVerify.Transcript.SpeaksExec
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open OnBytes.Maker.Page OnBytes.K.Arm
open _root_.Run (strOf)
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

section Cut
variable {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
  (C : BothCut L (K + 1)) (bk : AllPts 256 (K + 1) L → List Bool)

/-- The realised oracle's bits at a call in the hash's domain. -/
theorem oBits_call (c : Fmt.OQ) (hd : inDom c = true) :
    _root_.Run.oBits () (_root_.Run.bytesToBits (strOf c)) =
      _root_.Run.bytesToDig (Fmt.oracle (strOf c)) := by
  rw [← oB_call c hd]
  exact (_root_.Run.TieTree.bytes_dig _).symm

/-- **The proof file's chain laws at the family read out of the realised oracle through `cutAll`.** -/
theorem famRun_speaks_onl :
    SpeaksQ (PageRun.famRun (fun _ => L) (cutAll C) bk _root_.Run.oBits) .onl C.P.proof Fmt.oracle
      (QProof C.proof) (QgProof C.proof) where
  blk q k c hQ hc := by
    obtain ⟨hf, hd⟩ := hQ k.castSucc c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inl ⟨.onl, q, k.castSucc⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) := cutProof_fb C.proof (q, k.castSucc) c hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inl ⟨.onl, q, k.castSucc⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd
  tail q c hQ hc := by
    obtain ⟨hf, hd⟩ := hQ (Fin.last (K + 1)) c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inl ⟨.onl, q, Fin.last (K + 1)⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) :=
      cutProof_fb C.proof (q, Fin.last (K + 1)) c hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inl ⟨.onl, q, Fin.last (K + 1)⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd
  slot q c hQ hc := by
    obtain ⟨hf, hd⟩ := hQ c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inr ⟨.onl, q⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) := cutProof_g C.proof q c hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inr ⟨.onl, q⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd

/-- **The key file's chain laws at the family read out of the realised oracle through `cutAll`.** -/
theorem famRun_speaks_test :
    SpeaksQ (PageRun.famRun (fun _ => L) (cutAll C) bk _root_.Run.oBits) .test C.P.key Fmt.oracle
      (QKey C.key) (QgKey C.key) where
  blk q k c hQ hc := by
    obtain ⟨hs, hf, hd⟩ := hQ k.castSucc c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inl ⟨.test, q, k.castSucc⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) := cutKey_fb C.key (q, k.castSucc) c hs hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inl ⟨.test, q, k.castSucc⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd
  tail q c hQ hc := by
    obtain ⟨hs, hf, hd⟩ := hQ (Fin.last (K + 1)) c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inl ⟨.test, q, Fin.last (K + 1)⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) :=
      cutKey_fb C.key (q, Fin.last (K + 1)) c hs hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inl ⟨.test, q, Fin.last (K + 1)⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd
  slot q c hQ hc := by
    obtain ⟨hf, hd⟩ := hQ c hc
    have hcut : cutAll C (.inr (.inr (.inr (.inr (.inr ⟨.test, q⟩))))) =
        some (_root_.Run.bytesToBits (strOf c)) := cutKey_g C.key q c hf hc hd
    show _root_.Run.oBits () (PageRun.strR (fun _ => L) (cutAll C) bk
      (.inr (.inr (.inr (.inr (.inr ⟨.test, q⟩)))))) = _
    unfold PageRun.strR
    rw [hcut]
    exact oBits_call c hd

end Cut

-- #print axioms FlashVerify.Transcript.SpeaksExec.famRun_speaks_onl
-- #print axioms FlashVerify.Transcript.SpeaksExec.famRun_speaks_test

end FlashVerify.Transcript.SpeaksExec

/-! ## At the executable family `famFQ … (prepF …)` -/

namespace FlashVerify.Transcript.SpeaksExec.Exec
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

-- The cut of both files that the executable family reads through (`mF … = mVOf (bothAt …) bk`).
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

/-- **The executable family is `famRun` at the cut of both files**, point by point. -/
theorem famFQ_famRun (o : TypedOracleCompiler.Compile.Batch.OracleName)
    (q : domOf 256 (carF DK DP runK runP rK rP depthReq early lk aL) o) :
    Fx o q = PageRun.famRun (fun _ => carF DK DP runK runP rK rP depthReq early lk aL) (OnBytes.K.Arm.cutAll Cq) bk
      _root_.Run.oBits o q := by
  rw [famFQ_reads]
  rfl

/-- **The proof file's chain laws at the executable family**: at every chain query that meets
`QProof` (where the page has a call at a block, the query passes the fitness test `fitFbP` and the
call lies in the format hash's domain), the typed answer's blocks and chain value are `Fmt.oracle`
at the proof file's calls; the same for the slot value at `QgProof`. -/
theorem famFQ_speaks_onl :
    SpeaksQ Fx .onl (Cq).P.proof _root_.Fmt.oracle (OnBytes.K.Arm.QProof (Cq).proof)
      (OnBytes.K.Arm.QgProof (Cq).proof) where
  blk q j cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_onl (Cq) bk).blk q j cl hQ hc
  tail q cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_onl (Cq) bk).tail q cl hQ hc
  slot q cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_onl (Cq) bk).slot q cl hQ hc

/-- **The key file's chain laws at the executable family**, at `QKey` / `QgKey` (as for the proof
file, and the seeds' spelling is silent at the query). -/
theorem famFQ_speaks_test :
    SpeaksQ Fx .test (Cq).P.key _root_.Fmt.oracle (OnBytes.K.Arm.QKey (Cq).key)
      (OnBytes.K.Arm.QgKey (Cq).key) where
  blk q j cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_test (Cq) bk).blk q j cl hQ hc
  tail q cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_test (Cq) bk).tail q cl hQ hc
  slot q cl hQ hc := by
    rw [famFQ_famRun]
    exact (famRun_speaks_test (Cq) bk).slot q cl hQ hc


/-! ## `GRows` at the executable family, through upstream `rowsQ_fill` -/

section Rows
open OnBytes.K.Arm (QProof QgProof)
open TypedOracleCompiler.Run.PQ (sealRead)
open _root_.Run (bytesToBits bytesToDig)
open TypedOracleCompiler.Joined (pls₁ pls₂ pls₃)

-- The proof file's silent rounds' data on the executable's page (digests dP).
set_option quotPrecheck false in
local notation "Slp" => (OnBytes.Maker.Page.silentProof h₀ c'
    (fun z : Option X × RecFull × RecFull => (z.1.map sp).getD default)).withPd dP

set_option quotPrecheck false in
local notation "Dp" => DP.at frS.P.T.a


/-- **The nine fields `GRows` of the proof file's tie at the executable family.** Upstream
`rowsQ_fill` (OnBytes/Maker/Page/RowsAtQ.lean:110) at the page's proof data (the proof part of
`bothAt …` is `fillJ` at `DP.at frS.P.T.a`, `front₀ rP`, `join₀ rP`, `∅`, read-back `some`, silent
data `silentProof` with the digests dP), embedding `id`, Q := `QProof`, Qg := `QgProof`, with
`SpeaksQ` from `famFQ_speaks_onl`. The other premises are `rowsQ_fill`'s. -/
theorem famFQ_grows {Xi : Type} (silent : Xi → FrontMsg (List OnBytes.E) →
      _root_.Compile.Joined.JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
    (run : Xi → PQ.View → PQ.View → PQ.View → Bool)
    (xin : Xi → Option (Option X × RecFull × RecFull)) (cms : List (Dig 256)) (x : Xi)
    (π : OneProtocolProof 256 (wholeDesc (_root_.Run.ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silent run).batch)
    (S₁ S₂ S₃ : _root_.Fmt.SpecX) (o₁ o₂ o₃ : _root_.Fmt.ChainOut) (rs₁ : List _root_.Fmt.Round)
    (hrs : rs₁.length = (Dp).ds₁.length) (some₂ : (Dp).ds₂ ≠ [])
    {st₁ st₂ st₃ rnd₁ rnd₂ rnd₃ run₁ run₂ run₃ : ByteArray}
    (H₁ : HeadFits _root_.Fmt.oracle S₁ o₁ (Slp).lab₁ (Slp).pd₁ st₁ rnd₁ run₁)
    (H₂ : HeadFits _root_.Fmt.oracle S₂ o₂ (Slp).lab₂ (Slp).pd₂ st₂ rnd₂ run₂)
    (H₃ : HeadFits _root_.Fmt.oracle S₃ o₃ (Slp).lab₃ (Slp).pd₃ st₃ rnd₃ run₃)
    (pF : FrontMsg (List OnBytes.E)) (pJ : _root_.Compile.Joined.JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray)
    (hsalt : π.salt = bytesToBits run₁)
    (hF : (pls₁ (wholeDesc (_root_.Run.ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silent run) π).1 = pF) (hJ : (pls₂ (wholeDesc (_root_.Run.ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silent run) π).1 = pJ) (h3 : (pls₃ (wholeDesc (_root_.Run.ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silent run) π).1 = p3)
    (Qa : QuietAtQ (_root_.Run.ckP .two) (Dp) (front₀ rP) (join₀ rP) ByteArray.empty
      (fun z : PBt (carF DK DP runK runP rK rP depthReq early lk aL) .onl => some z) (Slp) (QProof (Cq).proof) (QgProof (Cq).proof) id cms
      ((xin x).map (carF DK DP runK runP rK rP depthReq early lk aL).early) (bytesToBits run₁)
      (List.ofFn π.rtreq) (List.ofFn (bytesToDig (sealRead o₂)))
      (List.ofFn (bytesToDig (sealRead o₁))) pF pJ p3)
    (t₁ : (Slp).stm₁ cms ((xin x).map (carF DK DP runK runP rK rP depthReq early lk aL).early) pF =
      st₁)
    (t₂ : (Slp).stm₂ cms (List.ofFn π.rtreq) pJ = st₂) (u₂ : (Slp).run₂ pJ = bytesToBits run₂)
    (t₃ : (Slp).stm₃ (List.ofFn (bytesToDig (sealRead o₂))) (List.ofFn (bytesToDig (sealRead o₁)))
      p3 = st₃) (u₃ : (Slp).run₃ p3 = bytesToBits run₃)
    (late₁ : xin x = none ∨ ∀ k, k < (toRDs (Dp).ds₁).length →
      (carF DK DP runK runP rK rP depthReq early lk aL).late ≠ some (0 + 1 + k))
    (late₃ : xin x = none ∨ ∀ k, k < (toRDs (Dp).ds₃).length →
      (carF DK DP runK runP rK rP depthReq early lk aL).late ≠
        some (0 + (chainsOf (_root_.Run.ckP .two) (Dp) (front₀ rP) (join₀ rP) ByteArray.empty).c₁.length +
          (chainsOf (_root_.Run.ckP .two) (Dp) (front₀ rP) (join₀ rP) ByteArray.empty).c₂.length +
            1 + k)) :
    GRows (L := carF DK DP runK runP rK rP depthReq early lk aL) (t := .onl)
      (C := _root_.Run.ckP .two) (K := K) (rF := plainRS _ (front₀ rP))
      (rJ := plainRS _ (join₀ rP)) (r3 := plainRS _ ByteArray.empty) (aJ := RAnn.ofShared .sh _)
      (ds₁ := toRDs (Dp).ds₁) (ds₂ := toRDs (Dp).ds₂) (ds₃ := toRDs (Dp).ds₃) (D := wholeDesc (_root_.Run.ckP .two) (DP.at frS.P.T.a) (front₀ rP) (join₀ rP) ByteArray.empty silent run) id
      xin cms x π Fx _root_.Fmt.oracle [] [] S₁ S₂ S₃ o₁ o₂ o₃ rs₁ :=
  rowsQ_fill (_root_.Run.ckP .two) (Dp) (front₀ rP) (join₀ rP) ByteArray.empty (fun z : PBt (carF DK DP runK runP rK rP depthReq early lk aL) .onl => some z)
    (Slp) (QProof (Cq).proof) (QgProof (Cq).proof) id (fun _ => rfl) silent run
    _root_.Fmt.size_oracle (famFQ_speaks_onl DK DP runK runP rK rP depthReq early lk aL salt K h₀ k
      c' sp okS r₀ c sR linkF dK dP bk)
    xin cms x π S₁ S₂ S₃ o₁ o₂ o₃ rs₁ hrs some₂ H₁ H₂ H₃ pF pJ p3 hsalt hF hJ h3 Qa t₁ t₂ u₂ t₃ u₃
    late₁ late₃

end Rows

-- #print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_speaks_onl
-- #print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_speaks_test
-- #print axioms FlashVerify.Transcript.SpeaksExec.Exec.famFQ_grows

end FlashVerify.Transcript.SpeaksExec.Exec
