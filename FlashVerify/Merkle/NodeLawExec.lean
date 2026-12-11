/-
FlashVerify/Merkle/NodeLawExec.lean: the node law, and the forest grid against `runForest`, at the
executable family itself: `PV.MFull.famFQ … (prepF …)` at `Fmt.oracle`, the typed oracle functions
that a run of `executableVerifier` binds (`fastFAt`, Johnson/Top/Fire/Code/Vals/FastFull.lean:252;
`famBound_eq` :242).

  `nodeLaw_famFQ`: the node hash of two 32-byte digests is the digest of `vh c l r`, by
    `PV.MFull.famFQ_reads` (Johnson/PV/MFullQ.lean:62) and `NodeLaw.nodeLaw_cutAll`.
  `runForest_famFQ`: `ForestGT` of a public forest opening with cfg c ⇒ `runForest` says yes at
    the executable family.
  `soundness_runForest_famFQ`: the forest ensemble with witness generation
    (`ForestGen.ensembleFTG`) accepts ⇒ `runForest` says yes at the executable family, for every
    forest that matches the public opening. No hypothesis on the hash.
-/
import FlashVerify.Merkle.NodeLaw
import FlashVerify.Merkle.ForestGen
import Johnson.PV.MFullQ

namespace FlashVerify.Merkle.NodeLaw.Exec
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

/-- **The node law at the executable family.** At the typed oracle functions that a run of
`executableVerifier` binds (`famFQ` at `prepF`, at `O := Fmt.oracle`), the node hash of two 32-byte
digests is the digest of FlashProve's vertex hash under the configuration's digest c. -/
theorem nodeLaw_famFQ (hc : c.size = 32) :
    ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      nodeG (famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
          (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
          (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) =
        _root_.Run.bytesToDig (Proto.vh c l r) := by
  intro l r hl hr
  have h := famFQ_reads DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk _root_.Fmt.oracle OracleName.node
    (List.ofFn (_root_.Run.bytesToDig l), List.ofFn (_root_.Run.bytesToDig r))
  unfold nodeG
  rw [h]
  exact NodeLaw.nodeLaw_cutAll (W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
    (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK) ByteArray.empty
    (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k c'
    (fun z => (z.1.map sp).getD default)
    (fun z => (match z.1 with
      | some x => okS x
      | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
    frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL) (serKF DK
        DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF (8 * salt)
        dK dP) bk hc l r hl hr

/-- **The forest grid against the executable verifier's forest check.** Under `ForestGT` of a public
forest opening whose configuration digest is c (what `GridRowT.soundnessFT` gives), with the
forest's tree roots the public roots' digests, its opened leaf numbers strictly increasing and
exactly the slots' positions, and each check's leaf hash the digest of its slot's public leaf
digest, `runForest` says yes at the executable family for some `Fo.need` sibling digests. -/
theorem runForest_famFQ {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T d : ℕ}
    (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)) (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : GridRowT.OMsgFT N a T (F p)} (hG : GridRowT.ForestGT d m)
    (hcfg : FlashVerify.Bytes.toBA m.cfg = c) (hc : c.size = 32)
    (hR : ∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (GridRowT.rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, GridRow.posN m.b[j] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ j : Fin N, GridRow.posN m.b[j] = e.1 * 2 ^ Fo.depth + e.2.j →
      famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
          (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
          OracleName.leaf e.2.inp =
        _root_.Run.bytesToDig (FlashVerify.Bytes.toBA m.lf[j])) :
    ∃ s : List (Dig 256), s.length = Fo.need ∧
      (runForest (K := K + 1) Fo s).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
        _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
        = true := by
  have hn := nodeLaw_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk hc
  refine GridRowT.runForest_of_nodeLaw _ Fo hFd hd hG (fun l r hl hr => ?_) hR hidx hmem hleaf
  rw [hcfg]
  exact hn l r hl hr

/-- **The forest ensemble against the executable verifier's forest check.** For any balance check:
if a witness for the public forest opening satisfies all table constraints of
`ForestGen.ensembleFTG` and balances every channel, then, whenever the opening's configuration
digest is the executable's c (32 bytes), every forest of the executable whose depth is d, whose tree
roots are the public roots' digests, whose opened leaf numbers are strictly increasing and exactly
the slots' positions, and whose checks' leaf hashes are the digests of the slots' public leaf
digests, is accepted by `runForest` at the executable family with some `Fo.need` sibling digests. -/
theorem soundness_runForest_famFQ {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T : ℕ}
    [NeZero N] (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) (balance : Balance (F p)) :
    (ForestGen.ensembleFTG (N := N) (T := T) d hd hp hT).Soundness balance (fun _ _ => True)
      (fun m => FlashVerify.Bytes.toBA m.cfg = c → c.size = 32 →
        ∀ Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL), Fo.depth = d →
        (∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (GridRowT.rootOfT m x)) →
        Fo.idx.Pairwise (· < ·) →
        (∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, GridRow.posN m.b[j] = x) →
        (∀ e ∈ Fo.cs, ∀ j : Fin N, GridRow.posN m.b[j] = e.1 * 2 ^ Fo.depth + e.2.j →
          famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
              (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF
                dK dP) OracleName.leaf e.2.inp =
            _root_.Run.bytesToDig (FlashVerify.Bytes.toBA m.lf[j])) →
        ∃ s : List (Dig 256), s.length = Fo.need ∧
          (runForest (K := K + 1) Fo s).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
            _root_.Fmt.oracle
            (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK
              dP)) = true) := by
  intro pub hs hA hst hcfg hc Fo hFd hR hidx hmem hleaf
  have hG := ForestGen.soundnessFTG (N := N) d hd hp hT balance pub hs hA hst
  exact runForest_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk Fo hFd hd hG hcfg hc hR hidx hmem hleaf

end FlashVerify.Merkle.NodeLaw.Exec
