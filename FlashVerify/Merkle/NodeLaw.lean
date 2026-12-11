/-
FlashVerify/Merkle/NodeLaw.lean: the compiled verifier's node hash at the executable oracle is
FlashProve's vertex hash (docs/merkle-design.md, section 8).

`executableVerifier` runs the compiled verifier at the typed oracle functions `famFQ … (prepF …)`
(`fastFAt`, Johnson/Top/Fire/Code/Vals/FastFull.lean, `famBound_eq`), which are what the writing side
`mF` reads out of the hash function `gOf Fmt.oracle` (`famFQ_reads`, Johnson/PV/MFullQ.lean): that is
`PageRun.famRun` at the cut `cutAll (bothAt …)`, whose string at a vertex query is the format's call
166 under the page's cfg (`cutAll_node`, Johnson/PV/WordAll.lean; `pNodeAt_put`,
OnBytes/TypedOracleCompiler/Run/Node178.lean).

  `oracle_vertex`: the realised oracle at the call 166 is `vh cfg l r` (32-byte cfg, l, r).
  `famRun_node`: at any cut that writes vertex queries as the call 166, the family's node hash of two
    32-byte digests is the digest of `vh cfg l r`.
  `nodeLaw_cutAll`: the same at `cutAll C`, cfg := `C.P.cfg`.
  `nodeLaw_famFQ`: the same at the executable family, cfg := the configuration's digest c.
  `runForest_famFQ`: hence the forest grid's ensemble (`GridRowT.soundnessFT`) gives `runForest` at
    the executable family, with no hypothesis on the hash.
-/
import FlashVerify.Merkle.GridRowT
import Johnson.PV.WordAll
import Johnson.PV.MvPrepQ
import OnBytes.TypedOracleCompiler.Run.Node178

namespace FlashVerify.Merkle.NodeLaw
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- The realised oracle at a vertex call is FlashProve's vertex hash. -/
theorem oracle_vertex (cfg l r : ByteArray) (hc : cfg.size = 32) (hl : l.size = 32)
    (hr : r.size = 32) :
    _root_.Fmt.oracle (_root_.Fmt.oStr 0 166 0 0 cfg (l ++ r)) = Proto.vh cfg l r := by
  have h := _root_.Fmt.HO_oracle 166 0 0 cfg (l ++ r) (Vertex.hDom_vertex cfg l r hc hl hr)
  unfold _root_.Fmt.HO at h
  rw [if_neg (by decide)] at h
  exact h

/-- **The node law at any cut that writes vertices as the call 166.** -/
theorem famRun_node {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (put : RealPts 256 K L → Option (List Bool)) (bk : AllPts 256 K L → List Bool) (cfg : ByteArray)
    (hput : ∀ a b : List Bool, a.length = 256 → b.length = 256 →
      put (.inr (.inl (a, b))) = some (_root_.Run.bytesToBits
        (_root_.Fmt.oStr 0 166 0 0 cfg (_root_.Run.bitsToBytes a ++ _root_.Run.bitsToBytes b))))
    (hc : cfg.size = 32) (l r : ByteArray) (hl : l.size = 32) (hr : r.size = 32) :
    nodeG (PageRun.famRun (fun _ => L) put bk _root_.Run.oBits) (_root_.Run.bytesToDig l)
        (_root_.Run.bytesToDig r) = _root_.Run.bytesToDig (Proto.vh cfg l r) := by
  have e1 : _root_.Run.bitsToBytes (List.ofFn (_root_.Run.bytesToDig l)) = l :=
    _root_.Run.TieTree.dig_bytes l hl
  have e2 : _root_.Run.bitsToBytes (List.ofFn (_root_.Run.bytesToDig r)) = r :=
    _root_.Run.TieTree.dig_bytes r hr
  have hs := hput (List.ofFn (_root_.Run.bytesToDig l)) (List.ofFn (_root_.Run.bytesToDig r))
    List.length_ofFn List.length_ofFn
  rw [e1, e2] at hs
  unfold nodeG PageRun.famRun
  simp only [PageRun.codeRun, PageRun.strR, hs]
  rw [_root_.Run.oBits_bytes _ (_root_.Run.plain_oStr 0 _ _ _ _ _ (Or.inl rfl)),
    oracle_vertex cfg l r hc hl hr]
  rfl

/-- **The node law at the one cut of both files.** -/
theorem nodeLaw_cutAll {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : OnBytes.K.Arm.BothCut L K) (bk : AllPts 256 K L → List Bool) (hc : C.P.cfg.size = 32) :
    ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      nodeG (PageRun.famRun (fun _ => L) (OnBytes.K.Arm.cutAll C) bk _root_.Run.oBits)
          (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) =
        _root_.Run.bytesToDig (Proto.vh C.P.cfg l r) :=
  fun l r hl hr => famRun_node _ bk C.P.cfg (fun a b ha hb => by
    rw [OnBytes.K.Arm.cutAll_node, ← pNodeAt_166, pNodeAt_put 166 _ a b ha hb]) hc l r hl hr

end FlashVerify.Merkle.NodeLaw

/-! ### At the fast family of a prepared value (`W4M.famPrepQ`, Johnson/PV/MvPrepQ.lean) -/

namespace FlashVerify.Merkle.NodeLaw.Prep
open Rom _root_.Compile TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
    TypedOracleCompiler.Run.PageRun
open OnBytes.K.Arm OnBytes.K.Arm.FileInj OnBytes.K.Arm.ProofFront OnBytes.Maker OnBytes.Maker.Page
    Johnson.RunOne
open OnBytes.Flat (tlAns)
open _root_.Compile.Joined (JoinMsg)
open _root_.Run.PQ (CK)
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run (HId)
open W4M

variable {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}

variable (C : CK) (DK DP : WholeD)
  (tFk : FrontMsg (List OnBytes.E)) (tJk : JoinMsg (List OnBytes.E) ByteArray) (t3k : ByteArray)
  (tFp : FrontMsg (List OnBytes.E)) (tJp : JoinMsg (List OnBytes.E) ByteArray) (t3p : ByteArray)
  (rdK : PBt L .test → Option (PlainPart (chainsOf C DK tFk tJk t3k).sh (chainsOf C DK tFk tJk t3k).ann))
  (rdP : PBt L .onl → Option (PlainPart (chainsOf C DP tFp tJp t3p).sh (chainsOf C DP tFp tJp t3p).ann))
  (h₀ : HId) (k : OnBytes.Params.KeyChains) (c' : OnBytes.Params.ProofChains)
  (req : X → ByteArray × ByteArray) (okX : X → Bool)
  (v : ℕ) (c : ByteArray) (sR : ℕ) (bdE : L.Bd ≃ List Bool)
  (p0 : PBt L .test) (serK : Ser (PBt L .test)) (sh : Bits) (rest : ByteArray)
  (linkF : FbIn 256 L .link × Fin (K + 1 + 1) → Option (List Bool)) (nb : ℕ) (dK dP : Pd3)
  (bk : AllPts 256 (K + 1) L → List Bool) (mK mP : ℕ → ℕ)

/-- **The node law at the fast family of a prepared value**, at the realised oracle: the node hash
of two 32-byte digests is the digest of FlashProve's vertex hash under the configuration's digest c.
At full size `PV.MFull.famFQ … (prepF …)` (the family `fastFAt` binds, `famBound_eq`) is this
family at `prepF := W4M.prepAt …` (Johnson/PV/MFull.lean:187): the theorem applies there once
Johnson.PV.MFull is built. -/
theorem nodeLaw_famPrepQ (hc : c.size = 32) :
    ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      nodeG (famPrepQ (prepAt C DK DP tFk tJk t3k tFp tJp t3p rdK rdP h₀ k c' req okX v c sR bdE p0
          serK sh rest linkF nb dK dP) bk _root_.Fmt.oracle mK mP)
          (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) =
        _root_.Run.bytesToDig (Proto.vh c l r) := by
  intro l r hl hr
  unfold nodeG
  rw [famPrepQ_reads]
  exact NodeLaw.nodeLaw_cutAll (bothAt C DK DP tFk tJk t3k tFp tJp t3p rdK rdP h₀ k c' req okX v c
    sR bdE p0 serK sh rest linkF nb dK dP) bk hc l r hl hr

end FlashVerify.Merkle.NodeLaw.Prep

/-! ### The forest grid against `runForest` at a family read out of the realised oracle -/

namespace FlashVerify.Merkle.NodeLaw
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- **The forest grid against the compiled verifier's forest check, at any family that is read out
of `Fmt.oracle` through a cut of both files.** Hypothesis `hg`: the typed oracle functions g are
`famRun (cutAll C) bk oBits` at the vertex oracle. At the executable family
(`PV.MFull.famFQ … (prepF …)`) this is `PV.MFull.famFQ_reads` (Johnson/PV/MFullQ.lean:62, by
unfolding `mF = toImplV (W4M.mAt …)` and `mAt = mVOf (bothAt …) bk`), not checked here because
Johnson.PV.MFull is not built; at the general prepared family it is `W4M.famPrepQ_reads`
(`nodeLaw_famPrepQ`). -/
theorem runForest_of_famRun {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T d : ℕ}
    {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : OnBytes.K.Arm.BothCut L K) (bk : AllPts 256 K L → List Bool)
    (g : Rom.Fam (typedOracleFamily 256 K L))
    (hg : ∀ q, g OracleName.node q =
      PageRun.famRun (fun _ => L) (OnBytes.K.Arm.cutAll C) bk _root_.Run.oBits OracleName.node q)
    (hc : C.P.cfg.size = 32)
    (Fo : Forest 256 L) (hFd : Fo.depth = d) (hd : d ≤ a) {m : GridRowT.OMsgFT N a T (F p)}
    (hG : GridRowT.ForestGT d m) (hcfg : FlashVerify.Bytes.toBA m.cfg = C.P.cfg)
    (hR : ∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (GridRowT.rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, GridRow.posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, GridRow.posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = _root_.Run.bytesToDig (FlashVerify.Bytes.toBA m.lf[k])) :
    ∃ s : List (Dig 256), s.length = Fo.need ∧ (runForest (K := K) Fo s).det g = true := by
  refine GridRowT.runForest_of_nodeLaw g Fo hFd hd hG (fun l r hl hr => ?_) hR hidx hmem hleaf
  rw [hcfg]
  unfold nodeG
  rw [hg]
  exact nodeLaw_cutAll C bk hc l r hl hr

end FlashVerify.Merkle.NodeLaw
