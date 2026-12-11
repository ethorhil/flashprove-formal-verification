/-
FlashVerify/Merkle/LeafLawExec.lean: the leaf hash of the executable family, and the forest grid
against `runForest` with the leaf premise discharged (docs/merkle-design.md, section 10).

At a leaf query whose body is the format's spelling of a leaf of a chain's own tree (number 164:
`spell2 164 (leafPlace …, 2^a + x, colBytes col ++ fill)`) and whose typed salt is the start, then
the salt (`leafSalt start salt`), the executable family answers with the digest of the reader's
leaf hash over the realised oracle, `Merkle.leafHash (Fmt.HO Fmt.oracle) sh start x (col, salt)`:

  `famRun_leaf`: at any cut that writes a leaf query as the call `oStr 0 n …` (n ≠ 162), the
    family's answer is `bytesToDig (HO oracle n …)`.
  `leavesJ_own`: the page's code of leaves (`leavesJ`) writes the call 164 at such a query
    (`leafCode_at`, OnBytes/TypedOracleCompiler/Run/RowsE3.lean:87).
  `leafLaw_cutAll_own`: hence the law at `famRun (cutAll C)` for a page whose `leafX` is `leavesJ`.
  `leafLaw_famFQ_own`: at the executable family `famFQ … (prepF …)` (by `famFQ_reads`), whose page
    takes `leavesJ L0 (8 * salt) c (Equiv.refl _)`.
  `runForest_famFQ_leaves`: `runForest_famFQ` with the leaf premise replaced by: each check's leaf
    query is the spelling of its slot's column and salt, and the slot's public leaf digest is that
    leaf hash.
  `runForest_famFQ_leafCircuit`: the same with the public leaf digests the outputs of
    `Leaf.circuit` (its spec, by `Leaf.spec_oracle`).
Stored tables' leaves (number 174, start cfg) are not covered here.
-/
import FlashVerify.Merkle.NodeLawExec
import FlashVerify.Leaf.Oracle
import OnBytes.TypedOracleCompiler.Run.RowsE3
import OnBytes.Maker.Page.LeafTakenAt

namespace FlashVerify.Merkle.LeafLaw
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open TypedOracleCompiler.Strings TypedOracleCompiler.Run.RowsE3
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- The realised oracle at a call other than 162 is the format's hash over it. -/
theorem oracle_call (n t i : ℕ) (st bs : ByteArray) (hn : n ≠ 162) :
    _root_.Fmt.oracle (_root_.Fmt.oStr 0 n t i st bs) = _root_.Fmt.HO _root_.Fmt.oracle n t i st bs := by
  unfold _root_.Fmt.HO
  rw [if_neg hn]

/-- **The leaf law at any cut that writes the leaf query as a call.** -/
theorem famRun_leaf {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (put : RealPts 256 K L → Option (List Bool)) (bk : AllPts 256 K L → List Bool) (q : LeafIn L)
    (n t i : ℕ) (st bs : ByteArray) (hn : n ≠ 162)
    (hput : put (.inl q) = some (_root_.Run.bytesToBits (_root_.Fmt.oStr 0 n t i st bs))) :
    PageRun.famRun (fun _ => L) put bk _root_.Run.oBits OracleName.leaf q =
      _root_.Run.bytesToDig (_root_.Fmt.HO _root_.Fmt.oracle n t i st bs) := by
  unfold PageRun.famRun
  simp only [PageRun.codeRun, PageRun.strR, hput]
  rw [_root_.Run.oBits_bytes _ (_root_.Run.plain_oStr 0 _ _ _ _ _ (Or.inl rfl)), oracle_call n t i st bs hn]
  rfl

/-- **The page's code of leaves writes the call 164 at the spelling of a leaf of a chain's own
tree.** -/
theorem leavesJ_own {I X : Type} {L : BatchProtocolWithLeafBody I X} {I0 X0 : Type}
    (L0 : _root_.Iop.BatchProtocol I0 X0) (sB : ℕ) (cfg : ByteArray) (e : L.Bd ≃ List Bool)
    (sh : _root_.Fmt.Shape) (x : ℕ) (col : List UInt64) (start salt : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (sB / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hst : start.size = 32) (hs : salt.size = sB) (q : LeafIn L)
    (hb : e q.body = spell2 164 (_root_.Fmt.leafPlace sh.tree col.length (sB / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB)))
    (hsalt : q.salt = _root_.Run.leafSalt start salt) :
    (OnBytes.Maker.Page.leavesJ L0 (8 * sB) cfg e).lf.put q =
      some (_root_.Run.bytesToBits (_root_.Fmt.oStr 0 164
        (_root_.Fmt.leafPlace sh.tree col.length (sB / 8)) (2 ^ sh.a + x) start
        (_root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB) ++ salt))) := by
  unfold OnBytes.Maker.Page.leavesJ
  rw [LinkAlong.leavesAlong_put _ _ q ⟨e q.body, q.salt⟩ rfl]
  show (KeyLeaves.leafCode L0 (8 * sB) cfg).put ⟨e q.body, q.salt⟩ = _
  rw [hb, hsalt]
  exact leafCode_at L0 (8 * sB) sB rfl cfg _ 164 _ _ _
    (ok2_spell 164 _ _ _ (Or.inl rfl) hp hi) (rd2_spell 164 _ _ _ (by decide) hp hi) start salt hst hs
    (leafOK2_own _ cfg _ (spell2_take 164 _).2)

/-- **The leaf law at the one cut of both files**, for a page whose code of leaves is `leavesJ`: at
the spelling of a leaf of a chain's own tree, the answer is the digest of the reader's leaf hash
over the realised oracle. -/
theorem leafLaw_cutAll_own {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : OnBytes.K.Arm.BothCut L K) (bk : AllPts 256 K L → List Bool) {I0 X0 : Type}
    (L0 : _root_.Iop.BatchProtocol I0 X0) (sB : ℕ) (cfg : ByteArray) (e : L.Bd ≃ List Bool)
    (hX : C.P.leafX = (OnBytes.Maker.Page.leavesJ L0 (8 * sB) cfg e).lf.put)
    (sh : _root_.Fmt.Shape) (hstored : sh.stored = false) (x : ℕ) (col : List UInt64)
    (start salt : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (sB / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hst : start.size = 32) (hs : salt.size = sB) (q : LeafIn L)
    (hb : e q.body = spell2 164 (_root_.Fmt.leafPlace sh.tree col.length (sB / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB)))
    (hsalt : q.salt = _root_.Run.leafSalt start salt) :
    PageRun.famRun (fun _ => L) (OnBytes.K.Arm.cutAll C) bk _root_.Run.oBits OracleName.leaf q =
      _root_.Run.bytesToDig (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh start x (col, salt)) := by
  rw [famRun_leaf _ bk q 164 _ _ start _ (by decide)
    (by rw [OnBytes.K.Arm.cutAll_leaf, hX]
        exact leavesJ_own L0 sB cfg e sh x col start salt hp hi hst hs q hb hsalt)]
  unfold Merkle.leafHash _root_.Fmt.leafBytes
  rw [hstored, hs]
  rfl

end FlashVerify.Merkle.LeafLaw

/-! ### At the executable family -/

namespace FlashVerify.Merkle.LeafLaw.Exec
open Rom Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.RunA OnBytes.Maker
    OnBytes.Maker.Page
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open TypedOracleCompiler.Run TypedOracleCompiler.Run.SerArm OnBytes.K.Arm.Pub
  VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open PV.MFull
open TypedOracleCompiler.Strings
open FlashVerify.Merkle.NodeLaw.Exec

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull) (depthReq : ℕ)
  (early : X → X) (lk : InteractiveOracleProof (RecFull × RecFull) (twoExternalStrings (2 ^ frS.P.T.a) _root_.Run.PQ.SgX))
  (aL : RoundSplits (LvOf DK DP runK runP rK rP depthReq early lk).link.shape) (salt : ℕ)
  (K : ℕ) (h₀ : _root_.Run.HId) (k : OnBytes.Params.KeyChains) (c' : OnBytes.Params.ProofChains)
  (sp : X → ByteArray × ByteArray) (okS : X → Bool) (r₀ : RecFull) (c : ByteArray) (sR : ℕ)
  (linkF : FbIn 256 (carF DK DP runK runP rK rP depthReq early lk aL) .link × Fin (K + 1 + 1) →
      Option (List Bool)) (dK dP : OnBytes.Maker.Page.Pd3)
  (bk : AllPts 256 (K + 1) (carF DK DP runK runP rK rP depthReq early lk aL) → List Bool)

/-- **The leaf law at the executable family.** At the typed oracle functions that a run of
`executableVerifier` binds, at the spelling of a leaf of a chain's own tree (salt of `salt` bytes),
the answer is the digest of the reader's leaf hash over the realised oracle. -/
theorem leafLaw_famFQ_own (sh : _root_.Fmt.Shape) (hstored : sh.stored = false) (x : ℕ)
    (col : List UInt64) (start sl : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (salt / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hst : start.size = 32) (hs : sl.size = salt)
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL))
    (hb : q.body = spell2 164 (_root_.Fmt.leafPlace sh.tree col.length (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length salt)))
    (hsalt : q.salt = _root_.Run.leafSalt start sl) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q =
      _root_.Run.bytesToDig (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh start x (col, sl)) := by
  rw [famFQ_reads]
  exact LeafLaw.leafLaw_cutAll_own (W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
    (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK)
    ByteArray.empty (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k c'
    (fun z => (z.1.map sp).getD default)
    (fun z => (match z.1 with
      | some x => okS x
      | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
    frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL) (serKF DK
        DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF (8 * salt)
        dK dP) bk W4M.L0 salt c (Equiv.refl (List Bool)) rfl sh hstored x col start sl hp hi hst hs q hb
    hsalt

/-- A check's leaf query is the format's spelling of a leaf of a chain's own tree whose leaf hash
(over the realised oracle) is d. -/
def SpellsLeaf (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (d : ByteArray) : Prop :=
  ∃ (sh : _root_.Fmt.Shape) (x : ℕ) (col : List UInt64) (start sl : ByteArray),
    sh.stored = false ∧ _root_.Fmt.leafPlace sh.tree col.length (salt / 8) < 2 ^ 48 ∧
    2 ^ sh.a + x < 2 ^ 64 ∧ start.size = 32 ∧ sl.size = salt ∧
    q.body = spell2 164 (_root_.Fmt.leafPlace sh.tree col.length (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length salt)) ∧
    q.salt = _root_.Run.leafSalt start sl ∧
    d = Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh start x (col, sl)

theorem leaf_of_spells (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (d : ByteArray)
    (h : SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt q d) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q = _root_.Run.bytesToDig d := by
  obtain ⟨sh, x, col, start, sl, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
  exact leafLaw_famFQ_own DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk sh h1 x col start sl h2 h3 h4 h5 q h6 h7

/-- **The forest grid against the executable's forest check, leaves included.** `runForest_famFQ`
with its leaf premise replaced by: each check's leaf query spells a leaf of a chain's own tree whose
leaf hash is the slot's public leaf digest. -/
theorem runForest_famFQ_leaves {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T d : ℕ}
    (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)) (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : GridRowT.OMsgFT N a T (F p)} (hG : GridRowT.ForestGT d m)
    (hcfg : FlashVerify.Bytes.toBA m.cfg = c) (hc : c.size = 32)
    (hR : ∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (GridRowT.rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, GridRow.posN m.b[j] = x)
    (hspell : ∀ e ∈ Fo.cs, ∀ j : Fin N, GridRow.posN m.b[j] = e.1 * 2 ^ Fo.depth + e.2.j →
      SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt e.2.inp
        (FlashVerify.Bytes.toBA m.lf[j])) :
    ∃ s : List (Dig 256), s.length = Fo.need ∧
      (runForest (K := K + 1) Fo s).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
        _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
        = true :=
  runForest_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK
    dP bk Fo hFd hd hG hcfg hc hR hidx hmem (fun e he j hj =>
      leaf_of_spells DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF
        dK dP bk e.2.inp _ (hspell e he j hj))

/-- **With the leaf circuit.** A leaf digest that `Leaf.circuit`'s spec gives, on the leaf's
domain, is the reader's leaf hash over the realised oracle (`Leaf.spec_oracle`); so where each
check's leaf query spells the leaf circuit's column, salt, start and index, and the slot's public
leaf digest is that circuit's output, the leaf premise holds. -/
theorem spellsLeaf_of_circuit {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] [Fact (p > 2^32)]
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (sh : _root_.Fmt.Shape)
    {W s8 : ℕ} {xv : Leaf.Inputs W s8 (F p)} {o : Leaf.Output (F p)} (hspec : Leaf.Spec sh xv o)
    (hT : sh.tree < 2 ^ 16) (hstored : sh.stored = false) (hW1 : 1 ≤ W) (hW : W < 2 ^ 24)
    (hs5 : 5 ≤ s8) (hs8 : s8 ≤ 8) (x : ℕ) (hv : xv.idx.value = 2 ^ sh.a + x)
    (hx : 2 ^ sh.a + x < 2 ^ 63)
    (hp : _root_.Fmt.leafPlace sh.tree W (salt / 8) < 2 ^ 48) (hsalt8 : salt = 8 * s8)
    (hb : q.body = spell2 164 (_root_.Fmt.leafPlace sh.tree W (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes (xv.col.toList.map Narrow.Word.toU) ++
        _root_.Fmt.zeroBytes (_root_.Fmt.fillLen W salt)))
    (hq : q.salt = _root_.Run.leafSalt (Transcript.Call.wordsBA (xv.start.toList.map Narrow.Word.toU))
      (Transcript.Call.wordsBA (xv.salt.toList.map Narrow.Word.toU))) :
    SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt q
      (Transcript.Call.wordsBA (o.toList.map Narrow.Word.toU)) := by
  have hl : (xv.col.toList.map Narrow.Word.toU).length = W := by simp
  refine ⟨sh, x, xv.col.toList.map Narrow.Word.toU,
    Transcript.Call.wordsBA (xv.start.toList.map Narrow.Word.toU),
    Transcript.Call.wordsBA (xv.salt.toList.map Narrow.Word.toU), hstored, by rw [hl]; exact hp,
    by omega, by rw [Transcript.Call.size_wordsBA]; simp, by rw [Transcript.Call.size_wordsBA]; simp [hsalt8],
    by rw [hl]; exact hb, hq, ?_⟩
  exact Leaf.spec_oracle sh hspec hT (fun h => absurd h (by rw [hstored]; decide)) hW1 hW hs5 hs8 x hv hx

end FlashVerify.Merkle.LeafLaw.Exec
