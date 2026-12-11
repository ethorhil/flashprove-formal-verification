/-
FlashVerify/Merkle/LeafLawStored.lean: the leaf law at the executable family for the leaves of
STORED tables (number 174, start cfg), and the forest grid against `runForest` with leaves of own
or stored trees (docs/merkle-design.md, section 10).

At a leaf query whose body is the format's spelling of a stored leaf
(`spell2 174 (leafPlace …, 2^a + x, colBytes col ++ fill)`, which is upstream's `storedStr`, the
body `embX` writes where `storedOK` holds: OnBytes/TypedOracleCompiler/StringsStoredAt.lean:107)
and whose typed salt is the page's configuration digest c, then the salt (`leafSalt c salt`), the
executable family answers with `bytesToDig (Merkle.leafHash (Fmt.HO Fmt.oracle) sh c x (col, salt))`
for a stored shape sh.

  `leavesJ_stored`: the page's code of leaves (`leavesJ`) writes the call 174 at such a query
    (`leafCode_at`, OnBytes/TypedOracleCompiler/Run/RowsE3.lean:87; the test `leafOK2` asks the
    start to be cfg, `leafOK2_cfg` :128).
  `leafLaw_cutAll_stored`, `leafLaw_famFQ_stored`: hence the law at `famRun (cutAll C)` and at the
    executable family `famFQ … (prepF …)`.
  `leafLaw_famFQ_embX`: the same in upstream's `embX` spelling (stored symbol (x, col)).
  `SpellsLeafS`, `leaf_of_spellsS`; `SpellsLeafAny` (own or stored) and
    `runForest_famFQ_leavesAll`.
  `spellsLeafS_of_circuit`: the stored leaf digest from `Leaf.circuit`'s spec at a stored shape
    (tree 0) whose start input is c (`Leaf.spec_oracle`).
-/
import FlashVerify.Merkle.LeafLawExec

namespace FlashVerify.Merkle.LeafLaw
open Rom TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Iop TypedOracleCompiler.Run
open TypedOracleCompiler.Strings TypedOracleCompiler.Run.RowsE3
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- **The page's code of leaves writes the call 174 at the spelling of a stored leaf** under the
typed salt "cfg, then the salt". -/
theorem leavesJ_stored {I X : Type} {L : BatchProtocolWithLeafBody I X} {I0 X0 : Type}
    (L0 : _root_.Iop.BatchProtocol I0 X0) (sB : ℕ) (cfg : ByteArray) (e : L.Bd ≃ List Bool)
    (hcfg : cfg.size = 32)
    (sh : _root_.Fmt.Shape) (x : ℕ) (col : List UInt64) (salt : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (sB / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hs : salt.size = sB) (q : LeafIn L)
    (hb : e q.body = spell2 174 (_root_.Fmt.leafPlace sh.tree col.length (sB / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB)))
    (hsalt : q.salt = _root_.Run.leafSalt cfg salt) :
    (OnBytes.Maker.Page.leavesJ L0 (8 * sB) cfg e).lf.put q =
      some (_root_.Run.bytesToBits (_root_.Fmt.oStr 0 174
        (_root_.Fmt.leafPlace sh.tree col.length (sB / 8)) (2 ^ sh.a + x) cfg
        (_root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB) ++ salt))) := by
  unfold OnBytes.Maker.Page.leavesJ
  rw [LinkAlong.leavesAlong_put _ _ q ⟨e q.body, q.salt⟩ rfl]
  show (KeyLeaves.leafCode L0 (8 * sB) cfg).put ⟨e q.body, q.salt⟩ = _
  rw [hb, hsalt]
  exact leafCode_at L0 (8 * sB) sB rfl cfg _ 174 _ _ _
    (ok2_spell 174 _ _ _ (Or.inr rfl) hp hi) (rd2_spell 174 _ _ _ (by decide) hp hi) cfg salt hcfg hs
    (leafOK2_cfg _ cfg salt hcfg _)

/-- **The leaf law at the one cut of both files, at a stored leaf**, for a page whose code of
leaves is `leavesJ` at cfg: the answer is the digest of the reader's leaf hash (start cfg) over the
realised oracle. -/
theorem leafLaw_cutAll_stored {I X : Type} {L : BatchProtocolWithLeafBody I X} {K : ℕ}
    (C : OnBytes.K.Arm.BothCut L K) (bk : AllPts 256 K L → List Bool) {I0 X0 : Type}
    (L0 : _root_.Iop.BatchProtocol I0 X0) (sB : ℕ) (cfg : ByteArray) (e : L.Bd ≃ List Bool)
    (hX : C.P.leafX = (OnBytes.Maker.Page.leavesJ L0 (8 * sB) cfg e).lf.put) (hcfg : cfg.size = 32)
    (sh : _root_.Fmt.Shape) (hstored : sh.stored = true) (x : ℕ) (col : List UInt64)
    (salt : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (sB / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hs : salt.size = sB) (q : LeafIn L)
    (hb : e q.body = spell2 174 (_root_.Fmt.leafPlace sh.tree col.length (sB / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length sB)))
    (hsalt : q.salt = _root_.Run.leafSalt cfg salt) :
    PageRun.famRun (fun _ => L) (OnBytes.K.Arm.cutAll C) bk _root_.Run.oBits OracleName.leaf q =
      _root_.Run.bytesToDig (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh cfg x (col, salt)) := by
  rw [famRun_leaf _ bk q 174 _ _ cfg _ (by decide)
    (by rw [OnBytes.K.Arm.cutAll_leaf, hX]
        exact leavesJ_stored L0 sB cfg e hcfg sh x col salt hp hi hs q hb hsalt)]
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

/-- **The leaf law at the executable family, at a stored leaf.** At the typed oracle functions
that a run of `executableVerifier` binds, at the spelling of a stored leaf (number 174, salt of
`salt` bytes) under the typed salt "c, then the salt", the answer is the digest of the reader's
leaf hash (start c) over the realised oracle. -/
theorem leafLaw_famFQ_stored (hc : c.size = 32) (sh : _root_.Fmt.Shape) (hstored : sh.stored = true)
    (x : ℕ) (col : List UInt64) (sl : ByteArray)
    (hp : _root_.Fmt.leafPlace sh.tree col.length (salt / 8) < 2 ^ 48) (hi : 2 ^ sh.a + x < 2 ^ 64)
    (hs : sl.size = salt)
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL))
    (hb : q.body = spell2 174 (_root_.Fmt.leafPlace sh.tree col.length (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length salt)))
    (hsalt : q.salt = _root_.Run.leafSalt c sl) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q =
      _root_.Run.bytesToDig (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh c x (col, sl)) := by
  rw [famFQ_reads]
  exact LeafLaw.leafLaw_cutAll_stored (W4M.bothAt (L := carF DK DP runK runP rK rP depthReq early lk aL)
    (K := K) (_root_.Run.ckP .two) (DK.at frS.P.T.a) (DP.at frS.P.T.a) (front₀ rK) (join₀ rK)
    ByteArray.empty (front₀ rP) (join₀ rP) ByteArray.empty (fun z => some z) (fun z => some z) h₀ k c'
    (fun z => (z.1.map sp).getD default)
    (fun z => (match z.1 with
      | some x => okS x
      | none => false) && isAt serRecFull r₀ z.2.1 && isAt serRecFull r₀ z.2.2)
    frS.P.v c sR (Equiv.refl (List Bool)) (plF DK DP runK runP rK rP depthReq early lk aL) (serKF DK
        DP runK runP rK rP depthReq early lk aL) pubShapeTopFull (pubRestTopFull c) linkF (8 * salt)
        dK dP) bk W4M.L0 salt c (Equiv.refl (List Bool)) rfl hc sh hstored x col sl hp hi hs q hb
    hsalt

/-- **The same in upstream's spelling of a stored symbol** (`embX a salt cd (x, col)`,
OnBytes/TypedOracleCompiler/StringsStoredAt.lean:94), where upstream's test `storedOK` holds
(Run/Tag174.lean:245), at a stored shape of the tree 0 and the depth a. -/
theorem leafLaw_famFQ_embX (hc : c.size = 32) (sh : _root_.Fmt.Shape) (hstored : sh.stored = true)
    (h0 : sh.tree = 0) (cd : StrCode (ℕ × List UInt64)) (x : ℕ) (col : List UInt64) (sl : ByteArray)
    (hok : storedOK sh.a salt (x, col)) (hs : sl.size = salt)
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL))
    (hb : q.body = embX sh.a salt cd (x, col)) (hsalt : q.salt = _root_.Run.leafSalt c sl) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q =
      _root_.Run.bytesToDig (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh c x (col, sl)) := by
  have hp : _root_.Fmt.leafPlace sh.tree col.length (salt / 8) < 2 ^ 48 := by
    have h := hok.2.1
    dsimp only at h
    rw [h0]
    omega
  refine leafLaw_famFQ_stored DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk hc sh hstored x col sl hp hok.2.2 hs q ?_ hsalt
  rw [hb, embX_stored sh.a salt cd (x, col) hok, h0]
  rfl

/-- A check's leaf query is the format's spelling of a stored leaf (number 174, start c) whose leaf
hash (over the realised oracle) is d. -/
def SpellsLeafS (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (d : ByteArray) : Prop :=
  ∃ (sh : _root_.Fmt.Shape) (x : ℕ) (col : List UInt64) (sl : ByteArray),
    sh.stored = true ∧ _root_.Fmt.leafPlace sh.tree col.length (salt / 8) < 2 ^ 48 ∧
    2 ^ sh.a + x < 2 ^ 64 ∧ sl.size = salt ∧
    q.body = spell2 174 (_root_.Fmt.leafPlace sh.tree col.length (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes col ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen col.length salt)) ∧
    q.salt = _root_.Run.leafSalt c sl ∧
    d = Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) sh c x (col, sl)

theorem leaf_of_spellsS (hc : c.size = 32) (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL))
    (d : ByteArray) (h : SpellsLeafS DK DP runK runP rK rP depthReq early lk aL salt c q d) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q = _root_.Run.bytesToDig d := by
  obtain ⟨sh, x, col, sl, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  exact leafLaw_famFQ_stored DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk hc sh h1 x col sl h2 h3 h4 q h5 h6

/-- A check's leaf query spells a leaf of an own tree (164) or of a stored table (174, start c)
whose leaf hash is d. -/
def SpellsLeafAny (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (d : ByteArray) : Prop :=
  SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt q d ∨
    SpellsLeafS DK DP runK runP rK rP depthReq early lk aL salt c q d

theorem leaf_of_spellsAny (hc : c.size = 32)
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (d : ByteArray)
    (h : SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c q d) :
    famFQ DK DP runK runP rK rP depthReq early lk aL K bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP)
        OracleName.leaf q = _root_.Run.bytesToDig d := by
  rcases h with h | h
  · exact leaf_of_spells DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
      linkF dK dP bk q d h
  · exact leaf_of_spellsS DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
      linkF dK dP bk hc q d h

/-- **The forest grid against the executable's forest check, leaves of own or stored trees.**
`runForest_famFQ` with its leaf premise replaced by: each check's leaf query spells a leaf of a
chain's own tree or of a stored table whose leaf hash is the slot's public leaf digest. -/
theorem runForest_famFQ_leavesAll {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T d : ℕ}
    (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)) (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : GridRowT.OMsgFT N a T (F p)} (hG : GridRowT.ForestGT d m)
    (hcfg : FlashVerify.Bytes.toBA m.cfg = c) (hc : c.size = 32)
    (hR : ∀ x, Fo.treeRoot x = _root_.Run.bytesToDig (GridRowT.rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, GridRow.posN m.b[j] = x)
    (hspell : ∀ e ∈ Fo.cs, ∀ j : Fin N, GridRow.posN m.b[j] = e.1 * 2 ^ Fo.depth + e.2.j →
      SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c e.2.inp
        (FlashVerify.Bytes.toBA m.lf[j])) :
    ∃ s : List (Dig 256), s.length = Fo.need ∧
      (runForest (K := K + 1) Fo s).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
        _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
        = true :=
  runForest_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK
    dP bk Fo hFd hd hG hcfg hc hR hidx hmem (fun e he j hj =>
      leaf_of_spellsAny DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF
        dK dP bk hc e.2.inp _ (hspell e he j hj))

/-- **With the leaf circuit, at a stored table.** At a stored shape of the tree 0, a leaf digest
that `Leaf.circuit`'s spec gives (its start input the configuration digest c), on the leaf's domain,
is the reader's leaf hash over the realised oracle (`Leaf.spec_oracle`); so where the check's leaf
query spells the leaf circuit's column, salt and index under 174, the stored leaf premise holds. -/
theorem spellsLeafS_of_circuit {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] [Fact (p > 2^32)]
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL)) (sh : _root_.Fmt.Shape)
    {W s8 : ℕ} {xv : Leaf.Inputs W s8 (F p)} {o : Leaf.Output (F p)} (hspec : Leaf.Spec sh xv o)
    (hstored : sh.stored = true) (h0 : sh.tree = 0) (hW1 : 1 ≤ W) (hW : W < 2 ^ 24)
    (hs5 : 5 ≤ s8) (hs8 : s8 ≤ 8) (x : ℕ) (hv : xv.idx.value = 2 ^ sh.a + x)
    (hx : 2 ^ sh.a + x < 2 ^ 63)
    (hp : _root_.Fmt.leafPlace sh.tree W (salt / 8) < 2 ^ 48) (hsalt8 : salt = 8 * s8)
    (hst : Transcript.Call.wordsBA (xv.start.toList.map Narrow.Word.toU) = c)
    (hb : q.body = spell2 174 (_root_.Fmt.leafPlace sh.tree W (salt / 8), 2 ^ sh.a + x,
      _root_.Fmt.colBytes (xv.col.toList.map Narrow.Word.toU) ++
        _root_.Fmt.zeroBytes (_root_.Fmt.fillLen W salt)))
    (hq : q.salt = _root_.Run.leafSalt c
      (Transcript.Call.wordsBA (xv.salt.toList.map Narrow.Word.toU))) :
    SpellsLeafS DK DP runK runP rK rP depthReq early lk aL salt c q
      (Transcript.Call.wordsBA (o.toList.map Narrow.Word.toU)) := by
  have hl : (xv.col.toList.map Narrow.Word.toU).length = W := by simp
  refine ⟨sh, x, xv.col.toList.map Narrow.Word.toU,
    Transcript.Call.wordsBA (xv.salt.toList.map Narrow.Word.toU), hstored, by rw [hl]; exact hp,
    by omega, by rw [Transcript.Call.size_wordsBA]; simp [hsalt8],
    by rw [hl]; exact hb, hq, ?_⟩
  rw [← hst]
  exact Leaf.spec_oracle sh hspec (by rw [h0]; decide) (fun _ => h0) hW1 hW hs5 hs8 x hv hx

end FlashVerify.Merkle.LeafLaw.Exec

/- Checked (7 Nov 2026): each of leafLaw_famFQ_stored, leafLaw_famFQ_embX,
runForest_famFQ_leavesAll, spellsLeafS_of_circuit depends on propext, Classical.choice, Quot.sound
only (`#print axioms`). -/
