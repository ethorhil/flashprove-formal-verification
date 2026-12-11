import FlashVerify.Arm.H4Duty
import FlashVerify.Arm.View

/-!
# `hchk`: the witness ↔ file link, per check (W-HCHK-2, arm-ties, 13 Nov)

`h4_of_duties` (`Arm/H4Duty.lean`) owes, per check of h3's forests, a leaf digest `lf` with
`PathOKA c (digToBytes (Fo.treeRoot 0)) Fo.depth ch.2.j lf (ch.2.path.map digToBytes)` and
`SpellsLeafAny ch.2.inp lf`. The arm step checks every opened leaf `l` against its planned slot `p`
(`slotOK`, inside `opensOK`, kind (a)). This file builds the bridge in three layers.

* **A, per leaf** (`hchk_leaf`): from `slotOK X p l = true` take `lf` the leaf hash of `l`'s column
  and salt **over the realised oracle**, `leafHash (HO oracle) p.sh p.start l.pos (l.column, l.salt)`.
  - `PathOKA` is `pathOKB` (`pathOKA_eq_pathOKB`, by `rfl`: `vtx` is an abbrev of `vhT`);
  - the hash bridge is NOT free: `slotOK` hashes with `Fmt.formatHash`, the leaf law with
    `Fmt.HO Fmt.oracle`; they agree on the domain only (`Fmt.HO_oracle`). Its premise is the named
    clause `LeafDom p l` (`Fmt.hDom` at the leaf's own label), kind (a); from it also follow the
    leaf law's numeric side conditions (`leafPlace < 2^48`, `2^a + x < 2^64`, `start.size = 32`);
  - the root: `digToBytes (bytesToDig root) = root` at 32 bytes, which the path fold gives.
* **B, per check** (`hchk_of_align`): `hchk` from a per-check alignment `CheckAligned` (the check's
  leaf number, path, root and depth are those of a planned (slot, leaf) pair passing `slotOK`, and its
  leaf input spells that leaf).
* **C, the zip** (`slotOK_of_zip`): every (want, leaf) pair of the block passes the want's slot,
  from `wants_slots`' `SlotTo` zip and `opensOK_spec`'s zip.
-/

namespace FlashVerify.Arm.Checks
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
open FlashVerify.Merkle.LeafLaw.Exec
open FlashVerify.Arm.Forest
open FlashVerify.Contract (OpenedLeaf)
open FlashVerify.Lane.Head.MerkleGrid (foldPath)

/-! ### Layer A: one leaf -/

/-- **Bridge 1.** Head's path check (`PathOKA`, folding `vtx`) is the arm's (`pathOKB`, folding
`GridRowT.vhT`): `vtx` is an abbrev of `vhT`. -/
theorem pathOKA_eq_pathOKB : PathOKA = pathOKB := rfl

/-- **The leaf hash's domain clause (kind (a), a witness-format refusal).** `Fmt.hDom` at the leaf
label of `l` under slot `p`: number `leafNo p.sh.stored`, place `leafPlace p.sh.tree W (salt/8)`,
index `2^a + l.pos`, start `p.start`, bytes `leafBytes l.column l.salt`. It says: the place is below
`2^48`, the index below `2^63`, the bytes at most `2^32 - 144`, the start 32 bytes, and the leaf
shape law `leafOK` (1 ≤ W, salt of 5 to 8 words, tree 0 for a stored leaf, the bytes' fill zero).
The arm step's `slotOK` does NOT check it; it is the clause on which `formatHash` (what `slotOK`
hashes with) and `HO oracle` (what the leaf law speaks of) agree. -/
def LeafDom (p : Slot) (l : OpenedLeaf) : Prop :=
  _root_.Fmt.hDom (_root_.Fmt.leafNo p.sh.stored)
    (_root_.Fmt.leafPlace p.sh.tree l.column.length (l.salt.size / 8)) (2 ^ p.sh.a + l.pos) p.start
    (_root_.Fmt.leafBytes l.column l.salt) = true

/-- **Bridge 2 (the hash).** On the domain, the leaf hash over the realised oracle is the direct
call `slotOK` makes (`Fmt.HO_oracle`). -/
theorem leafHash_HO {p : Slot} {l : OpenedLeaf} (hD : LeafDom p l) :
    Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) p.sh p.start l.pos (l.column, l.salt) =
      Merkle.leafHash _root_.Fmt.formatHash p.sh p.start l.pos (l.column, l.salt) := by
  unfold Merkle.leafHash
  exact _root_.Fmt.HO_oracle _ _ _ _ _ hD

/-- The domain clause's numeric parts, as the leaf law states them. -/
theorem leafDom_bounds {p : Slot} {l : OpenedLeaf} (hD : LeafDom p l) :
    _root_.Fmt.leafPlace p.sh.tree l.column.length (l.salt.size / 8) < 2 ^ 48 ∧
      2 ^ p.sh.a + l.pos < 2 ^ 64 ∧ p.start.size = 32 := by
  unfold LeafDom _root_.Fmt.hDom at hD
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ht⟩, _⟩, hi⟩, _⟩, hs⟩, _⟩, _⟩ := hD
  have hb : _root_.Fmt.treeBound (_root_.Fmt.leafNo p.sh.stored) = 2 ^ 48 := by
    unfold _root_.Fmt.leafNo; split <;> rfl
  rw [hb] at ht
  unfold _root_.Fmt.idxOK at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨ht, lt_trans hi.1.1 (by decide), hs⟩

/-- The path fold of 32-byte digests under the vertex hash is 32 bytes. -/
theorem size_foldPath (cfg : ByteArray) :
    ∀ (j : ℕ) (x : ByteArray) (path : List ByteArray), x.size = 32 →
      (foldPath (Merkle.GridRowT.vhT cfg) j x path).size = 32
  | _, _, [], hx => hx
  | j, x, s :: ss, _ => by
    simp only [foldPath]
    apply size_foldPath
    split <;>
    · unfold Merkle.GridRowT.vhT FlashVerify.Merkle.Proto.vh
      rw [_root_.Fmt.size_H]; rfl


/-- **The spelling of a leaf input** (`body`, `qsalt`) as the leaf `l` under slot `p`, at the
chain plan's salt bytes `salt` and the configuration digest `c`: the body is the format's string
`spell2 (leafNo stored)` of the leaf's place, index `2^a + l.pos` and padded column; the salt is the
leaf salt behind the slot's start; a stored slot starts at `c`. For a check of h3's forests this is
the embedding `EmbS`/`EmbE` at the opening of `l` (own: `emb1_fit`, tree at most 63 deep; stored:
`embX_stored`, under `storedOK`). -/
def SpellsAt (salt : ℕ) (c : ByteArray) (p : Slot) (l : OpenedLeaf) (body : List Bool)
    (qsalt : List Bool) : Prop :=
  body = spell2 (_root_.Fmt.leafNo p.sh.stored)
      (_root_.Fmt.leafPlace p.sh.tree l.column.length (salt / 8), 2 ^ p.sh.a + l.pos,
        _root_.Fmt.colBytes l.column ++ _root_.Fmt.zeroBytes (_root_.Fmt.fillLen l.column.length salt)) ∧
    qsalt = _root_.Run.leafSalt p.start l.salt ∧ (p.sh.stored = true → p.start = c)

section
variable {Xt : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : Xt × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull) (depthReq : ℕ)
  (early : Xt → Xt) (lk : InteractiveOracleProof (RecFull × RecFull) (twoExternalStrings (2 ^ frS.P.T.a) _root_.Run.PQ.SgX))
  (aL : RoundSplits (LvOf DK DP runK runP rK rP depthReq early lk).link.shape) (salt : ℕ)
  (c : ByteArray)

/-- **Layer A: one leaf that passed its slot.** If the arm step's `slotOK X p l` holds (kind (a)) at
a slot with root `root`, the configuration is `c` and the slot's salt bytes are the plan's `salt`,
then with `lf` the leaf hash of `l` over the realised oracle: `lf`'s path check passes at
`digToBytes (bytesToDig root)` and the digests' bytes of `l`'s path, and a leaf input that spells `l`
(`SpellsAt`) satisfies the own-or-stored leaf law at `lf`. The hash bridge is the named `LeafDom`. -/
theorem hchk_leaf (X : BCtx) (p : Slot) (l : OpenedLeaf) (root : ByteArray)
    (q : LeafIn (carF DK DP runK runP rK rP depthReq early lk aL))
    (hok : slotOK X p l = true) (hr : p.root = some root)
    (hcfg : X.cfg = c) (hsalt : p.saltB = salt) (hD : LeafDom p l)
    (hsp : SpellsAt salt c p l q.body q.salt) :
    PathOKA c (_root_.Run.digToBytes (_root_.Run.bytesToDig root)) p.sh.a l.pos
        (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) p.sh p.start l.pos (l.column, l.salt))
        ((l.path.map _root_.Run.bytesToDig).map _root_.Run.digToBytes) = true ∧
      SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c q
        (Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) p.sh p.start l.pos (l.column, l.salt)) := by
  unfold slotOK at hok
  rw [hr] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hsz, hpath⟩ := hok
  obtain ⟨h1, -, h3, -, h5⟩ := pathOKB_spec hpath
  have hrs : root.size = 32 := h5 ▸ size_foldPath X.cfg _ _ _ h1
  have hroot : _root_.Run.digToBytes (_root_.Run.bytesToDig root) = root :=
    _root_.Run.TieTree.dig_bytes root hrs
  have hp : (l.path.map _root_.Run.bytesToDig).map _root_.Run.digToBytes = l.path := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id l.path]
    exact List.map_congr_left fun x hx => _root_.Run.TieTree.dig_bytes x (h3 x hx)
  refine ⟨?_, ?_⟩
  · rw [hroot, hp, leafHash_HO hD, pathOKA_eq_pathOKB, ← hcfg]
    exact hpath
  · unfold SpellsLeafAny SpellsLeaf SpellsLeafS
    obtain ⟨hpl, hx, hst⟩ := leafDom_bounds hD
    have hsl : l.salt.size = salt := hsz.trans hsalt
    rw [hsl] at hpl
    obtain ⟨hb, hqs, hc⟩ := hsp
    cases hs : p.sh.stored
    · refine Or.inl ⟨p.sh, l.pos, l.column, p.start, l.salt, hs, hpl, hx, hst, hsl, ?_, hqs, rfl⟩
      rw [hb, hs] <;> rfl
    · have hpc := hc hs
      refine Or.inr ⟨p.sh, l.pos, l.column, l.salt, hs, hpl, hx, hsl, ?_, ?_, ?_⟩
      · rw [hb, hs] <;> rfl
      · rw [hqs, hpc]
      · rw [hpc]

/-! ### Layer B: every check of the forests -/

/-- **A check aligned with a planned leaf.** Some chain context `X` (configuration `c`) and slot
`p` (salt bytes `salt`, root `root`), with a leaf `l` that passed `slotOK X p l` (kind (a)), the
domain clause `LeafDom p l` (kind (a)), and the check's leaf number, path, leaf input, and its
forest's root and depth are `l`'s position, `l`'s path as digests, the spelling of `l`, `root` as a
digest and the slot's depth. -/
def CheckAligned (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL))
    (ch : ℕ × Check 256 (carF DK DP runK runP rK rP depthReq early lk aL)) : Prop :=
  ∃ (X : BCtx) (p : Slot) (l : OpenedLeaf) (root : ByteArray),
    slotOK X p l = true ∧ p.root = some root ∧ X.cfg = c ∧ p.saltB = salt ∧ LeafDom p l ∧
    SpellsAt salt c p l ch.2.inp.body ch.2.inp.salt ∧
    ch.2.j = l.pos ∧ ch.2.path = l.path.map _root_.Run.bytesToDig ∧
    Fo.treeRoot 0 = _root_.Run.bytesToDig root ∧ Fo.depth = p.sh.a

/-- **Layer B: `hchk` from the alignment.** If every check of every forest is aligned with a
planned leaf that passed its slot, `h4_of_duties`' `hchk` holds. -/
theorem hchk_of_align (Fs : List (Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)))
    (h : ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs,
      CheckAligned DK DP runK runP rK rP depthReq early lk aL salt c Fo ch) :
    ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs, ∃ lf : ByteArray,
      PathOKA c (_root_.Run.digToBytes (Fo.treeRoot 0)) Fo.depth ch.2.j lf
          (ch.2.path.map _root_.Run.digToBytes) = true ∧
        SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c ch.2.inp lf := by
  intro Fo hFo ch hch
  obtain ⟨X, p, l, root, hok, hr, hcfg, hsalt, hD, hsp, hj, hpa, hrt, hd⟩ := h Fo hFo ch hch
  refine ⟨Merkle.leafHash (_root_.Fmt.HO _root_.Fmt.oracle) p.sh p.start l.pos (l.column, l.salt), ?_⟩
  rw [hj, hpa, hrt, hd]
  exact hchk_leaf DK DP runK runP rK rP depthReq early lk aL salt c X p l root ch.2.inp hok hr hcfg
    hsalt hD hsp

end

/-! ### Layer C: the block's (want, leaf) pairs pass the wants' slots -/

/-- **The zip.** If the wants pair up with the planned slots (`SlotTo`, `wants_slots`) and the
leaves pass the planned slots (`opensOK_spec`, kind (a)), every (want, leaf) pair of the zip passes
the want's own slot `slotFor`. -/
theorem slotOK_of_zip {X : BCtx} {slotFor : Want → Slot} :
    ∀ {wants : List Want} {plan : List Slot} {ls : List OpenedLeaf},
      List.Forall₂ (SlotTo X slotFor) wants plan →
      List.Forall₂ (fun p l => slotOK X p l = true) plan ls →
      ∀ wl ∈ wants.zip ls, slotOK X (slotFor wl.1) wl.2 = true
  | _, _, _, .nil, _, wl, hwl => by simp at hwl
  | _ :: _, _ :: _, _, .cons hw hW, .cons hl hL, wl, hwl => by
    simp only [List.zip_cons_cons, List.mem_cons] at hwl
    rcases hwl with rfl | hwl
    · exact hw _ hl
    · exact slotOK_of_zip hW hL wl hwl

/-- **A leaf of a tree's table passes that tree's want slot.** For the pairs `ps` of the zip, every
leaf `treesOf` files under tree `j` answers a want `.tree j x` and passes `slotFor (.tree j x)`. -/
theorem slotOK_of_leavesAt {X : BCtx} {slotFor : Want → Slot} {wants : List Want}
    {plan : List Slot} {ls : List OpenedLeaf}
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls) {j : ℕ} {l : OpenedLeaf}
    (hl : l ∈ leavesAt j (wants.zip ls)) :
    ∃ x, (Want.tree j x, l) ∈ wants.zip ls ∧ slotOK X (slotFor (.tree j x)) l = true := by
  obtain ⟨x, hx⟩ := mem_leavesAt.1 hl
  exact ⟨x, hx, slotOK_of_zip hW hL _ hx⟩

end FlashVerify.Arm.Checks

/-! ### At `h4_of_duties`: the types meet -/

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

/-- **h4 of `armBAt_of_duties` from the alignment**: `h4_of_duties` with its last premise `hchk`
discharged by `hchk_of_align` from the per-check alignment `CheckAligned` (whose parts are marked
there). -/
theorem h4_of_aligned (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe)) {Coll : Prop}
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32)
    (hS : ForestSideL CVe Coll)
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (hal : ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs, CheckAligned DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G).logLeaves
      G.early LKs ALs (saltG G) c Fo ch) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨ Coll :=
  h4_of_duties (G := G) (c := c) (DK := DK) (a₀ := a₀) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
    (runK := runK) (Fd := Fd) (ds := ds) (xs := xs) (dec := dec) h₀ sp okS sR linkF dK dP O e x πB ρ rts Fs hO hc
    hS h3 (hchk_of_align DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G).logLeaves G.early LKs ALs
      (saltG G) c Fs hal)

end H4Duties
end LPFD.Full
