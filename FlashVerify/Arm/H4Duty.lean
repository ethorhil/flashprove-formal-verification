import FlashVerify.Arm.Forest
import FlashVerify.Arm.DutyTop
import FlashVerify.Merkle.LeafLawStored
import OnBytes.Maker.ListedWhole

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: h4 of `armBAt_of_duties` at h3's forests

`h4_of_duties`: for the forests Fs that h3 gives (`forestsOfX … = some Fs`), the forests pass at
the verifier's own reads, or `Coll` (Head's `ForestSide`, kept as the premise `hS`).

* **Stored forests need the stored leaf law.** `h4_of_slots` (Forest.lean) asks every forest's
  checks to satisfy `SpellsLeaf` (own leaves only: `sh.stored = false`, call 164). h3's forests
  include the stored ones (`forestExtL`, call 174, start c), which satisfy `SpellsLeafS` instead.
  So this file runs the match at `SpellsLeafAny` (`runForests_famFQ_matchAny`, `h4_of_slotsAny`),
  using `leaf_of_spellsAny` (LeafLawStored.lean).
* **(c) facts proved here**: `SortedRd` of `rdWhole`'s read lists (`sortedRd_rdWhole`: every list
  is a `risingOf`, deduplicated and merge-sorted) and the stored read positions rising
  (`rising_rdEWhole`). With `forestsOfX_tree0` every forest of h3 is then a tree-0 forest with
  rising leaf numbers.
* **No path or root premise**: a check's path digests and its tree's root are taken as bytes by
  `digToBytes` (`bytesToDig ∘ digToBytes = id`), so `slotsFor_of_checks`' `hpath` and the root's
  32 bytes hold by themselves (`slotsFor_of_dig`).
* **What is left per check** (`hchk`, (a)): the arm step's path check `PathOKA` at the check's own
  digests (root `digToBytes (treeRoot 0)`, path `path.map digToBytes`) for some 32-byte leaf
  digest lf, and the leaf law `SpellsLeafAny` at lf (the check's leaf query spells the leaf whose
  hash is lf).
-/

namespace FlashVerify.Arm.H4Duty
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open OnBytes.Maker _root_.Run _root_.Run.PQ
open FlashVerify.Arm.Forest

/-- 256 bits, as 32 bytes, as 256 bits, are themselves. -/
theorem bytesToDig_digToBytesA (d : Dig 256) : bytesToDig (digToBytes d) = d := by
  have h1 : digToBytes (bytesToDig (digToBytes d)) = digToBytes d := by
    rw [_root_.Run.TieTree.bytesToDig_eq, _root_.Run.digToBytes_digOf _ (_root_.Run.size_digToBytes d)]
  exact List.ofFn_injective (by
    rw [← _root_.Run.bits_digToBytes (bytesToDig (digToBytes d)), h1, _root_.Run.bits_digToBytes])

/-- `risingOf` lists rise strictly. -/
theorem pairwise_risingOf (l : List ℕ) : (risingOf l).Pairwise (· < ·) := by
  unfold risingOf
  have hs := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l.dedup
  have hn : (l.dedup.mergeSort fun a b => decide (a ≤ b)).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup l)
  refine (hs.and hn).imp fun {a b} h => ?_
  have h1 := h.1
  simp only [decide_eq_true_eq] at h1
  exact lt_of_le_of_ne h1 h.2

theorem sorted_rdChain (sh : Bool) (ws : List (ℕ × ℕ)) : ∀ (b : ℕ) (ds : List RDT),
    ∀ x ∈ rdChain sh ws b ds, (∀ js ∈ x.1, js.Pairwise (· < ·)) ∧ ∀ js ∈ x.2, js.Pairwise (· < ·)
  | _, [], x, hx => by simp [rdChain] at hx
  | b, d :: ds, x, hx => by
    simp only [rdChain, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx
      have hl : ∀ js ∈ (List.range d.trees.length).map (fun k =>
          risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))), js.Pairwise (· < ·) := by
        intro js hjs
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hjs
        exact pairwise_risingOf _
      cases sh
      · exact ⟨fun js hjs => by simp at hjs, hl⟩
      · exact ⟨hl, fun js hjs => by simp at hjs⟩
    · exact sorted_rdChain sh ws _ ds x hx

/-- **The whole file's read plan is sorted** ((c) of h4, proved): every read list of `rdWhole` is a
`risingOf`. -/
theorem sortedRd_rdWhole (C : CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (ρ : Rho (chainsOf C D tF tJ t3).sh) :
    FlashVerify.Merkle.ForestMatch.SortedRd (rdWhole C D tF tJ t3 ρ) := by
  have h0 : ∀ js ∈ ([] : List (List ℕ)), js.Pairwise (· < ·) := fun _ h => by cases h
  intro x hx
  simp only [rdWhole, List.mem_cons, List.mem_append] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  all_goals first
    | (subst hx; exact ⟨h0, h0⟩)
    | exact sorted_rdChain _ _ _ _ x hx

/-- **The stored read positions rise** ((c) of h4, proved): `rdEWhole` is a filter of a
`risingOf`. -/
theorem rising_rdEWhole (C : CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (ρ : Rho (chainsOf C D tF tJ t3).sh) :
    ((rdEWhole C D tF tJ t3 ρ).map (wlOne D.a).leaf).Pairwise (· < ·) := by
  unfold rdEWhole
  rw [List.pairwise_map, List.pairwise_filterMap]
  refine (pairwise_risingOf _).imp fun {u v} huv x hx y hy => ?_
  split at hx <;> split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hx hy
  subst hx; subst hy
  exact huv

/-- **One forest's slots from its own digests.** A tree-0 forest with rising leaf numbers whose
every check passes the path check at its own digests as bytes (root `digToBytes (treeRoot 0)`,
path `path.map digToBytes`) for a leaf digest satisfying `Leaf`, is its own slot list. -/
theorem slotsFor_of_dig {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) (cfg : ByteArray)
    (h0 : ∀ e ∈ Fo.cs, e.1 = 0) (hidx : Fo.idx.Pairwise (· < ·))
    (hchk : ∀ e ∈ Fo.cs, ∃ lf : ByteArray,
      PathOKA cfg (digToBytes (Fo.treeRoot 0)) Fo.depth e.2.j lf (e.2.path.map digToBytes) = true ∧
        Leaf e.2.inp lf) :
    SlotsFor Leaf Fo cfg := by
  let P : Check 256 L → ByteArray → Prop := fun ch lf =>
    PathOKA cfg (digToBytes (Fo.treeRoot 0)) Fo.depth ch.j lf (ch.path.map digToBytes) = true ∧
      Leaf ch.inp lf
  have hP : ∀ e ∈ Fo.cs, P e.2 (Classical.epsilon (P e.2)) := fun e he =>
    Classical.epsilon_spec (hchk e he)
  refine slotsFor_of_checks Leaf Fo cfg (digToBytes (Fo.treeRoot 0)) h0 hidx
    (_root_.Run.size_digToBytes _) (bytesToDig_digToBytesA _).symm
    (fun ch => Classical.epsilon (P ch)) (fun ch => ch.path.map digToBytes)
    (fun e _ => ?_) (fun e he => (hP e he).1) (fun e he => (hP e he).2)
  simp [List.map_map, Function.comp_def, bytesToDig_digToBytesA]

end FlashVerify.Arm.H4Duty

/-! ### The forest match at the stored-or-own leaf law -/

namespace FlashVerify.Merkle.ForestMatch.Exec
open Rom Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.RunA OnBytes.Maker
    OnBytes.Maker.Page
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch
  TypedOracleCompiler.Compile.Batch.Cms
open TypedOracleCompiler.Run TypedOracleCompiler.Run.SerArm OnBytes.K.Arm.Pub
  VerifiableInference.OnPublicFiles
open VerifiableInference.OnPublicFiles.SlotsBehindCutD
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open PV.MFull
open FlashVerify.Merkle.NodeLaw.Exec FlashVerify.Merkle.LeafLaw.Exec FlashVerify.Merkle.GridRowT

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull) (depthReq : ℕ)
  (early : X → X) (lk : InteractiveOracleProof (RecFull × RecFull) (twoExternalStrings (2 ^ frS.P.T.a) _root_.Run.PQ.SgX))
  (aL : RoundSplits (LvOf DK DP runK runP rK rP depthReq early lk).link.shape) (salt : ℕ)
  (K : ℕ) (h₀ : _root_.Run.HId) (k : OnBytes.Params.KeyChains) (c' : OnBytes.Params.ProofChains)
  (sp : X → ByteArray × ByteArray) (okS : X → Bool) (r₀ : RecFull) (c : ByteArray) (sR : ℕ)
  (linkF : FbIn 256 (carF DK DP runK runP rK rP depthReq early lk aL) .link × Fin (K + 1 + 1) →
      Option (List Bool)) (dK dP : OnBytes.Maker.Page.Pd3)
  (bk : AllPts 256 (K + 1) (carF DK DP runK runP rK rP depthReq early lk aL) → List Bool)

/-- `runForest_famFQ_match` at the own-or-stored leaf law `SpellsLeafAny`. -/
theorem runForest_famFQ_matchAny {p : ℕ} [Fact p.Prime] {N a T d : ℕ}
    (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)) (hd : d ≤ a)
    {m : OMsgFT N a T (F p)} {V : ℕ → ℕ → ByteArray} (hG : ForestGTV d m V)
    (hcfg : FlashVerify.Bytes.toBA m.cfg = c) (hc : c.size = 32)
    (hM : ForestMatch (SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c) Fo d m V) :
    (runForest (K := K + 1) Fo Fo.reads).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
        _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      = true := by
  have hn := nodeLaw_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk hc
  refine runForest_reads_of_forestGTV _ Fo hM.depth hd hG (fun l r hl hr => ?_) hM.roots hM.idx_lt
    hM.idx_mem (fun e he j hj => leaf_of_spellsAny DK DP runK runP rK rP depthReq early lk aL salt
      K h₀ k c' sp okS r₀ c sR linkF dK dP bk hc e.2.inp _ (hM.leaf e he j hj)) hM.reads
  rw [hcfg]
  exact hn l r hl hr

/-- `runForests_famFQ_match` at the own-or-stored leaf law `SpellsLeafAny`. -/
theorem runForests_famFQ_matchAny {p : ℕ} [Fact p.Prime] (hc : c.size = 32)
    (Fs : List (Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)))
    (h : ∀ Fo ∈ Fs, ∃ (N a T d : ℕ) (m : OMsgFT N a T (F p)) (V : ℕ → ℕ → ByteArray),
      d ≤ a ∧ ForestGTV d m V ∧ FlashVerify.Bytes.toBA m.cfg = c ∧
      ForestMatch (SpellsLeafAny DK DP runK runP rK rP depthReq early lk aL salt c) Fo d m V) :
    (runForests (K := K + 1) Fs (readsF Fs)).det (famFQ DK DP runK runP rK rP depthReq early lk aL K
        bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      = true :=
  runForests_readsF _ Fs fun Fo hFo => by
    obtain ⟨N, a, T, d, m, V, hd, hG, hcfg, hM⟩ := h Fo hFo
    exact runForest_famFQ_matchAny DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS
      r₀ c sR linkF dK dP bk Fo hd hG hcfg hc hM

end FlashVerify.Merkle.ForestMatch.Exec

/-! ### h4 at `armBAt_of_duties`' forests -/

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

/-- **h4 from the slots at the own-or-stored leaf law** (`h4_of_slots` with `SpellsLeafAny` in
place of `SpellsLeaf`, so that the stored forests are covered). -/
theorem h4_of_slotsAny (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (Fs : List (Forest 256 CVe)) {Coll : Prop}
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32) (hS : ForestSideL CVe Coll)
    (h : ∀ Fo ∈ Fs, SlotsFor SpA Fo c) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨ Coll := by
  subst hO
  by_cases hC : Coll
  · exact Or.inr hC
  refine Or.inl (FlashVerify.Merkle.ForestMatch.Exec.runForests_famFQ_matchAny
    (p := FlashVerify.Contract.P) DK DPc runK Fd.run G.rec₀ G.z₀.2 (sBG G).logLeaves G.early LKs ALs
    (saltG G) Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP Bq hc Fs fun Fo hFo => ?_)
  rcases forestMatch_of_side hS SpA Fo hc (h Fo hFo) with hM | hM
  · exact hM
  · exact absurd hM hC

/-- **h4 of `armBAt_of_duties` at h3's forests.** For the forests Fs of h3, at the format's oracle
and a 32-byte configuration digest c: if every check passes the path check at its own digests as
bytes, for a leaf digest satisfying the own-or-stored leaf law (`hchk`, (a)), the forests pass at
the verifier's own reads, or `Coll` (Head's `ForestSide`, `hS`). `SortedRd` of the read plan and
the rising stored reads are proved (`sortedRd_rdWhole`, `rising_rdEWhole`). -/
theorem h4_of_duties (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe)) {Coll : Prop}
    -- (c) public facts
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32)
    -- Head's `ForestSide` (lane/head, `forestSide hB`)
    (hS : ForestSideL CVe Coll)
    -- h3
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    -- (a) per check: the path check at the check's own digests, and the leaf law
    (hchk : ∀ Fo ∈ Fs, ∀ ch ∈ Fo.cs, ∃ lf : ByteArray,
      PathOKA c (digToBytes (Fo.treeRoot 0)) Fo.depth ch.2.j lf (ch.2.path.map digToBytes) = true ∧
        SpA ch.2.inp lf) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨ Coll := by
  have hT := forestsOfX_tree0 _ _ _ _ _ _ _ _ _ _ _
    (sortedRd_rdWhole (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
      ByteArray.empty ρ)
    (wlOne_tree0 frS.P.T.a).1
    (rising_rdEWhole (ckP .two) ((DPc).at frS.P.T.a) (front₀ G.z₀.2) (join₀ G.z₀.2)
      ByteArray.empty ρ) h3
  exact h4_of_slotsAny (G := G) (c := c) (DK := DK) (a₀ := a₀) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
    (runK := runK) (Fd := Fd) (ds := ds) (xs := xs) (dec := dec) h₀ sp okS sR linkF dK dP O Fs hO hc
    hS fun Fo hFo => slotsFor_of_dig _ Fo c (hT Fo hFo).2 (hT Fo hFo).1 (hchk Fo hFo)

end H4Duties
end LPFD.Full

