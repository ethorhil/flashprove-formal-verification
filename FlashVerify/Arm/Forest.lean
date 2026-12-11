import FlashVerify.Merkle.ForestMatch
import FlashVerify.Lane.Head.MerkleGrid.Spec
import FlashVerify.Arm.Top

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: h4 of `armBAt_of_six` (the forests at the verifier's own reads)

h4 is `(runForests Fs (readsF Fs)).det (Fq … (Pe …)) = true`. `runForests_famFQ_match`
(`Merkle/ForestMatch.lean`) closes it from one `ForestMatch` per forest. Head's `ForestSide`
(lane/head 4bc0527, `Lane/Head/MerkleGrid/ForestExport.lean`, proved there as `forestSide hB`) turns
one tree's sorted, path-checked slots into the grid message, valuation and reads (`ForestGTV`,
`ForestMatch.reads`), or a collision. This file adds the remaining `ForestMatch` fields from the
slots (`forestMatch_of_side`) and wires all forests to h4 (`h4_of_slots`).

Head's file isn't in this branch's build, so `ForestSideL` below restates `ForestSide` at one
carrier `L` (with `PathOKA` = Head's `PathOK`, same body); `fun … => forestSide hB …` gives it by
definitional unfolding at the merge.

**What is left of h4** (`h4_of_slots` + `forestsOfX_split` + `slotsFor_of_checks`; never the
honest thread):
* (c) `O = Fmt.oracle` at the top's instantiation; `c.size = 32` (`armBFullAllAt` checks it);
  `SortedRd rd` for the read plan `RdW` (public plan).
* Own forests (`forestsBX`), per forest: (b) the tree's root as 32 bytes, `treeRoot 0` its digest
  (the round's root from h1's `rts`, via `mem_forestsT`); per check: (c) its path is the byte path
  `pb` (`πB.opens` paths are pruned in the file and rebuilt by `Octopus.fill`: `reads_fill`,
  `length_fill`); (a) `PathOKA c root depth j lf pb` (the arm step's path check on values, at the
  slot whose position is j); (a/b) `SpellsLeaf inp lf` (`leaf_bind`, ¬Blake2bCollision).
* **piBE's opens hold whole paths** (`ForestOwn.opensT_tabs_path`, carrier `Row.path`), and every
  own check reads one opening (`ForestOwn.forestsBX_from`), so `hpath` holds there with `pb` = the
  file row's path. Only on the `ParseBS` route: with pruned openings the checks' paths are `Octopus.fill`ed, with
  `default` at unread levels, so `hpath` + `hok` of `slotsFor_of_checks` fail for an honest file
  that opens two siblings. Use `ForestOwn.forestMatch_of_fill`: `ForestSide` on
  `Forest.withPaths Fo P` (true paths), carried back by `ForestMatch.congr`; premise (b)
  `reads d (idx.zip P) = given`. h3's existence: `ForestOwn.forestsOfX_some` from (b) `OpensB`/`OpensE`.
* Stored forests (`forestExtL`): covered by the same T = 1 `ForestSide`, no renumbering:
  at `wlOne` every position is in tree 0 and `pr = true` (`wlOne_tree0`), so `forestsOfX_tree0`
  makes every forest of h3 a tree-0 forest with rising leaf numbers, given (c) `SortedRd rd` and
  rising stored read positions `(rdE.map wl.leaf)`. Their root is `cms.getD 0 default` (= `e.cm`).
-/

namespace FlashVerify.Arm.Forest

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN)
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open FlashVerify.Lane.Head.MerkleGrid (foldPath vtx)

/-- Head's `PathOK` (ForestExport.lean:123), same body. -/
def PathOKA (cfg root : ByteArray) (d pos : ℕ) (lf : ByteArray) (path : List ByteArray) : Bool :=
  decide (lf.size = 32) && decide (path.length = d) && path.all (fun x => decide (x.size = 32)) &&
    decide (pos < 2 ^ d) && ((foldPath (vtx cfg) pos lf path).data == root.data)

/-- Head's `ForestSide Coll` (ForestExport.lean:413) at one carrier `L`. -/
def ForestSideL {I X : Type} (L : BatchProtocolWithLeafBody I X) (Coll : Prop) : Prop :=
  ∀ (Fo : Forest 256 L) (cfg root : ByteArray)
    (d : ℕ) (sl : List (ℕ × ByteArray × List ByteArray)),
    cfg.size = 32 → root.size = 32 → sl.Pairwise (fun s t => s.1 < t.1) →
    (∀ s ∈ sl, PathOKA cfg root d s.1 s.2.1 s.2.2 = true) →
    Fo.depth = d → Fo.treeRoot 0 = _root_.Run.bytesToDig root → Fo.idx = sl.map (·.1) →
    Merkle.leafPathsF Fo = sl.map (fun s => (s.1, s.2.2.map _root_.Run.bytesToDig)) →
    (∃ (a : ℕ) (m : Merkle.GridRowT.OMsgFT sl.length a 1 (F P)) (V : ℕ → ℕ → ByteArray),
      d ≤ a ∧ Merkle.GridRowT.ForestGTV d m V ∧ FlashVerify.Bytes.toBA m.cfg = cfg ∧
      Merkle.GridRowT.rootOfT m 0 = root ∧
      (∀ j : Fin sl.length, posN m.b[j] = (sl.get j).1 ∧
        FlashVerify.Bytes.toBA m.lf[j] = (sl.get j).2.1) ∧
      Fo.reads = (Merkle.sibVals a d V Fo.idx).map _root_.Run.bytesToDig) ∨ Coll

/-- **What the arm owes per forest** (the premises of `ForestSide` plus the `leaf` field): a list
of slots `(position, leaf digest, path)` of one tree of depth d under the 32-byte configuration
`cfg`, strictly sorted, each path checked to a 32-byte `root` (`PathOKA`); the forest is that tree
(depth d, root, leaf numbers the slots' positions, its paths the slots' paths); every check's leaf
query satisfies `Leaf` at the slot at its leaf number. -/
structure SlotsFor {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) (cfg : ByteArray) : Prop where
  ex : ∃ (root : ByteArray) (d : ℕ) (sl : List (ℕ × ByteArray × List ByteArray)),
    root.size = 32 ∧ sl.Pairwise (fun s t => s.1 < t.1) ∧
    (∀ s ∈ sl, PathOKA cfg root d s.1 s.2.1 s.2.2 = true) ∧
    Fo.depth = d ∧ Fo.treeRoot 0 = _root_.Run.bytesToDig root ∧ Fo.idx = sl.map (·.1) ∧
    Merkle.leafPathsF Fo = sl.map (fun s => (s.1, s.2.2.map _root_.Run.bytesToDig)) ∧
    ∀ e ∈ Fo.cs, ∀ j : Fin sl.length, (sl.get j).1 = e.1 * 2 ^ d + e.2.j →
      Leaf e.2.inp (sl.get j).2.1

/-- **One forest's `ForestMatch` from its slots** (`ForestSide` + the arm's `leaf` field): the
premise of `runForests_famFQ_match` for one forest, or `Coll`. -/
theorem forestMatch_of_side {I X : Type} {L : BatchProtocolWithLeafBody I X} {Coll : Prop}
    (hS : ForestSideL L Coll) (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L)
    {cfg : ByteArray} (hc : cfg.size = 32) (h : SlotsFor Leaf Fo cfg) :
    (∃ (N a T d : ℕ) (m : Merkle.GridRowT.OMsgFT N a T (F P)) (V : ℕ → ℕ → ByteArray),
      d ≤ a ∧ Merkle.GridRowT.ForestGTV d m V ∧ FlashVerify.Bytes.toBA m.cfg = cfg ∧
      Merkle.GridRowT.ForestMatch Leaf Fo d m V) ∨ Coll := by
  obtain ⟨root, d, sl, hr, hsort, hok, hdep, htr, hidx, hpaths, hleaf⟩ := h.ex
  rcases hS Fo cfg root d sl hc hr hsort hok hdep htr hidx hpaths with
    ⟨a, m, V, hda, hG, hcfg, hroot, hj, hreads⟩ | hC
  · refine Or.inl ⟨sl.length, a, 1, d, m, V, hda, hG, hcfg, ?_⟩
    refine ⟨hdep, fun x hx => ?_, ?_, fun x => ?_, fun e he j hje => ?_, hreads⟩
    · obtain rfl : x = 0 := by omega
      rw [htr, hroot]
    · rw [hidx]
      exact List.pairwise_map.2 hsort
    · rw [hidx, List.mem_map]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨j, rfl⟩ := List.get_of_mem hs
        exact ⟨j, (hj j).1⟩
      · rintro ⟨j, rfl⟩
        exact ⟨sl.get j, List.get_mem sl j, (hj j).1.symm⟩
    · rw [(hj j).2]
      rw [(hj j).1, hdep] at hje
      exact hleaf e he j hje
  · exact Or.inr hC

/-- **`SlotsFor` from the forest's own checks.** A forest whose checks all have tree number 0 and
whose leaf numbers rise (`pairwise_forestsBX`, from `SortedRd`) is its own slot list
(`(j, lf, pb)` per check): it remains to give each check a 32-byte-path byte form `pb` of its path,
a leaf digest `lf` with `PathOKA` against the tree's 32-byte root, and the leaf law. -/
theorem slotsFor_of_checks {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (Leaf : LeafIn L → ByteArray → Prop) (Fo : Forest 256 L) (cfg root : ByteArray)
    (h0 : ∀ e ∈ Fo.cs, e.1 = 0) (hidx : Fo.idx.Pairwise (· < ·))
    (hr : root.size = 32) (htr : Fo.treeRoot 0 = _root_.Run.bytesToDig root)
    (lf : Check 256 L → ByteArray) (pb : Check 256 L → List ByteArray)
    (hpath : ∀ e ∈ Fo.cs, e.2.path = (pb e.2).map _root_.Run.bytesToDig)
    (hok : ∀ e ∈ Fo.cs, PathOKA cfg root Fo.depth e.2.j (lf e.2) (pb e.2) = true)
    (hleaf : ∀ e ∈ Fo.cs, Leaf e.2.inp (lf e.2)) : SlotsFor Leaf Fo cfg := by
  have hg : ∀ e ∈ Fo.cs, e.1 * 2 ^ Fo.depth + e.2.j = e.2.j := fun e he => by
    rw [h0 e he]; simp
  have hI : Fo.idx = Fo.cs.map (fun e => e.2.j) := by
    unfold Forest.idx
    exact List.map_congr_left hg
  refine ⟨⟨root, Fo.depth, Fo.cs.map (fun e => (e.2.j, lf e.2, pb e.2)), hr, ?_, ?_, rfl, htr, ?_,
    ?_, ?_⟩⟩
  · rw [hI, List.pairwise_map] at hidx
    exact List.pairwise_map.2 hidx
  · intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    exact hok e he
  · rw [hI, List.map_map]
    rfl
  · unfold Merkle.leafPathsF
    rw [List.map_map]
    exact List.map_congr_left fun e he => by
      simp only [Function.comp_apply, hg e he, hpath e he]
  · intro e he k hk
    simp only [List.get_eq_getElem, List.getElem_map] at hk ⊢
    have hnd : (Fo.cs.map fun e => e.1 * 2 ^ Fo.depth + e.2.j).Nodup :=
      hidx.imp (fun h => Nat.ne_of_lt h)
    have hk' : Fo.cs[k.val]'(by simpa using k.2) = e := by
      refine List.inj_on_of_nodup_map hnd (List.getElem_mem _) he ?_
      rw [hg _ (List.getElem_mem _), hg e he, hk, h0 e he]
      simp
    rw [hk']
    exact hleaf e he

/-- **h3 splits into own and stored forests.** `forestsOfX`'s forests are `forestsBX`'s (own
openings; under `SortedRd rd` each has tree number 0 and rising leaf numbers, so
`slotsFor_of_checks` applies) followed by `forestExtL`'s (stored openings, over the trees `cms`;
their tree numbers are `wl.which p`, not 0 in general). -/
theorem forestsOfX_split {lam K : ℕ} {Y : Type} {E : ExtSpec} {I X : Type}
    {L : BatchProtocolWithLeafBody I X} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape) (Fs : List (Forest lam L))
    (hrd : FlashVerify.Merkle.ForestMatch.SortedRd rd)
    (h : forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs) :
    ∃ A B, Fs = A ++ B ∧ forestsBX Q.loc.shape sl embS rts π.opens rd = some A ∧
      forestExtL wl embE cms π.ext rdE = some B ∧
      ∀ F ∈ A, F.idx.Pairwise (· < ·) ∧ ∀ e ∈ F.cs, e.1 = 0 := by
  unfold forestsOfX at h
  split at h
  · rename_i A B hA hB
    exact ⟨A, B, (Option.some.inj h).symm, hA, hB,
      FlashVerify.Merkle.ForestMatch.pairwise_forestsBX _ _ _ _ _ _ _ hrd hA⟩
  · cases h

/-- `checksExtL`'s checks carry, in order, the tree number `wl.which p` and leaf number `wl.leaf p`
of every listed position (a missing opening gives `none`). -/
theorem checksExtL_map {lam : ℕ} {E : ExtSpec} {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) :
    ∀ (rd : List E.Pos) (cs : List (ℕ × Check lam L)), checksExtL wl emb cms g rd = some cs →
      cs.map (fun e => (e.1, e.2.j)) = rd.map (fun p => (wl.which p, wl.leaf p))
  | [], cs, h => by
    simp only [checksExtL, Option.some.injEq] at h
    subst h; rfl
  | p :: ps, cs, h => by
    cases hg : g p <;> cases hc : checksExtL wl emb cms g ps <;>
      simp only [checksExtL, hg, hc, reduceCtorEq, Option.some.injEq] at h
    rename_i op cs'
    subst h
    simp only [List.map_cons, checksExtL_map wl emb cms g ps cs' hc]

/-- **The stored forests are tree-0 forests with rising leaf numbers** when every position is in
tree 0 (`wlOne`: `which := fun _ => 0`, `pr := true`, by `rfl`) and the read positions' leaf
numbers rise. So `slotsFor_of_checks` (Head's T = 1 `ForestSide`) covers them too, with no
renumbering; the root is `cms.getD 0 default`. -/
theorem forestExtL_tree0 {lam : ℕ} {E : ExtSpec} {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) (rd : List E.Pos) (B : List (Forest lam L))
    (hw : ∀ p, wl.which p = 0) (hs : (rd.map wl.leaf).Pairwise (· < ·))
    (h : forestExtL wl emb cms g rd = some B) :
    ∀ F ∈ B, F.idx.Pairwise (· < ·) ∧ ∀ e ∈ F.cs, e.1 = 0 := by
  unfold forestExtL at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := checksExtL_map wl emb cms g rd cs hcs
  have h0 : ∀ e ∈ cs, e.1 = 0 := fun e he => by
    have : (e.1, e.2.j) ∈ rd.map (fun p => (wl.which p, wl.leaf p)) := by
      rw [← hm]; exact List.mem_map_of_mem he
    obtain ⟨p, -, hp⟩ := List.mem_map.1 this
    rw [← congrArg Prod.fst hp, hw p]
  have hj : cs.map (fun e => e.2.j) = rd.map wl.leaf := by
    have := congrArg (List.map Prod.snd) hm
    simpa [List.map_map, Function.comp_def] using this
  intro F hF
  unfold Forest.split at hF
  by_cases hp : wl.pr = true
  · simp only [hp, ↓reduceIte, List.mem_singleton] at hF
    subst hF
    refine ⟨?_, h0⟩
    have he : (cs.map fun e => e.1 * 2 ^ wl.depth + e.2.j) = cs.map fun e => e.2.j :=
      List.map_congr_left fun e he => by rw [h0 e he]; simp
    show (cs.map fun e => e.1 * 2 ^ wl.depth + e.2.j).Pairwise _
    rw [he, hj]
    exact hs
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hF
    obtain ⟨e, he, rfl⟩ := hF
    refine ⟨List.pairwise_singleton _ _, fun e' he' => ?_⟩
    rw [List.mem_singleton.1 he']
    exact h0 e he

/-- **All of h3's forests are tree-0 forests with rising leaf numbers** (`forestsOfX_split` +
`forestExtL_tree0`): given `SortedRd rd` and, for the stored part, tree 0 everywhere and rising
read positions (both (c), public plan; `which = 0` is `rfl` at `wlOne`). -/
theorem forestsOfX_tree0 {lam K : ℕ} {Y : Type} {E : ExtSpec} {I X : Type}
    {L : BatchProtocolWithLeafBody I X} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape) (Fs : List (Forest lam L))
    (hrd : FlashVerify.Merkle.ForestMatch.SortedRd rd) (hw : ∀ p, wl.which p = 0)
    (hs : (rdE.map wl.leaf).Pairwise (· < ·))
    (h : forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs) :
    ∀ F ∈ Fs, F.idx.Pairwise (· < ·) ∧ ∀ e ∈ F.cs, e.1 = 0 := by
  obtain ⟨A, B, rfl, -, hB, hA⟩ := forestsOfX_split Q sl wl embS embE cms π rd rdE rts Fs hrd h
  intro F hF
  rcases List.mem_append.1 hF with hF | hF
  · exact hA F hF
  · exact forestExtL_tree0 wl embE cms π.ext rdE B hw hs hB F hF

/-- At the stored table's wiring every position is in tree 0, read whole. -/
theorem wlOne_tree0 (a : ℕ) : (∀ p, (OnBytes.Maker.wlOne a).which p = 0) ∧
    (OnBytes.Maker.wlOne a).pr = true := ⟨fun _ => rfl, rfl⟩

end FlashVerify.Arm.Forest

/-! ### h4 at the executable family -/

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (SOf)
open PV.EntryFive
open OnBytes.Maker.Page (Pd3)
open FlashVerify.Arm.Forest

section At
variable (G : FilesParameters XF RecFull) (c : ByteArray) (DK DP : WholeD)
  (runK : RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (runP : XF × RecFull → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → _root_.Fmt.View → Bool)

set_option quotPrecheck false in
local notation "Kb" => KF DK DP
set_option quotPrecheck false in
local notation "CKe" => ckP _root_.Fmt.Fld.two
set_option quotPrecheck false in
local notation "LKs" => linkProtocolOfRoundData CKe ds frS.P.T.a xs dec
set_option quotPrecheck false in
local notation "ALs" => _root_.Run.Twin.allLo (SOf CKe ds)
set_option quotPrecheck false in
local notation "LVe" => LvOf DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "ATe" => aTOf DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs
set_option quotPrecheck false in
local notation "CVe" => carrierV LVe (List Bool) ATe ALs
set_option quotPrecheck false in
local notation "Pe" => PV.MFull.prepF DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs (saltG G)
set_option quotPrecheck false in
local notation "Fq" => PV.MFull.famFQ DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs
set_option quotPrecheck false in
local notation "Bq" => W4M.shoutAt (PV.MFull.bkF DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs Kb PV.SerReq.sXF (serLAt ds))
set_option quotPrecheck false in
local notation "SpL" => FlashVerify.Merkle.LeafLaw.Exec.SpellsLeaf DK DP runK runP G.rec₀ G.z₀.2
  (sBG G).logLeaves G.early LKs ALs (saltG G)

/-- **h4 of `armBAt_of_six` from the slots** (`runForests_famFQ_match` + `forestMatch_of_side`):
at the format's oracle (`hO`, the top's instantiation) and a 32-byte configuration digest c, if
every forest of Fs is one tree whose slots are sorted and path-checked under c (`SlotsFor` at the
executable's leaf law `SpellsLeaf`), the forests pass at the verifier's own reads, or `Coll`
(Head's `ForestSide`, `forestSide hB`). -/
theorem h4_of_slots (h₀ : HId) (sp : XF → ByteArray × ByteArray) (okS : XF → Bool) (sR : ℕ)
    (linkF : FbIn 256 CVe .link × Fin (Kb + 1 + 1) → Option (List Bool)) (dK dP : Pd3)
    (O : ByteArray → ByteArray) (Fs : List (Forest 256 CVe)) {Coll : Prop}
    (hO : O = _root_.Fmt.oracle) (hc : c.size = 32) (hS : ForestSideL CVe Coll)
    (h : ∀ Fo ∈ Fs, SlotsFor SpL Fo c) :
    (runForests (K := Kb + 1) Fs (readsF Fs)).det
      (Fq Kb Bq O (Pe Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP)) = true ∨ Coll := by
  subst hO
  by_cases hC : Coll
  · exact Or.inr hC
  refine Or.inl (FlashVerify.Merkle.ForestMatch.Exec.runForests_famFQ_match
    (p := FlashVerify.Contract.P) DK DP runK runP G.rec₀ G.z₀.2 (sBG G).logLeaves G.early LKs ALs
    (saltG G) Kb h₀ G.k G.c sp okS PV.Front.r0Full c sR linkF dK dP Bq hc Fs fun Fo hFo => ?_)
  rcases forestMatch_of_side hS SpL Fo hc (h Fo hFo) with hM | hM
  · exact hM
  · exact absurd hM hC

end At
end LPFD.Full
