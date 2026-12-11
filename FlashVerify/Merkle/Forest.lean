/-
FlashVerify/Merkle/Forest.lean: from the ancestor grid to the compiled verifier's forest check
(docs/merkle-design.md, section 6).

`executableVerifier` checks openings with `runForest`
(OnBytes/TypedOracleCompiler/Compile/Batch/Verifier.lean:430): the leaves of all checks of a forest
are hashed, `Octopus.octC` climbs `depth` levels with the given sibling digests, and every node that
is left must be the root of its tree (leaf j of tree t has the number t * 2^depth + j).

The grid's walk guarantee at level d (`WalkOK hN A d`, positions of A ≥ d bits, so the top level
holds one place per tree) gives exactly this:
  `walkOK_reindex`: `WalkOK` at level d of a depth-A grid is a depth-d valuation.
  `forestBody_of_walkOK`: the walk's top values are the trees' roots ⇒ there are `need` sibling
    digests with which the pure forest walk (`octF`, then the comparison with `root`) says yes.
  `det_runForest'`: under fixed oracle functions g, `runForest` is that pure walk with the node hash
    `g node` and the leaf hash `g leaf` (as FlashProve's `Joined.det_runForest`, which lives in an
    unbuilt module; re-proved here from `Rom.OComp.det_bind` and `Evaluates.octC`).
  `runForest_of_walkOK`: hence `(runForest F s).det g = true` for those sibling digests.
-/
import FlashVerify.Merkle.Grid
import OnBytes.TypedOracleCompiler.Compile.Batch.Verifier
import Rom.Cache
import Compile.OctopusRom

namespace FlashVerify.Merkle
open Octopus Run.WalkTie

/-! ### The pure forest walk -/

section
variable {D : Type} [Inhabited D] (hN : D → D → D)

omit [Inhabited D] in
/-- The walk guarantee carried by a hash map: a map φ that turns hN into hN' carries `WalkOK`. -/
theorem walkOK_map {D' : Type} (hN' : D' → D' → D') (φ : D → D')
    (hφ : ∀ x y, φ (hN x y) = hN' (φ x) (φ y)) {a t N : ℕ} {ys : Fin N → ℕ} {lf v : Fin N → D}
    (hw : WalkOK hN a t ys lf v) : WalkOK hN' a t ys (fun k => φ (lf k)) (fun k => φ (v k)) := by
  obtain ⟨V, hp, hlf, hv⟩ := hw
  refine ⟨fun e i => φ (V e i), fun s hs i hi => ?_, fun k => by simp only [hlf], fun k => ?_⟩
  · simp only; rw [hp s hs i hi, hφ]
  · simp only; rw [hv k]

/-- The pure body of `runForest`: climb `depth` levels from the leaves' digests with the sibling
digests s, and compare every node left with the root of its tree. -/
def forestBody [DecidableEq D] (depth : ℕ) (idx : List ℕ) (leafD : List D) (root : ℕ → D)
    (s : List D) : Bool :=
  ((upN depth idx).zip (octF hN depth idx leafD s)).all fun m => decide (m.2 = root m.1)

omit [Inhabited D] in
/-- The walk guarantee at level d of a grid of depth A ≥ d is a valuation of depth d. -/
theorem walkOK_reindex {A d N : ℕ} (hdA : d ≤ A) {ys : Fin N → ℕ} {lf v : Fin N → D}
    (hw : WalkOK hN A d ys lf v) :
    ∃ V : ℕ → ℕ → D, PCons hN d ys V d ∧ (∀ k, V d (ys k) = lf k) ∧
      ∀ k, v k = V 0 (ys k / 2 ^ d) := by
  obtain ⟨V, hp, hlf, hv⟩ := hw
  refine ⟨fun e i => V (e + (A - d)) i, fun s hs i hi => ?_, fun k => ?_, fun k => ?_⟩
  · have h := hp s hs i hi
    simp only
    rw [show d - (s + 1) + (A - d) = A - (s + 1) by omega, show d - s + (A - d) = A - s by omega]
    exact h
  · simp only; rw [show d + (A - d) = A by omega]; exact hlf k
  · simp only; rw [show 0 + (A - d) = A - d by omega]; exact hv k

omit [Inhabited D] in
theorem all_zip_map (P : ℕ × D → Bool) (f : ℕ → D) :
    ∀ l : List ℕ, (l.zip (l.map f)).all P = l.all fun x => P (x, f x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_map P f l]

/-- **The grid gives the forest walk.** Let the slots ys (sorted, with repeats) satisfy the walk
guarantee at level d of a depth-A grid, with each slot's value at the top the root of its tree
(`root (ys k / 2^d)`). Let idx be the opened leaves' numbers, strictly increasing, exactly the slots'
positions, and leafD their digests in that order, each the slot's leaf digest. Then there are
`need d idx` sibling digests with which the pure forest walk says yes. -/
theorem forestBody_of_walkOK [DecidableEq D] {A d N : ℕ} (hdA : d ≤ A) {ys : Fin N → ℕ}
    (hm : Monotone ys) {lf v : Fin N → D} (hw : WalkOK hN A d ys lf v) (root : ℕ → D)
    (hroot : ∀ k, v k = root (ys k / 2 ^ d)) (idx : List ℕ) (hidx : idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ idx ↔ ∃ k, ys k = x) (leafD : List D) (hlen : leafD.length = idx.length)
    (hleaf : ∀ (n : ℕ) (hn : n < idx.length) (k : Fin N), ys k = idx[n] →
      leafD[n]'(hlen ▸ hn) = lf k) :
    ∃ s : List D, s.length = need d idx ∧ forestBody hN d idx leafD root s = true := by
  obtain ⟨V, hp, hlf, hv⟩ := walkOK_reindex hN hdA hw
  have hpo := pairwise_ofFn_mono hm
  have hxs : idx = (List.ofFn ys).destutter (· ≠ ·) := by
    rw [hpo.destutter_eq_dedup]
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hidx (pairwise_lt_dedup hpo) fun x => ?_
    rw [List.mem_dedup, List.mem_ofFn, hmem x]
  have hc : Cons hN V d idx := by
    have := cons_of_pcons hN hm hp d 0 (by omega)
    rwa [show upN 0 ((List.ofFn ys).destutter (· ≠ ·)) = (List.ofFn ys).destutter (· ≠ ·) from rfl,
      ← hxs] at this
  have hlD : leafD = idx.map (V d) := by
    refine List.ext_getElem (by rw [hlen, List.length_map]) fun n h1 h2 => ?_
    have hn : n < idx.length := by rw [List.length_map] at h2; exact h2
    obtain ⟨k, hk⟩ := (hmem idx[n]).1 (List.getElem_mem hn)
    rw [hleaf n hn k hk, List.getElem_map, ← hk, hlf k]
  refine ⟨(sibs d idx).map fun q => V q.1 q.2, by rw [List.length_map, length_sibs], ?_⟩
  unfold forestBody
  rw [hlD, octF_of_cons hN V d idx hc, all_zip_map, List.all_eq_true]
  intro x hx
  rw [hxs, mem_upN_iff hm] at hx
  obtain ⟨k, rfl⟩ := hx
  simp only [decide_eq_true_eq]
  rw [← hv k, hroot k]

end

/-! ### `runForest` under fixed oracle functions -/

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- The hash of a node under the oracle functions g. -/
def nodeG (g : Fam (typedOracleFamily lam K L)) (u v : Dig lam) : Dig lam :=
  g OracleName.node (List.ofFn u, List.ofFn v)

/-- The opened leaves' digests under g. -/
def leavesG (g : Fam (typedOracleFamily lam K L)) (cs : List (ℕ × Check lam L)) : List (Dig lam) :=
  cs.map fun e => g OracleName.leaf e.2.inp

theorem evaluates_det' {S : OSpec} (g : Fam S) :
    _root_.Compile.Evaluates (OComp S) (fun {_} c a => c.det g = a) where
  pure := fun _ => rfl
  bind := fun {_ _ c f a b} h h' => by
    show (c.bind f).det g = b
    rw [OComp.det_bind, h, h']

theorem det_leavesV' (g : Fam (typedOracleFamily lam K L)) : ∀ cs : List (ℕ × Check lam L),
    (leavesV (K := K) cs).det g = leavesG g cs
  | [] => rfl
  | e :: es => by
    show ((askTypedOracle (L := L) (K := K) OracleName.leaf e.2.inp).bind fun d =>
      (leavesV es).bind fun r => OComp.pure (d :: r)).det g = _
    rw [OComp.det_bind, OComp.det_bind, det_leavesV' g es]
    rfl

/-- Under g, `runForest` is the pure forest walk with g's node and leaf hashes. -/
theorem det_runForest' (g : Fam (typedOracleFamily lam K L)) (F : Forest lam L) (s : List (Dig lam)) :
    (runForest (K := K) F s).det g =
      forestBody (nodeG g) F.depth F.idx (leavesG g F.cs) F.treeRoot s := by
  show ((leavesV (K := K) F.cs).bind fun v =>
    (Octopus.octC (hashTreeNode (K := K) (L := L)) F.depth F.idx v s).bind fun out =>
      OComp.pure (((Octopus.upN F.depth F.idx).zip out).all
        fun m => decide (m.2 = F.treeRoot m.1))).det g = _
  rw [OComp.det_bind, OComp.det_bind, det_leavesV',
    _root_.Compile.Evaluates.octC (evaluates_det' g) (qN := hashTreeNode (K := K) (L := L))
      (hN := nodeG g) (fun _ _ => rfl) F.depth F.idx _ s]
  rfl

/-- **From the grid to the compiled verifier's forest check.** Let the slots ys satisfy the walk
guarantee at level `F.depth` of a depth-A grid for g's node hash, each slot's top value the root of
its tree (`F.treeRoot (ys k / 2^depth)`). Let the forest's opened leaf numbers `F.idx` be strictly
increasing and exactly the slots' positions, and each check's leaf hash under g the leaf digest of
its slot. Then for some `F.need` sibling digests s, `runForest F s` says yes under g. -/
theorem runForest_of_walkOK (g : Fam (typedOracleFamily lam K L)) (F : Forest lam L) {A N : ℕ}
    (hdA : F.depth ≤ A) {ys : Fin N → ℕ} (hm : Monotone ys) {lf v : Fin N → Dig lam}
    (hw : WalkOK (nodeG g) A F.depth ys lf v) (hroot : ∀ k, v k = F.treeRoot (ys k / 2 ^ F.depth))
    (hidx : F.idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ F.idx ↔ ∃ k, ys k = x)
    (hleaf : ∀ e ∈ F.cs, ∀ k, ys k = e.1 * 2 ^ F.depth + e.2.j → g OracleName.leaf e.2.inp = lf k) :
    ∃ s : List (Dig lam), s.length = F.need ∧ (runForest (K := K) F s).det g = true := by
  have hlen : (leavesG g F.cs).length = F.idx.length := by
    simp [leavesG, Forest.idx]
  obtain ⟨s, hs, hb⟩ := forestBody_of_walkOK (nodeG g) hdA hm hw F.treeRoot hroot F.idx hidx hmem
    (leavesG g F.cs) hlen (fun n hn k hk => by
      have hn' : n < F.cs.length := by simpa [Forest.idx] using hn
      simp only [leavesG, List.getElem_map]
      refine hleaf _ (List.getElem_mem hn') k ?_
      rw [hk]; simp [Forest.idx])
  exact ⟨s, hs, by rw [det_runForest']; exact hb⟩

end

end FlashVerify.Merkle
