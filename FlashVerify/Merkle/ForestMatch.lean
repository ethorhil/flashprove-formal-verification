/-
FlashVerify/Merkle/ForestMatch.lean: the verifier's sibling digests (`Forest.reads`) and the parsed
proof's forests against the forest ensemble's public opening (docs/merkle-design.md, section 10,
steps 4a and 4b).

**4b, the reads.** The verifier calls `runForests Fs (readsF Fs)`
(OnBytes/TypedOracleCompiler/Compile/Batch/LessWire.lean:204-221, `afterBOX`/`afterFX`): the
sibling digests are read off the proof's paths (`Forest.reads`, Verifier.lean:418), not chosen.
`forestBody_of_walkOK` (Forest.lean) gives `∃ s`; here the s is explicit:
  `sibVals A d V idx`: a depth-A valuation V at the sibling places `sibs d idx`, in the walk's order.
  `forestBody_of_val`: the pure forest walk says yes with exactly `sibVals A d V idx`.
  `runForest_reads_of_val`: so `runForest Fo Fo.reads` says yes under g once
    `Fo.reads = sibVals A Fo.depth V Fo.idx`.
  `ForestGTV d m V`: `ForestGT d m` with its valuation V named (`forestGT_iff`).
  `runForest_reads_of_forestGTV`: the node-law form (no map hypothesis), with the premise
    `Fo.reads = (sibVals a d V Fo.idx).map bytesToDig`.
  `runForests_readsF`: one yes per forest (each at its own reads) is the verifier's
    `runForests Fs (readsF Fs)` yes (our form of `Joined.det_runForests`, WalkAt.lean:92, whose
    module is not built).
  `reads_of_paths`: the premise from the checks' whole paths: where every check's path holds, at
    every level t, the grid's value at its ancestor's sibling, `Fo.reads` is `sibVals`. This is the
    form a circuit can enforce (one equality per slot and level, see the report / section 10).
  `reads_of_fill`: where the paths are `Octopus.fill` of a pruned list s (the parser's
    `OpenB.paths`), `Fo.reads = s`: the premise is "the file's given digests are `sibVals`".

**4a, the match.** `ForestMatch`: what links one executable forest to one grid (depth, roots,
leaf numbers, leaf spelling, reads); `runForest_famFQ_match`, `runForests_famFQ_match`, and
`soundness_runForest_famFQ_reads` (from the ensemble, with the reads premise for every valuation). Facts from
upstream's construction: `idx_forestsT` (an own tree's forest has tree number 0 everywhere, so its
idx is the checks' leaf numbers), `checksCompL_sublist` (the leaf numbers of `checksCompL` are a
sublist of the list walked), hence `pairwise_idx_forestsBX`: if every list of read leaves is
strictly increasing, every own forest that `forestsBX` builds has a strictly increasing idx.
-/
import FlashVerify.Merkle.LeafLawExec
import OnBytes.TypedOracleCompiler.Compile.Batch.ForestFacts
import OnBytes.TypedOracleCompiler.Compile.Batch.LessWire

namespace FlashVerify.Merkle
open Octopus Run.WalkTie

/-! ### 4b, pure: the walk with the explicit sibling digests -/

section
variable {D : Type} [Inhabited D] (hN : D → D → D)

/-- The sibling digests that a depth-A valuation V gives a walk of d levels from the leaves idx:
V at the sibling places `sibs d idx` (depth label e at depth `e + (A - d)` of the grid), in the
walk's order. -/
def sibVals (A d : ℕ) (V : ℕ → ℕ → D) (idx : List ℕ) : List D :=
  (sibs d idx).map fun q => V (q.1 + (A - d)) q.2

omit [Inhabited D] in
theorem pcons_reindex {A d N : ℕ} (hdA : d ≤ A) {ys : Fin N → ℕ} {V : ℕ → ℕ → D}
    (hp : PCons hN A ys V d) : PCons hN d ys (fun e i => V (e + (A - d)) i) d := by
  intro s hs i hi
  have h := hp s hs i hi
  simp only
  rw [show d - (s + 1) + (A - d) = A - (s + 1) by omega, show d - s + (A - d) = A - s by omega]
  exact h

omit [Inhabited D] in
theorem pcons_map {D' : Type} (hN' : D' → D' → D') (φ : D → D')
    (hφ : ∀ x y, φ (hN x y) = hN' (φ x) (φ y)) {A t N : ℕ} {ys : Fin N → ℕ} {V : ℕ → ℕ → D}
    (hp : PCons hN A ys V t) : PCons hN' A ys (fun e i => φ (V e i)) t := by
  intro s hs i hi
  simp only
  rw [hp s hs i hi, hφ]

omit [Inhabited D] in
theorem sibVals_map {D' : Type} [Inhabited D'] (φ : D → D') (A d : ℕ) (V : ℕ → ℕ → D)
    (idx : List ℕ) : sibVals A d (fun e i => φ (V e i)) idx = (sibVals A d V idx).map φ := by
  unfold sibVals
  rw [List.map_map]
  rfl

/-- **The grid gives the forest walk, with the explicit sibling digests.** As
`forestBody_of_walkOK`, for a named valuation V of the depth-A grid: the pure forest walk says yes
with the sibling digests `sibVals A d V idx`. -/
theorem forestBody_of_val [DecidableEq D] {A d N : ℕ} (hdA : d ≤ A) {ys : Fin N → ℕ}
    (hm : Monotone ys) {lf v : Fin N → D} (V : ℕ → ℕ → D) (hp : PCons hN A ys V d)
    (hlf : ∀ k, V A (ys k) = lf k) (hv : ∀ k, v k = V (A - d) (ys k / 2 ^ d)) (root : ℕ → D)
    (hroot : ∀ k, v k = root (ys k / 2 ^ d)) (idx : List ℕ) (hidx : idx.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ idx ↔ ∃ k, ys k = x) (leafD : List D) (hlen : leafD.length = idx.length)
    (hleaf : ∀ (n : ℕ) (hn : n < idx.length) (k : Fin N), ys k = idx[n] →
      leafD[n]'(hlen ▸ hn) = lf k) :
    forestBody hN d idx leafD root (sibVals A d V idx) = true := by
  have hp' := pcons_reindex hN hdA hp
  have hlf' : ∀ k, (fun e i => V (e + (A - d)) i) d (ys k) = lf k := by
    intro k; simp only; rw [show d + (A - d) = A by omega]; exact hlf k
  have hv' : ∀ k, v k = (fun e i => V (e + (A - d)) i) 0 (ys k / 2 ^ d) := by
    intro k; simp only; rw [show 0 + (A - d) = A - d by omega]; exact hv k
  have hpo := pairwise_ofFn_mono hm
  have hxs : idx = (List.ofFn ys).destutter (· ≠ ·) := by
    rw [hpo.destutter_eq_dedup]
    refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) hidx (pairwise_lt_dedup hpo) fun x => ?_
    rw [List.mem_dedup, List.mem_ofFn, hmem x]
  have hc : Cons hN (fun e i => V (e + (A - d)) i) d idx := by
    have := cons_of_pcons hN hm hp' d 0 (by omega)
    rwa [show upN 0 ((List.ofFn ys).destutter (· ≠ ·)) = (List.ofFn ys).destutter (· ≠ ·) from rfl,
      ← hxs] at this
  have hlD : leafD = idx.map ((fun e i => V (e + (A - d)) i) d) := by
    refine List.ext_getElem (by rw [hlen, List.length_map]) fun n h1 h2 => ?_
    have hn : n < idx.length := by rw [List.length_map] at h2; exact h2
    obtain ⟨k, hk⟩ := (hmem idx[n]).1 (List.getElem_mem hn)
    rw [hleaf n hn k hk, List.getElem_map, ← hk, hlf' k]
  unfold forestBody
  rw [hlD, show sibVals A d V idx = (sibs d idx).map fun q => (fun e i => V (e + (A - d)) i) q.1 q.2
    from rfl, octF_of_cons hN _ d idx hc, all_zip_map, List.all_eq_true]
  intro x hx
  rw [hxs, mem_upN_iff hm] at hx
  obtain ⟨k, rfl⟩ := hx
  simp only [decide_eq_true_eq]
  rw [← hroot k, hv' k]

end

/-! ### 4b at the oracle level -/

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- **The verifier's own sibling digests.** Let a named valuation V of a depth-A grid be consistent
for g's node hash on the first `Fo.depth` levels above the slots ys, give the slots' leaf digests lf
and, at the top, the trees' roots; let `Fo.idx` be strictly increasing and exactly the slots'
positions, and each check's leaf hash the digest of its slot. If the digests that the verifier
reads off the checks' paths are V's values at the sibling places, `runForest Fo Fo.reads` says yes
under g. -/
theorem runForest_reads_of_val (g : Fam (typedOracleFamily lam K L)) (Fo : Forest lam L) {A N : ℕ}
    (hdA : Fo.depth ≤ A) {ys : Fin N → ℕ} (hm : Monotone ys) {lf : Fin N → Dig lam}
    (V : ℕ → ℕ → Dig lam) (hp : PCons (nodeG g) A ys V Fo.depth) (hlf : ∀ k, V A (ys k) = lf k)
    (hroot : ∀ k, V (A - Fo.depth) (ys k / 2 ^ Fo.depth) = Fo.treeRoot (ys k / 2 ^ Fo.depth))
    (hidx : Fo.idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k, ys k = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k, ys k = e.1 * 2 ^ Fo.depth + e.2.j → g OracleName.leaf e.2.inp = lf k)
    (hreads : Fo.reads = sibVals A Fo.depth V Fo.idx) :
    (runForest (K := K) Fo Fo.reads).det g = true := by
  have hlen : (leavesG g Fo.cs).length = Fo.idx.length := by
    simp [leavesG, Forest.idx]
  rw [det_runForest', hreads]
  exact forestBody_of_val (nodeG g) hdA hm V hp hlf (fun _ => rfl) Fo.treeRoot
    (fun k => hroot k) Fo.idx hidx hmem (leavesG g Fo.cs) hlen (fun n hn k hk => by
      have hn' : n < Fo.cs.length := by simpa [Forest.idx] using hn
      simp only [leavesG, List.getElem_map]
      refine hleaf _ (List.getElem_mem hn') k ?_
      rw [hk]; simp [Forest.idx])

/-- **One yes per forest, at its own reads, is the verifier's yes over all forests** at
`readsF Fs` (each forest takes `F.need` digests, and `F.reads` has that many,
`Forest.length_reads`, ForestFacts.lean:143). -/
theorem runForests_readsF (g : Fam (typedOracleFamily lam K L)) :
    ∀ Fs : List (Forest lam L), (∀ F ∈ Fs, (runForest (K := K) F F.reads).det g = true) →
      (runForests (K := K) Fs (readsF Fs)).det g = true
  | [], _ => rfl
  | F :: Fs, h => by
    have e : readsF (F :: Fs) = F.reads ++ readsF Fs := by simp [readsF]
    show ((runForest (K := K) F ((readsF (F :: Fs)).take F.need)).bind fun a =>
      (runForests (K := K) Fs ((readsF (F :: Fs)).drop F.need)).bind fun b =>
        OComp.pure (a && b)).det g = true
    rw [e, List.take_left' (Forest.length_reads F), List.drop_left' (Forest.length_reads F),
      OComp.det_bind, OComp.det_bind, h F List.mem_cons_self,
      runForests_readsF g Fs (fun G hG => h G (List.mem_cons_of_mem _ hG))]
    rfl

end

/-! ### 4b: the reads from the checks' whole paths -/

section
variable {D : Type} [Inhabited D]

theorem sibOf_ne_self (i : ℕ) : sibOf i ≠ i := by
  unfold sibOf; split <;> omega

/-- One level: the digests read off the paths are V at the sibling places, where every node whose
sibling is not in the list holds that value at the head of its path. -/
theorem reads1_eq (V : ℕ → ℕ → D) (e : ℕ) : ∀ l : List (ℕ × List D),
    (l.map Prod.fst).Pairwise (· < ·) →
    (∀ x ∈ l, (∀ y ∈ l, y.1 ≠ sibOf x.1) → x.2.headD default = V e (sibOf x.1)) →
    reads1 l = (sibs1 e (l.map Prod.fst)).map fun q => V q.1 q.2
  | [], _, _ => rfl
  | [x], _, hc => by
    simp only [reads1, List.map_cons, List.map_nil, sibs1]
    rw [hc x List.mem_cons_self (fun y hy => by
      rw [List.mem_singleton.1 hy]; exact (sibOf_ne_self _).symm)]
  | x :: y :: l, hs, hc => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map,
      forall_eq_or_imp] at hs
    obtain ⟨⟨hxy, hxl⟩, ⟨hyl, hl⟩⟩ := hs
    have hxl' : ∀ z ∈ l, x.1 < z.1 := fun z hz => hxl z.1 ⟨z, hz, rfl⟩
    have hyl' : ∀ z ∈ l, y.1 < z.1 := fun z hz => hyl z.1 ⟨z, hz, rfl⟩
    by_cases hsib : sib x.1 y.1
    · have e1 : reads1 (x :: y :: l) = reads1 l := by simp [reads1, hsib]
      have e2 : sibs1 e ((x :: y :: l).map Prod.fst) = sibs1 e (l.map Prod.fst) := by
        simp [sibs1, hsib]
      rw [e1, e2]
      refine reads1_eq V e l hl fun z hz hn => hc z (by simp [hz]) fun w hw => ?_
      have hz1 := hxl' z hz
      have hz2 := hyl' z hz
      rcases List.mem_cons.1 hw with rfl | hw
      · unfold sibOf; split <;> omega
      rcases List.mem_cons.1 hw with rfl | hw
      · unfold sibOf; split <;> omega
      exact hn w hw
    · have e1 : reads1 (x :: y :: l) = x.2.headD default :: reads1 (y :: l) := by
        simp [reads1, hsib]
      have e2 : sibs1 e ((x :: y :: l).map Prod.fst) =
          (e, sibOf x.1) :: sibs1 e ((y :: l).map Prod.fst) := by
        simp [sibs1, hsib]
      rw [e1, e2, List.map_cons]
      congr 1
      · refine hc x List.mem_cons_self fun w hw => ?_
        rcases List.mem_cons.1 hw with rfl | hw
        · exact (sibOf_ne_self _).symm
        rcases List.mem_cons.1 hw with rfl | hw
        · unfold sibOf; split <;> omega
        have := hyl' w hw
        unfold sibOf; split <;> omega
      · refine reads1_eq V e (y :: l) (by rw [List.map_cons, List.pairwise_cons]; exact ⟨fun a ha => hyl a (List.mem_map.1 ha), hl⟩) fun z hz hn =>
          hc z (List.mem_cons_of_mem _ hz) fun w hw => ?_
        rcases List.mem_cons.1 hw with rfl | hw
        · rcases List.mem_cons.1 hz with rfl | hz
          · unfold sibOf; split <;> omega
          · have := hyl' z hz
            unfold sibOf; split <;> omega
        exact hn w hw

omit [Inhabited D] in
/-- Every parent of `upP` carries the tail of the path of the first of its children in the list. -/
theorem mem_upP : ∀ l : List (ℕ × List D), (l.map Prod.fst).Pairwise (· < ·) →
    ∀ z ∈ upP l, ∃ x ∈ l, z = (x.1 / 2, x.2.tail) ∧ ∀ y ∈ l, y.1 / 2 = x.1 / 2 → x.1 ≤ y.1
  | [], _, z, hz => by simp [upP] at hz
  | [x], _, z, hz => by
    simp only [upP, List.mem_singleton] at hz
    exact ⟨x, List.mem_cons_self, hz, fun y hy _ => by rw [List.mem_singleton.1 hy]⟩
  | x :: y :: l, hs, z, hz => by
    have hs' := hs
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map,
      forall_eq_or_imp] at hs'
    obtain ⟨⟨hxy, hxl⟩, ⟨hyl, hl⟩⟩ := hs'
    have hxl' : ∀ w ∈ l, x.1 < w.1 := fun w hw => hxl w.1 ⟨w, hw, rfl⟩
    have hyl' : ∀ w ∈ l, y.1 < w.1 := fun w hw => hyl w.1 ⟨w, hw, rfl⟩
    have hhead : ∀ w ∈ x :: y :: l, x.1 ≤ w.1 := fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_refl _
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hxy.le
      · exact (hxl' w hw).le
    by_cases hsib : sib x.1 y.1
    · have e1 : upP (x :: y :: l) = (x.1 / 2, x.2.tail) :: upP l := by simp [upP, hsib]
      rw [e1] at hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, rfl, fun w hw _ => hhead w hw⟩
      obtain ⟨x', hx', rfl, hmin⟩ := mem_upP l hl z hz
      refine ⟨x', by simp [hx'], rfl, fun w hw hw2 => ?_⟩
      have h1 := hxl' x' hx'
      have h2 := hyl' x' hx'
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact hmin w hw hw2
    · have e1 : upP (x :: y :: l) = (x.1 / 2, x.2.tail) :: upP (y :: l) := by simp [upP, hsib]
      rw [e1] at hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, rfl, fun w hw _ => hhead w hw⟩
      obtain ⟨x', hx', rfl, hmin⟩ := mem_upP (y :: l) (by rw [List.map_cons, List.pairwise_cons]; exact ⟨fun a ha => hyl a (List.mem_map.1 ha), hl⟩) z hz
      have hyx : y.1 ≤ x'.1 := by
        rcases List.mem_cons.1 hx' with rfl | hx'
        · exact le_refl _
        · exact (hyl' x' hx').le
      refine ⟨x', List.mem_cons_of_mem _ hx', rfl, fun w hw hw2 => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · omega
      · exact hmin w hw hw2

omit [Inhabited D] in
theorem half_mem_upP (l : List (ℕ × List D)) (y : ℕ × List D) (hy : y ∈ l) :
    ∃ y' ∈ upP l, y'.1 = y.1 / 2 := by
  have h := half_mem_up (l.map Prod.fst) y.1 (List.mem_map.2 ⟨y, hy, rfl⟩)
  rw [← map_fst_upP] at h
  obtain ⟨y', hy', e⟩ := List.mem_map.1 h
  exact ⟨y', hy', e⟩

theorem div2_pow (n t : ℕ) : n / 2 / 2 ^ t = n / 2 ^ (t + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

theorem getD_tail (l : List D) (t : ℕ) : l.tail.getD t default = l.getD (t + 1) default := by
  cases l <;> simp

/-- **What a check's whole path must hold.** For every opened leaf x (number x.1, path x.2) and
every level t < d: if x is the first opened leaf below its ancestor i = x.1 / 2^t and no opened
leaf lies below i's sibling, then entry t of x's path is V's value at that sibling (depth d - t). -/
def PathsOK (V : ℕ → ℕ → D) (d : ℕ) (l : List (ℕ × List D)) : Prop :=
  ∀ x ∈ l, ∀ t < d, (∀ y ∈ l, y.1 / 2 ^ t = x.1 / 2 ^ t → x.1 ≤ y.1) →
    (∀ y ∈ l, y.1 / 2 ^ t ≠ sibOf (x.1 / 2 ^ t)) →
      x.2.getD t default = V (d - t) (sibOf (x.1 / 2 ^ t))

theorem pathsOK_upP (V : ℕ → ℕ → D) (d : ℕ) (l : List (ℕ × List D))
    (hs : (l.map Prod.fst).Pairwise (· < ·)) (hc : PathsOK V (d + 1) l) : PathsOK V d (upP l) := by
  intro z hz t ht hfirst hnos
  obtain ⟨x, hx, rfl, hmin⟩ := mem_upP l hs z hz
  simp only [getD_tail, div2_pow] at hfirst hnos ⊢
  have e := hc x hx (t + 1) (by omega) (fun y hy hyx => ?_) (fun y hy hyx => ?_)
  · rw [e, show d + 1 - (t + 1) = d - t by omega]
  · obtain ⟨y', hy', hy1⟩ := half_mem_upP l y hy
    have h := hfirst y' hy' (by rw [hy1, div2_pow, hyx])
    rw [hy1] at h
    rcases Nat.lt_or_ge (x.1 / 2) (y.1 / 2) with hlt | hge
    · omega
    · exact hmin y hy (by omega)
  · obtain ⟨y', hy', hy1⟩ := half_mem_upP l y hy
    exact hnos y' hy' (by rw [hy1, div2_pow, hyx])

/-- **The pruned paths from whole paths.** On strictly increasing leaf numbers, if the whole paths
satisfy `PathsOK V d`, the digests that the walk reads off them are V at the sibling places. -/
theorem reads_eq_of_paths (V : ℕ → ℕ → D) : ∀ (d : ℕ) (l : List (ℕ × List D)),
    (l.map Prod.fst).Pairwise (· < ·) → PathsOK V d l →
      reads d l = (sibs d (l.map Prod.fst)).map fun q => V q.1 q.2
  | 0, _, _, _ => rfl
  | d + 1, l, hs, hc => by
    rw [reads, sibs, List.map_append, reads1_eq V (d + 1) l hs (fun x hx hn => ?_), ← map_fst_upP,
      reads_eq_of_paths V d (upP l) (by rw [map_fst_upP]; exact pairwise_up _ hs)
        (pathsOK_upP V d l hs hc)]
    have e := hc x hx 0 (by omega) (fun y _ hy => by simp at hy; omega)
      (fun y hy => by simpa using hn y hy)
    simp only [pow_zero, Nat.div_one, Nat.sub_zero] at e
    rw [← e]
    cases x.2 <;> rfl

end

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
variable {I X : Type} {lam : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- The opened leaves of a forest with their whole paths, as `Forest.reads` reads them. -/
def leafPathsF (Fo : Forest lam L) : List (ℕ × List (Dig lam)) :=
  Fo.cs.map fun e => (e.1 * 2 ^ Fo.depth + e.2.j, e.2.path)

theorem map_fst_leafPathsF (Fo : Forest lam L) : (leafPathsF Fo).map Prod.fst = Fo.idx := by
  simp [leafPathsF, Forest.idx]

/-- **The reads premise from the checks' paths.** If every check's whole path holds the grid's
value at the sibling of its ancestor, at each level where the check is the first opened leaf below
that ancestor and no opened leaf lies below the sibling (`PathsOK`), the verifier's reads are
`sibVals`. -/
theorem reads_of_paths (Fo : Forest lam L) {A : ℕ} (V : ℕ → ℕ → Dig lam)
    (hidx : Fo.idx.Pairwise (· < ·))
    (hp : PathsOK (fun e i => V (e + (A - Fo.depth)) i) Fo.depth (leafPathsF Fo)) :
    Fo.reads = sibVals A Fo.depth V Fo.idx := by
  have h := reads_eq_of_paths (fun e i => V (e + (A - Fo.depth)) i) Fo.depth (leafPathsF Fo)
    (by rw [map_fst_leafPathsF Fo]; exact hidx) hp
  rw [map_fst_leafPathsF Fo] at h
  exact h

/-- **The parsed form's pruned paths.** Where the checks' whole paths are made from a pruned list s
(`Octopus.fill`, as the parser does, Run/ParseBS.lean:79 `OpenB.paths`) with as many digests as the
walk takes, the verifier's reads are s itself (`Octopus.reads_fill`). So the 4b premise is
`s = sibVals …`: the opening's given digests, in the file's order, are the grid's sibling values. -/
theorem reads_of_fill (Fo : Forest lam L) (s : List (Dig lam))
    (hf : leafPathsF Fo = Fo.idx.zip (fill Fo.depth Fo.idx s)) (hs : s.length = Fo.need) :
    Fo.reads = s := by
  have h := reads_fill (Dig lam) Fo.depth Fo.idx s (by rw [hs]; rfl)
  rw [← hf] at h
  rw [show Fo.reads = reads Fo.depth (leafPathsF Fo) from rfl, h,
    show need Fo.depth Fo.idx = Fo.need from rfl, ← hs, List.take_length]

end

end FlashVerify.Merkle

/-! ### 4b at the byte level: the grid's valuation named -/

namespace FlashVerify.Merkle.GridRowT
open FlashVerify.Merkle FlashVerify.Merkle.GridRow FlashVerify.Bytes Octopus

section
variable {p : ℕ} [Fact p.Prime] {N a T : ℕ}

/-- `ForestGT d m` with its valuation V named: sorted bit positions in the T trees, V consistent
for `vhT cfg` on the first d levels above the slots, V the leaf digests at the slots, and the
trees' roots at the top. -/
def ForestGTV (d : ℕ) (m : OMsgFT N a T (F p)) (V : ℕ → ℕ → ByteArray) : Prop :=
  (∀ k : Fin N, BitsN m.b[k]) ∧ Monotone (fun k : Fin N => posN m.b[k]) ∧
    (∀ k : Fin N, posN m.b[k] / 2 ^ d < T) ∧
    PCons (vhT (toBA m.cfg)) a (fun k => posN m.b[k]) V d ∧
    (∀ k : Fin N, V a (posN m.b[k]) = toBA m.lf[k]) ∧
    ∀ k : Fin N, rootOfT m (posN m.b[k] / 2 ^ d) = V (a - d) (posN m.b[k] / 2 ^ d)

theorem forestGT_iff (d : ℕ) (m : OMsgFT N a T (F p)) : ForestGT d m ↔ ∃ V, ForestGTV d m V := by
  unfold ForestGT ForestGTV WalkOK
  constructor
  · rintro ⟨h1, h2, h3, V, h4, h5, h6⟩; exact ⟨V, h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨V, h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, V, h4, h5, h6⟩

end

section
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
variable {p : ℕ} [Fact p.Prime] {N a T : ℕ}

/-- **A forest opening against `runForest` at the verifier's own reads, from the node law.** As
`runForest_of_nodeLaw`, for a named valuation V of the grid (`ForestGTV`): if the digests read off
the checks' paths are the digests of V's values at the sibling places, `runForest Fo Fo.reads`
says yes under g. -/
theorem runForest_reads_of_forestGTV {I X : Type} {K : ℕ} {L : BatchProtocolWithLeafBody I X}
    (g : Fam (typedOracleFamily 256 K L)) (Fo : Forest 256 L) {d : ℕ} (hFd : Fo.depth = d)
    (hd : d ≤ a) {m : OMsgFT N a T (F p)} {V : ℕ → ℕ → ByteArray} (hG : ForestGTV d m V)
    (hnode : ∀ l r : ByteArray, l.size = 32 → r.size = 32 →
      nodeG g (_root_.Run.bytesToDig l) (_root_.Run.bytesToDig r) =
        _root_.Run.bytesToDig (Proto.vh (toBA m.cfg) l r))
    (hR : ∀ x < T, Fo.treeRoot x = _root_.Run.bytesToDig (rootOfT m x))
    (hidx : Fo.idx.Pairwise (· < ·)) (hmem : ∀ x, x ∈ Fo.idx ↔ ∃ k : Fin N, posN m.b[k] = x)
    (hleaf : ∀ e ∈ Fo.cs, ∀ k : Fin N, posN m.b[k] = e.1 * 2 ^ Fo.depth + e.2.j →
      g OracleName.leaf e.2.inp = _root_.Run.bytesToDig (toBA m.lf[k]))
    (hreads : Fo.reads = (sibVals a d V Fo.idx).map _root_.Run.bytesToDig) :
    (runForest (K := K) Fo Fo.reads).det g = true := by
  subst hFd
  obtain ⟨-, hm, hT, hp, hlf, hr⟩ := hG
  refine runForest_reads_of_val g Fo hd hm (fun e i => _root_.Run.bytesToDig (V e i))
    (pcons_map _ _ _root_.Run.bytesToDig (vhT_hom (nodeG g) _ hnode) hp)
    (lf := fun k => _root_.Run.bytesToDig (toBA m.lf[k])) (fun k => by simp only; rw [hlf k])
    (fun k => by simp only; rw [← hr k, hR _ (hT k)]) hidx hmem hleaf ?_
  rw [hreads, sibVals_map]

/-- **What links one executable forest to one grid** (section 10, step 4a, plus the 4b premise),
for a leaf law `Leaf` (at the executable family: `SpellsLeaf`). Fields: the depth; the tree roots
are the public roots' digests, for the T public trees only (an own tree's forest has
`treeRoot = fun _ => root`, Verifier.lean:456, so `∀ x` would ask `root = bytesToDig empty` past T); the opened leaf numbers strictly increasing and exactly the slots'
positions; each check's leaf query spells its slot's public leaf digest; the verifier's reads are
the grid's sibling values. -/
structure ForestMatch {I X : Type} {L : BatchProtocolWithLeafBody I X}
    {p N a T : ℕ} [Fact p.Prime] (Leaf : LeafIn L → ByteArray → Prop)
    (Fo : Forest 256 L) (d : ℕ) (m : OMsgFT N a T (F p))
    (V : ℕ → ℕ → ByteArray) : Prop where
  depth : Fo.depth = d
  roots : ∀ x < T, Fo.treeRoot x = _root_.Run.bytesToDig (rootOfT m x)
  idx_lt : Fo.idx.Pairwise (· < ·)
  idx_mem : ∀ x, x ∈ Fo.idx ↔ ∃ j : Fin N, posN m.b[j] = x
  leaf : ∀ e ∈ Fo.cs, ∀ j : Fin N, posN m.b[j] = e.1 * 2 ^ Fo.depth + e.2.j →
    Leaf e.2.inp (toBA m.lf[j])
  reads : Fo.reads = (sibVals a d V Fo.idx).map _root_.Run.bytesToDig

end

end FlashVerify.Merkle.GridRowT

/-! ### At the executable family -/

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

/-- **One forest, at the verifier's own reads, at the executable family.** A forest that matches
a grid (`ForestMatch` at `SpellsLeaf`) whose named valuation satisfies `ForestGTV` and whose
configuration digest is the executable's c is accepted by `runForest Fo Fo.reads`. -/
theorem runForest_famFQ_match {p : ℕ} [Fact p.Prime] {N a T d : ℕ}
    (Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)) (hd : d ≤ a)
    {m : OMsgFT N a T (F p)} {V : ℕ → ℕ → ByteArray} (hG : ForestGTV d m V)
    (hcfg : FlashVerify.Bytes.toBA m.cfg = c) (hc : c.size = 32)
    (hM : ForestMatch (SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt) Fo d m V) :
    (runForest (K := K + 1) Fo Fo.reads).det (famFQ DK DP runK runP rK rP depthReq early lk aL K bk
        _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      = true := by
  have hn := nodeLaw_famFQ DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR
    linkF dK dP bk hc
  refine runForest_reads_of_forestGTV _ Fo hM.depth hd hG (fun l r hl hr => ?_) hM.roots hM.idx_lt
    hM.idx_mem (fun e he j hj => leaf_of_spells DK DP runK runP rK rP depthReq early lk aL salt K h₀
      k c' sp okS r₀ c sR linkF dK dP bk e.2.inp _ (hM.leaf e he j hj)) hM.reads
  rw [hcfg]
  exact hn l r hl hr

/-- **All forests: the verifier's `runForests Fs (readsF Fs)` at the executable family.** If every
forest of Fs matches some grid with configuration digest c (its own N, a, T, d, public message and
named valuation), the joint verification of all forests, at the digests read off the proof's paths,
says yes. -/
theorem runForests_famFQ_match {p : ℕ} [Fact p.Prime] (hc : c.size = 32)
    (Fs : List (Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL)))
    (h : ∀ Fo ∈ Fs, ∃ (N a T d : ℕ) (m : OMsgFT N a T (F p)) (V : ℕ → ℕ → ByteArray),
      d ≤ a ∧ ForestGTV d m V ∧ FlashVerify.Bytes.toBA m.cfg = c ∧
      ForestMatch (SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt) Fo d m V) :
    (runForests (K := K + 1) Fs (readsF Fs)).det (famFQ DK DP runK runP rK rP depthReq early lk aL K
        bk _root_.Fmt.oracle
        (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK dP))
      = true :=
  runForests_readsF _ Fs fun Fo hFo => by
    obtain ⟨N, a, T, d, m, V, hd, hG, hcfg, hM⟩ := h Fo hFo
    exact runForest_famFQ_match DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c
      sR linkF dK dP bk Fo hd hG hcfg hc hM

/-- **From the ensemble, at the verifier's own reads.** If a witness for the public forest opening
satisfies `ForestGen.ensembleFTG` and balances every channel, then every executable forest that
matches the grid for EVERY valuation the grid may have (the reads premise, `ForestMatch.reads`, for
each V with `ForestGTV`) is accepted by `runForest Fo Fo.reads` at the executable family. With
today's circuit the free sibling cells are unconstrained, so V's sibling values are not fixed and
this premise cannot be met; the circuit change of section 10 (4b) fixes them. -/
theorem soundness_runForest_famFQ_reads {p : ℕ} [Fact p.Prime] [Fact (p > 2^16 + 2^8)] {N a T : ℕ}
    [NeZero N] (d : ℕ) (hd : d ≤ a) (hp : 2 ^ (a + 1) < p) (hT : T < p) (balance : Balance (F p)) :
    (ForestGen.ensembleFTG (N := N) (T := T) d hd hp hT).Soundness balance (fun _ _ => True)
      (fun m => FlashVerify.Bytes.toBA m.cfg = c → c.size = 32 →
        ∀ Fo : Forest 256 (carF DK DP runK runP rK rP depthReq early lk aL),
        (∀ V, ForestGTV d m V →
          ForestMatch (SpellsLeaf DK DP runK runP rK rP depthReq early lk aL salt) Fo d m V) →
        (runForest (K := K + 1) Fo Fo.reads).det (famFQ DK DP runK runP rK rP depthReq early lk aL K
          bk _root_.Fmt.oracle
          (prepF DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c sR linkF dK
            dP)) = true) := by
  intro pub hs hA hst hcfg hc Fo hM
  obtain ⟨V, hV⟩ := (forestGT_iff d _).1 (ForestGen.soundnessFTG (N := N) d hd hp hT balance pub hs hA hst)
  exact runForest_famFQ_match DK DP runK runP rK rP depthReq early lk aL salt K h₀ k c' sp okS r₀ c
    sR linkF dK dP bk Fo hd hV hcfg hc (hM V hV)

end FlashVerify.Merkle.ForestMatch.Exec

/-! ### 4a: what follows from the construction of the parsed proof's own forests -/

namespace TypedOracleCompiler.Compile.Batch
open _root_.Compile TypedOracleCompiler.Iop Rom
open _root_.Iop hiding BatchProtocol

variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- The leaf numbers of `checksCompL`'s checks are a sublist of the list it walks
(ListedForests.lean:84). -/
theorem _root_.FlashVerify.Merkle.ForestMatch.checksCompL_sublist {r : Round}
    (posAt : ℕ → Option r.Pos) (depth : ℕ) (emb : (p : r.Pos) → r.Sym p → Body L) (rt : Dig lam)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (js : List ℕ) (cs : List (Check lam L)), checksCompL posAt depth emb rt f js = some cs →
      (cs.map Check.j).Sublist js
  | [], cs, h => by
    obtain rfl : [] = cs := Option.some.inj h
    exact List.Sublist.slnil
  | j :: js, cs, h => by
    simp only [checksCompL] at h
    split at h
    · split at h
      · rename_i op cs' _ hcs
        obtain rfl := Option.some.inj h
        simp only [List.map_cons]
        exact (FlashVerify.Merkle.ForestMatch.checksCompL_sublist posAt depth emb rt f js cs'
          hcs).cons₂ j
      · cases h
    · exact (FlashVerify.Merkle.ForestMatch.checksCompL_sublist posAt depth emb rt f js cs h).cons j

theorem _root_.FlashVerify.Merkle.ForestMatch.pairwise_headD {jss : List (List ℕ)}
    (hj : ∀ js ∈ jss, js.Pairwise (· < ·)) : (jss.headD []).Pairwise (· < ·) := by
  cases jss with
  | nil => exact List.Pairwise.nil
  | cons js _ => exact hj js List.mem_cons_self

/-- Along strictly increasing lists of read leaves, every tree's checks from `checksTreesL`
(ListedForests.lean:98) have strictly increasing leaf numbers. -/
theorem _root_.FlashVerify.Merkle.ForestMatch.checksTreesL_pairwise {r : Round}
    (posAt : ℕ → ℕ → Option r.Pos) (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (rt : List (Dig lam)) (jss : List (List ℕ))
      (l : List (ℕ × Dig lam × List (Check lam L))), (∀ js ∈ jss, js.Pairwise (· < ·)) →
      checksTreesL posAt emb f k ds rt jss = some l → ∀ z ∈ l, (z.2.2.map Check.j).Pairwise (· < ·)
  | _, [], _, _, l, _, h, z, hz => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz
  | _, _ :: _, [], _, l, _, h, z, hz => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz
  | k, d :: ds, c :: cs, jss, l, hj, h, z, hz => by
    simp only [checksTreesL] at h
    split at h
    · rename_i a b ha hb
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.Pairwise.sublist
          (FlashVerify.Merkle.ForestMatch.checksCompL_sublist _ _ _ _ _ _ a ha)
          (FlashVerify.Merkle.ForestMatch.pairwise_headD hj)
      · exact FlashVerify.Merkle.ForestMatch.checksTreesL_pairwise posAt emb f (k + 1) ds cs
          jss.tail b (fun js hjs => hj js (List.mem_of_mem_tail hjs)) hb z hz
    · cases h

/-- A forest of `forestsT` (Verifier.lean:455): one tree of the list, whole or cut; every check has
tree number 0, the tree's depth and the tree's root. -/
theorem _root_.FlashVerify.Merkle.ForestMatch.mem_forestsT (pr : Bool)
    (l : List (ℕ × Dig lam × List (Check lam L))) (F : Forest lam L) (hF : F ∈ forestsT pr l) :
    ∃ z ∈ l, F.depth = z.1 ∧ (∀ t, F.treeRoot t = z.2.1) ∧ (F.cs.map Prod.snd).Sublist z.2.2 ∧
      ∀ e ∈ F.cs, e.1 = 0 := by
  unfold forestsT at hF
  obtain ⟨z, hz, hF⟩ := List.mem_flatMap.1 hF
  refine ⟨z, hz, ?_⟩
  unfold Forest.split at hF
  cases pr with
  | true =>
    obtain rfl := List.mem_singleton.1 hF
    refine ⟨rfl, fun _ => rfl, by simp, fun e he => ?_⟩
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
    rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hF
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hF
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun _ => rfl, by simpa using hc, fun e' he' => ?_⟩
    rw [List.mem_singleton.1 he']

/-- With tree number 0 everywhere, a forest's leaf numbers are its checks' leaf numbers. -/
theorem _root_.FlashVerify.Merkle.ForestMatch.idx_of_zero (F : Forest lam L)
    (h : ∀ e ∈ F.cs, e.1 = 0) : F.idx = (F.cs.map Prod.snd).map Check.j := by
  unfold Forest.idx
  rw [List.map_map]
  exact List.map_congr_left fun e he => by simp [h e he]

/-- Every list of read leaves, of every round and both components, is strictly increasing. -/
def _root_.FlashVerify.Merkle.ForestMatch.SortedRd (rd : Leaves) : Prop :=
  ∀ x ∈ rd, (∀ js ∈ x.1, js.Pairwise (· < ·)) ∧ ∀ js ∈ x.2, js.Pairwise (· < ·)

theorem _root_.FlashVerify.Merkle.ForestMatch.sortedRd_headD {rd : Leaves}
    (h : FlashVerify.Merkle.ForestMatch.SortedRd rd) :
    (∀ js ∈ (rd.headD ([], [])).1, js.Pairwise (· < ·)) ∧
      ∀ js ∈ (rd.headD ([], [])).2, js.Pairwise (· < ·) := by
  cases rd with
  | nil => exact ⟨(fun _ h => by simp at h), (fun _ h => by simp at h)⟩
  | cons x _ => exact h x List.mem_cons_self

/-- **The own forests' leaf numbers rise.** If every list of read leaves is strictly increasing
(as `LeavesT` asks: each is a filter of `List.range (2^depth)`, ListedForests.lean:116), every
forest that `forestsBX` (LessWire.lean:138) builds has a strictly increasing idx, and tree number 0
at every check. -/
theorem _root_.FlashVerify.Merkle.ForestMatch.pairwise_forestsBX :
    ∀ (s : Shape) (W : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p))) (rd : Leaves)
      (Fs : List (Forest lam L)), FlashVerify.Merkle.ForestMatch.SortedRd rd →
      forestsBX s W emb rts f rd = some Fs →
      ∀ F ∈ Fs, F.idx.Pairwise (· < ·) ∧ ∀ e ∈ F.cs, e.1 = 0
  | [], _, _, _, _, _, Fs, _, h, F, hF => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; cases hF
  | _ :: s, (w, W), emb, (rt, rts), f, rd, Fs, hrd, h, F, hF => by
    simp only [forestsBX] at h
    split at h
    · rename_i a b c ha hb hc
      obtain rfl := Option.some.inj h
      have hh := FlashVerify.Merkle.ForestMatch.sortedRd_headD hrd
      have own : ∀ (pr : Bool) (l : List (ℕ × Dig lam × List (Check lam L))),
          (∀ z ∈ l, (z.2.2.map Check.j).Pairwise (· < ·)) → F ∈ forestsT pr l →
          F.idx.Pairwise (· < ·) ∧ ∀ e ∈ F.cs, e.1 = 0 := fun pr l hl hF => by
        obtain ⟨z, hz, -, -, hsub, h0⟩ := FlashVerify.Merkle.ForestMatch.mem_forestsT pr l F hF
        refine ⟨?_, h0⟩
        rw [FlashVerify.Merkle.ForestMatch.idx_of_zero F h0]
        exact List.Pairwise.sublist (hsub.map Check.j) (hl z hz)
      simp only [List.mem_append] at hF
      rcases hF with hF | hF | hF
      · exact own _ a (FlashVerify.Merkle.ForestMatch.checksTreesL_pairwise _ _ _ 0 _ _ _ a hh.1 ha)
          hF
      · exact own _ b (FlashVerify.Merkle.ForestMatch.checksTreesL_pairwise _ _ _ 0 _ _ _ b hh.2 hb)
          hF
      · exact FlashVerify.Merkle.ForestMatch.pairwise_forestsBX s W _ rts _ rd.tail c
          (fun x hx => hrd x (List.mem_of_mem_tail hx)) hc F hF
    · cases h

end TypedOracleCompiler.Compile.Batch


/- Checked (7 Nov 2026): `#print axioms` of runForests_readsF, reads_of_paths, reads_of_fill,
ForestMatch.Exec.runForests_famFQ_match, soundness_runForest_famFQ_reads, pairwise_forestsBX:
[propext, Classical.choice, Quot.sound] or fewer. -/
