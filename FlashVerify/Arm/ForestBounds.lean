import FlashVerify.Arm.Forest
import OnBytes.Maker.WireLaws
import OnBytes.Maker.LessWhole
import OnBytes.Maker.ListedWhole
import OnBytes.TypedOracleCompiler.Joined.WireOf

/-!
# Arm ties: h3n and h3w of `armBAt_of_duties` (the forests' count and shape)

For the forests `Fs` of h3 (`forestsOfX QW SLW (wlOne a) … (rdWhole … ρ) (rdEWhole … ρ) rts = some Fs`):

**h3n, count** (`h3n_whole`, no premise): every check of `forestsOfX` reads one listed leaf
(`checksCompL` makes at most one check per listed leaf, `checksExtL` one per listed position), so
`(flatF Fs).length ≤ fb_leavesLen rd + rdE.length` (`fb_forestsOfX_len`). At the whole file's read lists
the trees' lists are `risingOf` of the tree wants (fewer or equal), the trees of the three chains
are numbered in disjoint windows `[0,t₁)`, `[t₁,t₁+t₂)`, `[t₁+t₂, …)`, and the stored positions are
`risingOf` of the table wants; so the count is at most `(wantsAll …).length` (`fb_whole_len`), which
upstream's `wantsOf_len` bounds by `nOpenW D` under `DrawnFitsT` for the three chains. At hash blocks
(`ckP f`) `DrawnFitsT` holds outright (`drawnFitsT_ckP`). So h3n holds for every proof string and
every challenge: it is a public bound, no premise.

**h3w, shape** (`h3w_whole`): every check's `depth` is its forest's depth, which is a tree depth of
the lesser records (`lessWhole`, by `lessWhole_eq` the records of `wiresOf`, whose depths are
`≤ maxDepthW D` by upstream's `wiresOf_depthLe`) or the stored table's depth `D.a ≤ maxDepthW D`.
`Check.wellFormed` also asks `path.length = depth` and `j < 2 ^ depth`. The path is the prover's
(on `piBE`'s route a file row's whole path, `opensT_tabs_path`), so this is NOT a plan fact: it is
the premise `hok`, (a): the arm step's per-row `PathOKA` check (Forest.lean), the same check that
h4's `slotsFor_of_checks` uses; `wf_of_pathOK` turns that check into `hok`'s form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Arm.ForestBounds
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-! ### Generic: count and depth of `forestsOfX`'s checks -/

section Generic
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- The total length of read lists. -/
def fb_leavesLen (rd : Leaves) : ℕ :=
  (rd.map fun r => (r.1.map List.length).sum + (r.2.map List.length).sum).sum

theorem fb_leavesLen_cons (r : List (List ℕ) × List (List ℕ)) (rd : Leaves) :
    fb_leavesLen (r :: rd) = (r.1.map List.length).sum + (r.2.map List.length).sum + fb_leavesLen rd := by
  unfold fb_leavesLen; rw [List.map_cons, List.sum_cons]

theorem fb_leavesLen_append (a b : Leaves) : fb_leavesLen (a ++ b) = fb_leavesLen a + fb_leavesLen b := by
  unfold fb_leavesLen; rw [List.map_append, List.sum_append]

theorem fb_checksCompL_len {r : Round} (posAt : ℕ → Option r.Pos) (depth : ℕ)
    (emb : (p : r.Pos) → r.Sym p → Body L) (rt : Dig lam)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (js : List ℕ) (cs : List (Check lam L)), checksCompL posAt depth emb rt f js = some cs →
      cs.length ≤ js.length ∧ ∀ c ∈ cs, c.depth = depth
  | [], cs, h => by
    simp only [checksCompL, Option.some.injEq] at h; subst h
    exact ⟨Nat.le_refl _, fun c hc => by cases hc⟩
  | j :: js, cs, h => by
    unfold checksCompL at h
    split at h
    · split at h
      · rename_i op cs' hop hcs'
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨h1, h2⟩ := fb_checksCompL_len posAt depth emb rt f js cs' hcs'
        refine ⟨by rw [List.length_cons, List.length_cons]; omega, fun c hc => ?_⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · rfl
        · exact h2 c hc
      · cases h
    · obtain ⟨h1, h2⟩ := fb_checksCompL_len posAt depth emb rt f js cs h
      exact ⟨by rw [List.length_cons]; omega, h2⟩

theorem fb_checksTreesL_len {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (cs : List (Dig lam)) (jss : List (List ℕ)) a,
      checksTreesL posAt emb f k ds cs jss = some a →
      (a.map fun z => z.2.2.length).sum ≤ (jss.map List.length).sum ∧
      ∀ z ∈ a, z.1 ∈ ds ∧ ∀ c ∈ z.2.2, c.depth = z.1
  | k, d :: ds, c :: cs, jss, a, h => by
    unfold checksTreesL at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨l1, d1⟩ := fb_checksCompL_len (posAt k) d emb c f _ _ ha
      obtain ⟨l2, d2⟩ := fb_checksTreesL_len posAt emb f (k + 1) ds cs jss.tail b' hb
      have hj : (jss.map List.length).sum =
          (jss.headD []).length + (jss.tail.map List.length).sum := by
        cases jss with
        | nil => rfl
        | cons x xs =>
          show (x.length :: xs.map List.length).sum = x.length + (xs.map List.length).sum
          exact List.sum_cons
      refine ⟨?_, ?_⟩
      · rw [hj, List.map_cons, List.sum_cons]
        exact Nat.add_le_add l1 l2
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨List.mem_cons_self, d1⟩
        · obtain ⟨m, hm⟩ := d2 z hz
          exact ⟨List.mem_cons_of_mem _ m, hm⟩
    · cases h
  | _, [], _, _, a, h => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_le _, fun z hz => by cases hz⟩
  | _, _ :: _, [], _, a, h => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_le _, fun z hz => by cases hz⟩

theorem fb_flatF_length (Fs : List (Forest lam L)) :
    (flatF Fs).length = (Fs.map fun G => G.cs.length).sum := by
  induction Fs with
  | nil => rfl
  | cons F Fs ih =>
    unfold flatF at ih ⊢
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.map_cons, List.sum_cons]

theorem fb_split_len (pr : Bool) (F : Forest lam L) :
    ((Forest.split pr F).map fun G => G.cs.length).sum = F.cs.length := by
  obtain ⟨d, t, cs⟩ := F
  cases pr
  · show ((cs.map fun e => (⟨d, t, [e]⟩ : Forest lam L)).map fun G => G.cs.length).sum = cs.length
    induction cs with
    | nil => rfl
    | cons e l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
      show 1 + l.length = l.length + 1
      omega
  · show (([⟨d, t, cs⟩] : List (Forest lam L)).map fun G => G.cs.length).sum = cs.length
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem fb_split_mem (pr : Bool) (F G : Forest lam L) (h : G ∈ Forest.split pr F) :
    G.depth = F.depth ∧ ∀ e ∈ G.cs, e ∈ F.cs := by
  unfold Forest.split at h
  cases pr
  · rw [if_neg Bool.false_ne_true] at h
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, fun e' he' => by rw [List.mem_singleton.1 he']; exact he⟩
  · rw [if_pos rfl] at h
    rw [List.mem_singleton.1 h]
    exact ⟨rfl, fun _ h => h⟩

theorem fb_forestsT_len (pr : Bool) (l : List (ℕ × Dig lam × List (Check lam L))) :
    ((forestsT pr l).map fun G => G.cs.length).sum = (l.map fun z => z.2.2.length).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    unfold forestsT at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, fb_split_len, List.map_cons,
      List.sum_cons]
    show (z.2.2.map fun c => ((0 : ℕ), c)).length + _ = _
    rw [List.length_map]

theorem fb_forestsT_depth (pr : Bool) (l : List (ℕ × Dig lam × List (Check lam L))) (m : ℕ)
    (hl : ∀ z ∈ l, z.1 ≤ m ∧ ∀ c ∈ z.2.2, c.depth = z.1) :
    ∀ F ∈ forestsT pr l, F.depth ≤ m ∧ ∀ e ∈ F.cs, e.2.depth = F.depth := by
  intro F hF
  unfold forestsT at hF
  obtain ⟨z, hz, hF⟩ := List.mem_flatMap.1 hF
  obtain ⟨hd, hc⟩ := fb_split_mem pr _ F hF
  obtain ⟨hm, hz2⟩ := hl z hz
  refine ⟨by rw [hd]; exact hm, fun e he => ?_⟩
  obtain ⟨c, hc', rfl⟩ := List.mem_map.1 (hc e he)
  rw [hd]
  exact hz2 c hc'

theorem fb_forestsBX_len :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves) (A : List (Forest lam L)), forestsBX s sl emb rts f rd = some A →
      (A.map fun G => G.cs.length).sum ≤ fb_leavesLen rd
  | [], _, _, _, _, rd, A, h => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; exact Nat.zero_le _
  | _ :: s, (w, W), emb, (rt, rts), f, rd, A, h => by
    unfold forestsBX at h
    split at h
    · rename_i a b c ha hb hc
      simp only [Option.some.injEq] at h; subst h
      have h1 := (fb_checksTreesL_len _ _ _ 0 w.depth0 (rt.1.getD []) _ a ha).1
      have h2 := (fb_checksTreesL_len _ _ _ 0 w.depthJ (rt.2.getD []) _ b hb).1
      have h3 := fb_forestsBX_len s W (fun p => emb (.inr p)) rts (fun p => f (.inr p)) rd.tail c hc
      have hr : fb_leavesLen rd = ((rd.headD ([], [])).1.map List.length).sum +
          ((rd.headD ([], [])).2.map List.length).sum + fb_leavesLen rd.tail := by
        cases rd with
        | nil => rfl
        | cons x xs => exact fb_leavesLen_cons x xs
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, fb_forestsT_len,
        fb_forestsT_len, hr]
      omega
    · cases h

/-- Lesser records whose trees are all at most m deep. -/
def fb_DepthLeL (m : ℕ) : (s : Shape) → WireSL lam K s → Prop
  | [], _ => True
  | _ :: s, (w, W) => ((∀ e ∈ w.depth0, e ≤ m) ∧ ∀ e ∈ w.depthJ, e ≤ m) ∧ fb_DepthLeL m s W

theorem fb_depthLeL_lessS (m : ℕ) :
    ∀ (s : Shape) (A : RoundSplits s) (W : TypedOracleCompiler.Iop.RoundsQueryLayout lam K s A),
      TypedOracleCompiler.Iop.RoundsQueryLayout.DepthLe m s A W → fb_DepthLeL m s (lessS s A W)
  | [], _, _, _ => trivial
  | _ :: s, (_, A), (_, W), h => ⟨h.1, fb_depthLeL_lessS m s A W h.2⟩

theorem fb_forestsBX_depth (m : ℕ) :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves) (A : List (Forest lam L)), fb_DepthLeL m s sl →
      forestsBX s sl emb rts f rd = some A →
      ∀ F ∈ A, F.depth ≤ m ∧ ∀ e ∈ F.cs, e.2.depth = F.depth
  | [], _, _, _, _, _, A, _, h => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; intro F hF; cases hF
  | _ :: s, (w, W), emb, (rt, rts), f, rd, A, hD, h => by
    have h0 : ∀ e ∈ w.depth0, e ≤ m := hD.1.1
    have hJ : ∀ e ∈ w.depthJ, e ≤ m := hD.1.2
    have hW : fb_DepthLeL m s W := hD.2
    unfold forestsBX at h
    split at h
    · rename_i a b c ha hb hc
      simp only [Option.some.injEq] at h; subst h
      intro F hF
      rcases List.mem_append.1 hF with hF | hF
      · refine fb_forestsT_depth _ a m (fun z hz => ?_) F hF
        obtain ⟨hz1, hz2⟩ := (fb_checksTreesL_len _ _ _ 0 w.depth0 (rt.1.getD []) _ a ha).2 z hz
        exact ⟨h0 _ hz1, hz2⟩
      rcases List.mem_append.1 hF with hF | hF
      · refine fb_forestsT_depth _ b m (fun z hz => ?_) F hF
        obtain ⟨hz1, hz2⟩ := (fb_checksTreesL_len _ _ _ 0 w.depthJ (rt.2.getD []) _ b hb).2 z hz
        exact ⟨hJ _ hz1, hz2⟩
      · exact fb_forestsBX_depth m s W (fun p => emb (.inr p)) rts (fun p => f (.inr p)) rd.tail c
          hW hc F hF
    · cases h

theorem fb_checksExtL_len {E : ExtSpec} (wl : WireELess E) (emb : E.Sym → Body L)
    (cms : List (Dig lam)) (g : E.Pos → Option (Opening lam E.Sym)) :
    ∀ (rd : List E.Pos) (cs : List (ℕ × Check lam L)), checksExtL wl emb cms g rd = some cs →
      cs.length = rd.length ∧ ∀ e ∈ cs, e.2.depth = wl.depth
  | [], cs, h => by
    simp only [checksExtL, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun e he => by cases he⟩
  | p :: ps, cs, h => by
    cases hg : g p <;> cases hc : checksExtL wl emb cms g ps <;>
      simp only [checksExtL, hg, hc, reduceCtorEq, Option.some.injEq] at h
    rename_i op cs'
    subst h
    obtain ⟨h1, h2⟩ := fb_checksExtL_len wl emb cms g ps cs' hc
    refine ⟨by rw [List.length_cons, List.length_cons, h1], fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    · exact h2 e he

theorem fb_forestExtL_len {E : ExtSpec} (wl : WireELess E) (emb : E.Sym → Body L)
    (cms : List (Dig lam)) (g : E.Pos → Option (Opening lam E.Sym)) (rd : List E.Pos)
    (B : List (Forest lam L)) (h : forestExtL wl emb cms g rd = some B) :
    (B.map fun G => G.cs.length).sum = rd.length ∧
      ∀ F ∈ B, F.depth = wl.depth ∧ ∀ e ∈ F.cs, e.2.depth = F.depth := by
  unfold forestExtL at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h1, h2⟩ := fb_checksExtL_len wl emb cms g rd cs hcs
  refine ⟨by rw [fb_split_len]; exact h1, fun F hF => ?_⟩
  obtain ⟨hd, hc⟩ := fb_split_mem _ _ F hF
  refine ⟨hd, fun e he => ?_⟩
  rw [hd]
  exact h2 e (hc e he)

/-- **The count of h3's checks**: at most the read lists' total length. -/
theorem fb_forestsOfX_len {Y : Type} {E : ExtSpec} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape) (Fs : List (Forest lam L))
    (h : forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs) :
    (flatF Fs).length ≤ fb_leavesLen rd + rdE.length := by
  unfold forestsOfX at h
  split at h
  · rename_i A B hA hB
    simp only [Option.some.injEq] at h; subst h
    rw [fb_flatF_length, List.map_append, List.sum_append,
      (fb_forestExtL_len wl embE cms π.ext rdE B hB).1]
    have := fb_forestsBX_len Q.loc.shape sl embS rts π.opens rd A hA
    omega
  · cases h

/-- **The depths of h3's checks**: each is its forest's, at most m when the lesser records' trees
and the stored table are. -/
theorem fb_forestsOfX_depth {Y : Type} {E : ExtSpec} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape) (Fs : List (Forest lam L)) (m : ℕ)
    (hsl : fb_DepthLeL m Q.loc.shape sl) (hwl : wl.depth ≤ m)
    (h : forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs) :
    ∀ F ∈ Fs, F.depth ≤ m ∧ ∀ e ∈ F.cs, e.2.depth = F.depth := by
  unfold forestsOfX at h
  split at h
  · rename_i A B hA hB
    simp only [Option.some.injEq] at h; subst h
    intro F hF
    rcases List.mem_append.1 hF with hF | hF
    · exact fb_forestsBX_depth m _ sl embS rts π.opens rd A hsl hA F hF
    · obtain ⟨hd, he⟩ := (fb_forestExtL_len wl embE cms π.ext rdE B hB).2 F hF
      exact ⟨by rw [hd]; exact hwl, he⟩
  · cases h

/-- **h3w from the depths and the path checks.** `hok` (a): every check's path has its forest's
depth as length and its leaf number is below `2 ^ depth` (the arm's `PathOKA`, `wf_of_pathOK`). -/
theorem fb_forestsOfX_wf {Y : Type} {E : ExtSpec} (Q : BatchInteractiveOracleProof Y E)
    (sl : WireSL lam K Q.loc.shape) (wl : WireELess E)
    (embS : (p : OPos Q.loc.shape) → OSym Q.loc.shape p → Body L)
    (embE : E.Sym → Body L) (cms : List (Dig lam)) (π : OneProtocolProof lam Q) (rd : Leaves)
    (rdE : List E.Pos) (rts : RootsOfChain lam Q.loc.shape) (Fs : List (Forest lam L)) (m : ℕ)
    (hsl : fb_DepthLeL m Q.loc.shape sl) (hwl : wl.depth ≤ m)
    (h : forestsOfX Q sl wl embS embE cms π rd rdE rts = some Fs)
    (hok : ∀ F ∈ Fs, ∀ e ∈ F.cs, e.2.path.length = F.depth ∧ e.2.j < 2 ^ F.depth) :
    (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ m)) = true := by
  have hd := fb_forestsOfX_depth Q sl wl embS embE cms π rd rdE rts Fs m hsl hwl h
  rw [List.all_eq_true]
  intro c hc
  unfold flatF at hc
  obtain ⟨F, hF, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  obtain ⟨hFm, hFe⟩ := hd F hF
  obtain ⟨hp, hj⟩ := hok F hF e he
  have hed := hFe e he
  simp only [Check.wellFormed, Bool.and_eq_true, decide_eq_true_eq]
  rw [hed]
  exact ⟨⟨hp, hj⟩, hFm⟩

end Generic

/-- **`hok` from the arm's path check** (`slotsFor_of_checks`'s `hpath`/`hok`, the (a) check
`PathOKA` on the file row's byte path `pb`): path length and leaf bound per check. -/
theorem wf_of_pathOK {I X : Type} {L : BatchProtocolWithLeafBody I X} (Fo : Forest 256 L)
    (cfg root : ByteArray) (lf : Check 256 L → ByteArray) (pb : Check 256 L → List ByteArray)
    (hpath : ∀ e ∈ Fo.cs, e.2.path = (pb e.2).map _root_.Run.bytesToDig)
    (hok : ∀ e ∈ Fo.cs,
      FlashVerify.Arm.Forest.PathOKA cfg root Fo.depth e.2.j (lf e.2) (pb e.2) = true) :
    ∀ e ∈ Fo.cs, e.2.path.length = Fo.depth ∧ e.2.j < 2 ^ Fo.depth := by
  intro e he
  have h := hok e he
  simp only [FlashVerify.Arm.Forest.PathOKA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, h2⟩, _⟩, h4⟩, _⟩ := h
  rw [hpath e he, List.length_map]
  exact ⟨h2, h4⟩

/-! ### The whole file's read lists: at most `nOpenW D` -/

section Whole
open OnBytes.Maker _root_.Run _root_.Run.PQ

theorem fb_risingOf_len (l : List ℕ) : (risingOf l).length ≤ l.length := by
  unfold risingOf
  rw [List.length_mergeSort]
  exact (List.dedup_sublist l).length_le

/-- The wants whose tree number lies in `[a, c)`. -/
def fb_win (a c : ℕ) (w : ℕ × ℕ) : Bool := decide (a ≤ w.1) && decide (w.1 < c)

theorem fb_win_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ ws : List (ℕ × ℕ), ws.countP (fb_win a b) + ws.countP (fb_win b c) = ws.countP (fb_win a c)
  | [] => rfl
  | w :: ws => by
    have ih := fb_win_split a b c hab hbc ws
    rw [List.countP_cons, List.countP_cons, List.countP_cons]
    split_ifs <;> simp only [fb_win, Bool.and_eq_true, decide_eq_true_eq] at * <;> omega

theorem fb_win_one (ws : List (ℕ × ℕ)) (t : ℕ) :
    (ws.filter fun w => w.1 == t).length = ws.countP (fb_win t (t + 1)) := by
  rw [← List.countP_eq_length_filter]
  apply List.countP_congr
  intro w _
  simp only [fb_win, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hh; omega
  · intro hh; omega

theorem fb_range_len (ws : List (ℕ × ℕ)) (b : ℕ) : ∀ n : ℕ,
    (((List.range n).map fun k => risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))).map
      List.length).sum ≤ ws.countP (fb_win b (b + n))
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := fb_range_len ws b n
    have h1 : (risingOf ((ws.filter fun w => w.1 == b + n).map (·.2))).length ≤
        ws.countP (fb_win (b + n) (b + n + 1)) := by
      refine le_trans (fb_risingOf_len _) (le_of_eq ?_)
      rw [List.length_map, fb_win_one]
    have h2 := fb_win_split b (b + n) (b + n + 1) (Nat.le_add_right _ _) (Nat.le_succ _) ws
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem fb_rdChain_len (sh : Bool) (ws : List (ℕ × ℕ)) : ∀ (b : ℕ) (ds : List RDT),
    FlashVerify.Arm.ForestBounds.fb_leavesLen (rdChain sh ws b ds) ≤
      ws.countP (fb_win b (b + (ds.map (·.trees.length)).sum))
  | _, [] => Nat.zero_le _
  | b, d :: ds => by
    have ih := fb_rdChain_len sh ws (b + d.trees.length) ds
    have hr := fb_range_len ws b d.trees.length
    have h2 := fb_win_split b (b + d.trees.length)
      (b + d.trees.length + (ds.map (·.trees.length)).sum) (Nat.le_add_right _ _)
      (Nat.le_add_right _ _) ws
    have hl : FlashVerify.Arm.ForestBounds.fb_leavesLen (rdChain sh ws b (d :: ds)) =
        (((List.range d.trees.length).map fun k =>
          risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))).map List.length).sum +
        FlashVerify.Arm.ForestBounds.fb_leavesLen (rdChain sh ws (b + d.trees.length) ds) := by
      cases sh
      · show FlashVerify.Arm.ForestBounds.fb_leavesLen
          (([], (List.range d.trees.length).map fun k =>
            risingOf ((ws.filter fun w => w.1 == b + k).map (·.2))) ::
            rdChain false ws (b + d.trees.length) ds) = _
        rw [fb_leavesLen_cons, List.map_nil, List.sum_nil, Nat.zero_add]
      · show FlashVerify.Arm.ForestBounds.fb_leavesLen
          (((List.range d.trees.length).map fun k =>
            risingOf ((ws.filter fun w => w.1 == b + k).map (·.2)), []) ::
            rdChain true ws (b + d.trees.length) ds) = _
        rw [fb_leavesLen_cons, List.map_nil, List.sum_nil, Nat.add_zero]
    have hs : b + ((d :: ds).map (·.trees.length)).sum =
        b + d.trees.length + (ds.map (·.trees.length)).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [hs]
    omega

theorem fb_wants_split : ∀ W : List Want, (leafWants W).length + (placeWants W).length = W.length
  | [] => rfl
  | .tree j x :: W => by
    have := fb_wants_split W
    simp only [leafWants, placeWants, List.length_cons]; omega
  | .table i x :: W => by
    have := fb_wants_split W
    simp only [leafWants, placeWants, List.length_cons]; omega

theorem fb_rdWhole_len (C : _root_.Run.PQ.CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (ρ : Rho (chainsOf C D tF tJ t3).sh) :
    FlashVerify.Arm.ForestBounds.fb_leavesLen (rdWhole C D tF tJ t3 ρ) ≤
      (leafWants (wantsAll C D tF tJ t3 ρ)).length := by
  have e : rdWhole C D tF tJ t3 ρ = ([], []) ::
      (rdChain false (leafWants (wantsAll C D tF tJ t3 ρ)) 0 D.ds₁ ++
        ([], []) :: (rdChain true (leafWants (wantsAll C D tF tJ t3 ρ)) D.t₁ D.ds₂ ++
          ([], []) :: rdChain false (leafWants (wantsAll C D tF tJ t3 ρ)) (D.t₁ + D.t₂) D.ds₃)) :=
    rfl
  rw [e]
  generalize leafWants (wantsAll C D tF tJ t3 ρ) = ws
  rw [fb_leavesLen_cons, fb_leavesLen_append, fb_leavesLen_cons, fb_leavesLen_append, fb_leavesLen_cons]
  simp only [List.map_nil, List.sum_nil]
  have h1 := fb_rdChain_len false ws 0 D.ds₁
  rw [Nat.zero_add] at h1
  have h1' : FlashVerify.Arm.ForestBounds.fb_leavesLen (rdChain false ws 0 D.ds₁) ≤
      ws.countP (fb_win 0 D.t₁) := h1
  have h2' : FlashVerify.Arm.ForestBounds.fb_leavesLen (rdChain true ws D.t₁ D.ds₂) ≤
      ws.countP (fb_win D.t₁ (D.t₁ + D.t₂)) := fb_rdChain_len true ws D.t₁ D.ds₂
  have h3 := fb_rdChain_len false ws (D.t₁ + D.t₂) D.ds₃
  have s1 := fb_win_split 0 D.t₁ (D.t₁ + D.t₂) (Nat.zero_le _) (Nat.le_add_right _ _) ws
  have s2 := fb_win_split 0 (D.t₁ + D.t₂) (D.t₁ + D.t₂ + (D.ds₃.map (·.trees.length)).sum)
    (Nat.zero_le _) (Nat.le_add_right _ _) ws
  have hl : ws.countP (fb_win 0 (D.t₁ + D.t₂ + (D.ds₃.map (·.trees.length)).sum)) ≤ ws.length :=
    List.countP_le_length
  omega

/-- **The read lists of a whole file hold at most `nOpenW D` entries** (`DrawnFitsT`, (c); at hash
blocks `drawnFitsT_ckP`). -/
theorem fb_whole_len (C : _root_.Run.PQ.CK) (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)
    (f₁ : DrawnFitsT C D.ds₁) (f₂ : DrawnFitsT C D.ds₂) (f₃ : DrawnFitsT C D.ds₃)
    (ρ : Rho (chainsOf C D tF tJ t3).sh) :
    FlashVerify.Arm.ForestBounds.fb_leavesLen (rdWhole C D tF tJ t3 ρ) +
      (rdEWhole C D tF tJ t3 ρ).length ≤ nOpenW D := by
  have hW : (wantsAll C D tF tJ t3 ρ).length ≤ nOpenW D := by
    show (wants₁ C D tF tJ t3 ρ ++ (wants₂ C D tF tJ t3 ρ ++ wants₃ C D tF tJ t3 ρ)).length ≤
      nOpenW D
    rw [List.length_append, List.length_append]
    exact Nat.add_le_add (wantsOf_len C D.a D.depth D.ds₁ f₁ _)
      (Nat.add_le_add (wantsOf_len C D.a D.depth D.ds₂ f₂ _)
        (wantsOf_len C D.a D.depth D.ds₃ f₃ _))
  have hE : (rdEWhole C D tF tJ t3 ρ).length ≤ (placeWants (wantsAll C D tF tJ t3 ρ)).length := by
    unfold rdEWhole
    exact le_trans (List.length_filterMap_le _ _) (fb_risingOf_len _)
  have hR := fb_rdWhole_len C D tF tJ t3 ρ
  have hS := fb_wants_split (wantsAll C D tF tJ t3 ρ)
  omega

/-- The lesser records of a whole file have no tree deeper than `maxDepthW D`. -/
theorem fb_lessWhole_depthLeL (C : _root_.Run.PQ.CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)
    (D : WholeD) {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3) :
    FlashVerify.Arm.ForestBounds.fb_DepthLeL (maxDepthW D) (chainsOf C D tF tJ t3).sh
      (lessWhole C K chal D tF tJ t3) := by
  rw [lessWhole_eq]
  exact FlashVerify.Arm.ForestBounds.fb_depthLeL_lessS _ _ _ _
    (TypedOracleCompiler.Joined.Wires.sh_depthLe (wiresOf C K chal D tF tJ t3)
      (wiresOf_depthLe C K chal D tF tJ t3))

/-- **h3n at a whole file**: no premise beyond `DrawnFitsT` (c) (outright at hash blocks). -/
theorem h3n_whole (C : _root_.Run.PQ.CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
    {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3) {Xi : Type}
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
    {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (f₁ : DrawnFitsT C D.ds₁) (f₂ : DrawnFitsT C D.ds₂) (f₃ : DrawnFitsT C D.ds₃)
    {embS embE cms π ρ rts} {Fs : List (Forest 256 L)}
    (h : forestsOfX (wholeDesc C D tF tJ t3 silent run).batch (lessWhole C K chal D tF tJ t3)
      (wlOne D.a) embS embE cms π (rdWhole C D tF tJ t3 ρ) (rdEWhole C D tF tJ t3 ρ) rts = some Fs) :
    (flatF Fs).length ≤ nOpenW D :=
  le_trans (FlashVerify.Arm.ForestBounds.fb_forestsOfX_len _ _ _ _ _ _ _ _ _ _ _ h)
    (fb_whole_len C D tF tJ t3 f₁ f₂ f₃ ρ)

/-- **h3w at a whole file**: from the construction and the plan's depths, plus the (a) path check
`hok` (`wf_of_pathOK`). -/
theorem h3w_whole (C : _root_.Run.PQ.CK) (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
    {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3) {Xi : Type}
    (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → _root_.Fmt.View → _root_.Fmt.View → _root_.Fmt.View → Bool)
    {I X : Type} {L : BatchProtocolWithLeafBody I X}
    {embS embE cms π ρ rts} {Fs : List (Forest 256 L)}
    (h : forestsOfX (wholeDesc C D tF tJ t3 silent run).batch (lessWhole C K chal D tF tJ t3)
      (wlOne D.a) embS embE cms π (rdWhole C D tF tJ t3 ρ) (rdEWhole C D tF tJ t3 ρ) rts = some Fs)
    (hok : ∀ F ∈ Fs, ∀ e ∈ F.cs, e.2.path.length = F.depth ∧ e.2.j < 2 ^ F.depth) :
    (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepthW D)) = true :=
  FlashVerify.Arm.ForestBounds.fb_forestsOfX_wf (wholeDesc C D tF tJ t3 silent run).batch
    (lessWhole C K chal D tF tJ t3) (wlOne D.a) _ _ _ _ _ _ _ _ (maxDepthW D)
    (fb_lessWhole_depthLeL C K chal D tF tJ t3) (le_max_left _ _) h hok

end Whole

end FlashVerify.Arm.ForestBounds

/-! ### At `armBAt_of_duties`'s instantiation (DutyTop.lean's notations) -/

namespace LPFD.Full
open VerifiableInference VerifiableInference.OnPublicFiles VerifiableInference.OnPublicFiles.SlotsBehindCutD
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (SOf)
open PV.EntryFive
open OnBytes.Maker.Page (Pd3)

section ForestBounds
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

/-- **h3n of `armBAt_of_duties`**, from h3 alone (no premise). -/
theorem armB_h3n (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe))
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs) :
    (flatF Fs).length ≤ nOpenW ((DPc).at frS.P.T.a) :=
  FlashVerify.Arm.ForestBounds.h3n_whole (ckP .two) Kb (chalP .two Kb) ((DPc).at frS.P.T.a)
    (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run
    (drawnFitsT_ckP .two _) (drawnFitsT_ckP .two _) (drawnFitsT_ckP .two _) (ρ := ρ) h3

/-- **h3w of `armBAt_of_duties`**, from h3 and the (a) path check `hok` (`wf_of_pathOK` turns the
arm's per-row `PathOKA` into it). -/
theorem armB_h3w (e : EntryIn) (x : XF) (πB : OneProtocolProof 256 (LVe).bat)
    (ρ : Rho (QW).loc.shape) (rts : RootsOfChain 256 (QW).loc.shape)
    (Fs : List (Forest 256 CVe))
    (h3 : forestsOfX QW SLW (wlOne frS.P.T.a) EmbS EmbE (e.cm :: e.cm :: codeA (v := frS.P.v) (s := 1) e.rcd.2) πB
      (RdW (x, e.rcd) ρ (effPlains (QW).loc.shape (QW).ann rts πB.plains)) (RdEW (x, e.rcd) ρ) rts
      = some Fs)
    (hok : ∀ F ∈ Fs, ∀ e ∈ F.cs, e.2.path.length = F.depth ∧ e.2.j < 2 ^ F.depth) :
    (flatF Fs).all (fun c => c.wellFormed && decide (c.depth ≤ maxDepthW ((DPc).at frS.P.T.a)))
      = true :=
  FlashVerify.Arm.ForestBounds.h3w_whole (ckP .two) Kb (chalP .two Kb) ((DPc).at frS.P.T.a)
    (front₀ G.z₀.2) (join₀ G.z₀.2) ByteArray.empty silP Fd.run (ρ := ρ) h3 hok

end ForestBounds
end LPFD.Full
