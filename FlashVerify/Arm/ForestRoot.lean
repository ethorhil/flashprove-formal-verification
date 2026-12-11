import FlashVerify.Arm.TreeLift
import OnBytes.Maker.ListedWholeLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: the root and depth of an own forest (W-HCHK-4b, 13 Nov)

`forestsBX_whole` (TreeLift.lean) ties every own check of h3's forests to the file's position of
the tree want `.tree n e.2.j`, and records `e.2.root = F.treeRoot 0`, `e.2.depth = F.depth`. It
does not say WHERE the forest's root and depth came from. Here: from the same file tree `n`.

* `rootW C D tF tJ t3 rts n`: **the chain root of file tree `n`**, read from the chain's roots
  `rts` (h1's `chainBX` value) as `ownPosOf` reads positions: past the silent front round, tree `n`
  of stretch 1 (`D.ds₁`, local rounds: the slot component's roots `rt.2`), of stretch 2 (`D.ds₂`,
  shared rounds: the shared component's roots `rt.1`) or of stretch 3 (`D.ds₃`, local), each
  stretch walked round by round by tree count (`rootT`).
* `forestsBX_root`: `forestsBX_whole` with, for the SAME file tree number `n`,
  `D.depth n = some F.depth` (the depth of file tree `n` is that tree's `a`, `WholeD.depth`) and
  `rootW … rts n = some (F.treeRoot 0)`.

How: `OwnAt` is `OwnPosAt` that also records the component's depth and root at the round-local tree
index `k` (`forestsBX_at`, from `checksTreesL_at`); `ownAt_skip` / `ownAt_app` / `ownAt_place` /
`ownAt_lessWhole` lift `k` to the file's number as TreeLift does, carrying depth and root along.

Premises: none beyond the forest build `forestsBX … = some A` itself (h3's own part). Each theorem
is an implication between upstream definitions; the wire's shape enters through `WireS`, discharged
at the stored plan (`wireS_lessLo`, `wireS_lessSh`). That `rootW … rts n` is the arm's
`roots'[n]?` is the chain replay's business (h1, class (b)), not done here.
-/

namespace FlashVerify.Arm.ForestRoot
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open OnBytes.Maker _root_.Run _root_.Run.PQ
open FlashVerify.Arm.ForestOwn FlashVerify.Arm.TreeLift

/-! ### Generic: a component map with its depth and root at a tree -/

section Generic
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- `pa` is the position map of one component (`posAt0` or `posAtJ`) of one round of the wire, and
that component's depth list and root list (from `rts`) give depth `d` and root `rt` at tree `k`. -/
def OwnAt : (s : Shape) → WireSL lam K s → RootsOfChain lam s → (ℕ → ℕ → Option (OPos s)) →
    ℕ → ℕ → Dig lam → Prop
  | [], _, _, _, _, _, _ => False
  | _ :: s, (w, W), (rr, R), pa, k, d, rt =>
      (pa = (fun k j => (w.posAt0 k j).map Sum.inl) ∧ w.depth0[k]? = some d ∧
        (rr.1.getD [])[k]? = some rt) ∨
      (pa = (fun k j => (w.posAtJ k j).map Sum.inl) ∧ w.depthJ[k]? = some d ∧
        (rr.2.getD [])[k]? = some rt) ∨
      ∃ pa', OwnAt s W R pa' k d rt ∧ pa = (fun k j => (pa' k j).map Sum.inr)

/-- `checksTreesL` from tree `k`: every tree's (depth, root, checks) sits at an index `i` of the
depth and root lists, and its checks are made at the position map of tree `k + i`. -/
theorem checksTreesL_at {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (cs : List (Dig lam)) (jss : List (List ℕ)) a,
      checksTreesL posAt emb f k ds cs jss = some a → ∀ z ∈ a, ∃ i, ds[i]? = some z.1 ∧
        cs[i]? = some z.2.1 ∧ ∀ c ∈ z.2.2, CheckAt emb f z.2.1 z.1 (posAt (k + i)) c
  | k, d :: ds, c :: cs, jss, a, h, z, hz => by
    unfold checksTreesL at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨0, by simp, by simp, fun x hx => checksCompL_fromAt (posAt k) d emb c f _ _ ha x hx⟩
      · obtain ⟨i, h1, h2, h3⟩ := checksTreesL_at posAt emb f (k + 1) ds cs jss.tail b' hb z hz
        refine ⟨i + 1, by simpa using h1, by simpa using h2, fun x hx => ?_⟩
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact h3 x hx
    · cases h
  | _, [], _, _, a, h, z, hz => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz
  | _, _ :: _, [], _, a, h, z, hz => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz

/-- **Every own check, with the origin of its forest's depth and root.** Every check of every
forest of `forestsBX` has tree number `0` and is made (`CheckAt`) at the position map `pa` of one
component of one round at tree `k`, where that component's depth list and root list give the
forest's depth `F.depth` and root `F.treeRoot 0` at the same `k` (`OwnAt`). -/
theorem forestsBX_at :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves) (A : List (Forest lam L)), forestsBX s sl emb rts f rd = some A →
      ∀ F ∈ A, ∀ e ∈ F.cs, e.1 = 0 ∧ ∃ pa k, OwnAt s sl rts pa k F.depth (F.treeRoot 0) ∧
        CheckAt emb f (F.treeRoot 0) F.depth (pa k) e.2
  | [], _, _, _, _, _, A, h, F, hF, _, _ => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; cases hF
  | _ :: s, (w, W), emb, (rt, rts), f, rd, A, h, F, hF, e, he => by
    unfold forestsBX at h
    split at h
    · rename_i a b c ha hb hc
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_append.1 hF with hF | hF
      · obtain ⟨h0, i, h1, h2, x, op, h3, h4, h5, h6, h7, h8⟩ := forestsT_fromAt
          (fun d rt' c => ∃ i, w.depth0[i]? = some d ∧ (rt.1.getD [])[i]? = some rt' ∧
            CheckAt (fun p => emb (.inl p)) (fun p => f (.inl p)) rt' d (w.posAt0 i) c) _ a
          (fun z hz c hc => by
            obtain ⟨i, e1, e2, e3⟩ :=
              checksTreesL_at _ _ _ 0 w.depth0 (rt.1.getD []) _ a ha z hz
            exact ⟨i, e1, e2, by simpa only [Nat.zero_add] using e3 c hc⟩) F hF e he
        exact ⟨h0, fun k j => (w.posAt0 k j).map Sum.inl, i, Or.inl ⟨rfl, h1, h2⟩,
          .inl x, op, by simp only [h3, Option.map_some], h4, h5, h6, h7, h8⟩
      rcases List.mem_append.1 hF with hF | hF
      · obtain ⟨h0, i, h1, h2, x, op, h3, h4, h5, h6, h7, h8⟩ := forestsT_fromAt
          (fun d rt' c => ∃ i, w.depthJ[i]? = some d ∧ (rt.2.getD [])[i]? = some rt' ∧
            CheckAt (fun p => emb (.inl p)) (fun p => f (.inl p)) rt' d (w.posAtJ i) c) _ b
          (fun z hz c hc => by
            obtain ⟨i, e1, e2, e3⟩ :=
              checksTreesL_at _ _ _ 0 w.depthJ (rt.2.getD []) _ b hb z hz
            exact ⟨i, e1, e2, by simpa only [Nat.zero_add] using e3 c hc⟩) F hF e he
        exact ⟨h0, fun k j => (w.posAtJ k j).map Sum.inl, i, Or.inr (Or.inl ⟨rfl, h1, h2⟩),
          .inl x, op, by simp only [h3, Option.map_some], h4, h5, h6, h7, h8⟩
      · obtain ⟨h0, pa, k, hown, x, op, h3, h4, h5, h6, h7, h8⟩ :=
          forestsBX_at s W (fun p => emb (.inr p)) rts (fun p => f (.inr p)) rd.tail c hc F hF e he
        exact ⟨h0, fun k j => (pa k j).map Sum.inr, k, Or.inr (Or.inr ⟨pa, hown, rfl⟩), .inr x, op,
          by simp only [h3, Option.map_some] <;> rfl, h4, h5, h6, h7, h8⟩
    · cases h

/-- The roots of the rounds after the first. -/
def rtTail {r : Round} {s : Shape} : RootsOfChain lam (r :: s) → RootsOfChain lam s
  | (_, R) => R

/-- The roots of the rounds of `s`, of the chain's roots over `s ++ u`. -/
def rtFst : (s u : Shape) → RootsOfChain lam (s ++ u) → RootsOfChain lam s
  | [], _, _ => ()
  | _ :: s, u, (c, R) => (c, rtFst s u R)

/-- The roots of the rounds of `u`, of the chain's roots over `s ++ u`. -/
def rtSnd : (s u : Shape) → RootsOfChain lam (s ++ u) → RootsOfChain lam u
  | [], _, R => R
  | _ :: s, u, (_, R) => rtSnd s u R

/-- **A round without trees passes the map on.** If both depth lists of the first round are empty,
an `OwnAt` of `r :: s` is one of `s` behind `.inr`. -/
theorem ownAt_skip (r : Round) (s : Shape) (w : WireRL lam K r) (W : WireSL lam K s)
    (R : RootsOfChain lam (r :: s)) (pa : ℕ → ℕ → Option (OPos (r :: s))) (k d : ℕ)
    (rt : Dig lam) (h : OwnAt (r :: s) (w, W) R pa k d rt) (h0 : w.depth0 = [])
    (hJ : w.depthJ = []) :
    ∃ pa' : ℕ → ℕ → Option (OPos s), OwnAt s W (rtTail R) pa' k d rt ∧
      ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = Sum.inr q := by
  obtain ⟨rr, R⟩ := R
  rcases h with ⟨-, hd, -⟩ | ⟨-, hd, -⟩ | ⟨pa', hpa', hp⟩
  · rw [h0] at hd; simp at hd
  · rw [hJ] at hd; simp at hd
  · refine ⟨pa', hpa', fun k j Q hQ => ?_⟩
    subst hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hQ
    exact ⟨q, hq, rfl⟩

/-- **Records behind each other.** An `OwnAt` of `s ++ u` over `WireSL.app V W` is one of `s`
(roots `rtFst`) behind `OPos.left`, or one of `u` (roots `rtSnd`) behind `OPos.right`. -/
theorem ownAt_app : ∀ (s u : Shape) (V : WireSL lam K s) (W : WireSL lam K u)
    (R : RootsOfChain lam (s ++ u)) (pa : ℕ → ℕ → Option (OPos (s ++ u))) (k d : ℕ)
    (rt : Dig lam), OwnAt (s ++ u) (WireSL.app V W) R pa k d rt →
    (∃ pa' : ℕ → ℕ → Option (OPos s), OwnAt s V (rtFst s u R) pa' k d rt ∧
        ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = OPos.left (t := u) q) ∨
      (∃ pa' : ℕ → ℕ → Option (OPos u), OwnAt u W (rtSnd s u R) pa' k d rt ∧
        ∀ k j Q, pa k j = some Q → ∃ q, pa' k j = some q ∧ Q = OPos.right (s := s) q)
  | [], _, _, _, _, pa, _, _, _, h => Or.inr ⟨pa, h, fun _ _ Q hQ => ⟨Q, hQ, rfl⟩⟩
  | _ :: s, u, (v, V), W, (c, R), pa, k, d, rt, h => by
    rcases h with ⟨hp, hd, hr⟩ | ⟨hp, hd, hr⟩ | ⟨pa', hpa', hp⟩
    · refine Or.inl ⟨fun k j => (v.posAt0 k j).map Sum.inl, Or.inl ⟨rfl, hd, hr⟩,
        fun k j Q hQ => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hQ
      exact ⟨Sum.inl p, by simp [hvp], rfl⟩
    · refine Or.inl ⟨fun k j => (v.posAtJ k j).map Sum.inl, Or.inr (Or.inl ⟨rfl, hd, hr⟩),
        fun k j Q hQ => ?_⟩
      subst hp
      obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hQ
      exact ⟨Sum.inl p, by simp [hvp], rfl⟩
    · rcases ownAt_app s u V W R pa' k d rt hpa' with ⟨pb, hpb, hl⟩ | ⟨pb, hpb, hr⟩
      · refine Or.inl ⟨fun k j => (pb k j).map Sum.inr, Or.inr (Or.inr ⟨pb, hpb, rfl⟩),
          fun k j Q hQ => ?_⟩
        subst hp
        obtain ⟨Q', hQ', rfl⟩ := Option.map_eq_some_iff.1 hQ
        obtain ⟨q, hq, rfl⟩ := hl k j Q' hQ'
        exact ⟨Sum.inr q, by simp [hq], rfl⟩
      · refine Or.inr ⟨pb, hpb, fun k j Q hQ => ?_⟩
        subst hp
        obtain ⟨Q', hQ', rfl⟩ := Option.map_eq_some_iff.1 hQ
        obtain ⟨q, hq, rfl⟩ := hr k j Q' hQ'
        exact ⟨q, hq, rfl⟩

end Generic

/-! ### A stretch: round `r`, tree `k` has the stretch's depth and root at `offT ds r + k` -/

section Stretch
variable (C : CK)

/-- The component whose roots a stretch's rounds use: `true` the slot's (`rt.2`, local rounds),
`false` the shared one (`rt.1`, shared rounds). -/
def selB (b : Bool) (rr : Option (List (Dig 256)) × Option (List (Dig 256))) : List (Dig 256) :=
  cond b (rr.2.getD []) (rr.1.getD [])

/-- **The root of the stretch's tree `n`** from the chain's roots over the stretch: walk the
rounds by their tree counts, then take the round's component roots (`selB b`) at the remainder. -/
def rootT (b : Bool) : (ds : List RDT) → RootsOfChain 256 (uLT C ds) → ℕ → Option (Dig 256)
  | [], _, _ => none
  | d :: ds, (rr, R), n =>
      if n < d.trees.length then (selB b rr)[n]? else rootT b ds R (n - d.trees.length)

/-- Every round of the stretch's records sends its trees in component `b` (`true`: `posAtJ`,
`depthJ`; `false`: `posAt0`, `depth0`), numbered as `treeIn`/`leafIn` do, with the trees' depths,
and nothing in the other component. (c) at the stored plan, by `wireS_lessLo` / `wireS_lessSh`; a
named hypothesis at an abstract one. -/
def WireS {K : ℕ} (b : Bool) : (ds : List RDT) → WireSL 256 K (uLT C ds) → Prop
  | [], _ => True
  | d :: ds, (w, W) =>
      ((b = true → PosAtOK d w.posAtJ ∧ w.depthJ = d.trees.map (·.a) ∧ w.depth0 = []) ∧
        (b = false → PosAtOK d w.posAt0 ∧ w.depth0 = d.trees.map (·.a) ∧ w.depthJ = [])) ∧
      WireS b ds W

section Stored
variable (K : ℕ) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k)

/-- **`WireS` at the stored plan, local stretches** (`lessLo`: trees in `posAtJ`/`depthJ`). -/
theorem wireS_lessLo : ∀ ds : List RDT, WireS C true ds (lessLo C K chal ds)
  | [] => trivial
  | d :: ds => And.intro (And.intro (fun _ => ⟨posAtOK_posAtT d, rfl, rfl⟩)
      (fun h => by cases h)) (wireS_lessLo ds)

/-- **`WireS` at the stored plan, shared stretches** (`lessSh`: trees in `posAt0`/`depth0`). -/
theorem wireS_lessSh : ∀ ds : List RDT, WireS C false ds (lessSh C K chal ds)
  | [] => trivial
  | d :: ds => And.intro (And.intro (fun h => by cases h)
      (fun _ => ⟨posAtOK_posAtT d, rfl, rfl⟩)) (wireS_lessSh ds)

end Stored

/-- A stretch tree with a depth is one of the stretch's trees: its number is below the count. -/
theorem treeShT_lt {ds : List RDT} {n d : ℕ} (h : (treeShT ds n).map (·.a) = some d) :
    n < (ds.map (·.trees.length)).sum := by
  -- `treeShT_flat` does not exist; upstream states this directly.
  obtain ⟨sh, hsh, -⟩ := Option.map_eq_some_iff.1 h
  exact OnBytes.Maker.leavesOK_treeShT_lt ds n sh hsh

/-- **The lift within a stretch, with depth and root.** An `OwnAt` of the stretch's records at
tree `k` is that of one round `r`: every position it gives at (tree `k'`, leaf `j`) has the stretch
place `(offT ds r + k', j)`, and the stretch's tree `offT ds r + k` has depth `d` and root `rt`. -/
theorem ownAt_place {K : ℕ} (b : Bool) : ∀ (ds : List RDT) (W : WireSL 256 K (uLT C ds))
    (R : RootsOfChain 256 (uLT C ds)) (pa : ℕ → ℕ → Option (OPos (uLT C ds))) (k d : ℕ)
    (rt : Dig 256), WireS C b ds W → OwnAt (uLT C ds) W R pa k d rt →
    ∃ r, (∀ k' j q, pa k' j = some q → placeT' C ds q = (offT ds r + k', j)) ∧
      (treeShT ds (offT ds r + k)).map (·.a) = some d ∧ rootT C b ds R (offT ds r + k) = some rt
  | [], _, _, _, _, _, _, _, h => False.elim h
  | dd :: ds, (w, W), (rr, R), pa, k, d, rt, hS, h => by
    obtain ⟨⟨hwT, hwF⟩, hW⟩ := hS
    -- the round's own tree: `hP` numbers its positions, `hdep` its depth, `hrt` its root
    have own : ∀ pa0 : ℕ → ℕ → Option (OnBytes.Maker.PosT dd.trees), PosAtOK dd pa0 →
        pa = (fun k j => (pa0 k j).map Sum.inl) → (dd.trees.map (·.a))[k]? = some d →
        (selB b rr)[k]? = some rt →
        ∃ r, (∀ k' j q, pa k' j = some q → placeT' C (dd :: ds) q =
            (offT (dd :: ds) r + k', j)) ∧
          (treeShT (dd :: ds) (offT (dd :: ds) r + k)).map (·.a) = some d ∧
          rootT C b (dd :: ds) (rr, R) (offT (dd :: ds) r + k) = some rt := by
      intro pa0 hP hp hd hr
      rw [List.getElem?_map] at hd
      obtain ⟨sh, hsh, -⟩ := Option.map_eq_some_iff.1 hd
      have hk : k < dd.trees.length := (List.getElem?_eq_some_iff.1 hsh).1
      refine ⟨0, fun k' j q hq => ?_, ?_, ?_⟩
      · subst hp
        obtain ⟨p, hvp, rfl⟩ := Option.map_eq_some_iff.1 hq
        obtain ⟨e1, e2⟩ := hP k' j p hvp
        show (OnBytes.Maker.treeIn dd.trees p, OnBytes.Maker.leafIn dd.trees p) = (0 + k', j)
        rw [e1, e2, Nat.zero_add]
      · show (treeShT (dd :: ds) (0 + k)).map (·.a) = some d
        rw [Nat.zero_add, treeShT_cons, if_pos hk]
        exact hd
      · show rootT C b (dd :: ds) (rr, R) (0 + k) = some rt
        rw [Nat.zero_add]
        simp only [rootT, if_pos hk]
        exact hr
    rcases h with ⟨hp, hd, hr⟩ | ⟨hp, hd, hr⟩ | ⟨pa', hpa', hp⟩
    · cases b
      · obtain ⟨hP, hd0, -⟩ := hwF rfl
        rw [hd0] at hd
        exact own _ hP hp hd hr
      · obtain ⟨-, -, hd0⟩ := hwT rfl
        rw [hd0] at hd
        simp at hd
    · cases b
      · obtain ⟨-, -, hdJ⟩ := hwF rfl
        rw [hdJ] at hd
        simp at hd
      · obtain ⟨hP, hdJ, -⟩ := hwT rfl
        rw [hdJ] at hd
        exact own _ hP hp hd hr
    · obtain ⟨r, hpl, hdep, hrt⟩ := ownAt_place b ds W R pa' k d rt hW hpa'
      refine ⟨r + 1, fun k' j q hq => ?_, ?_, ?_⟩
      · subst hp
        obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.1 hq
        have e := hpl k' j q' hq'
        have e1 : OnBytes.Maker.treeAt C ds q' = offT ds r + k' := congrArg Prod.fst e
        have e2 : OnBytes.Maker.leafAt C ds q' = j := congrArg Prod.snd e
        show (dd.trees.length + OnBytes.Maker.treeAt C ds q', OnBytes.Maker.leafAt C ds q') =
          (dd.trees.length + offT ds r + k', j)
        rw [e1, e2, Nat.add_assoc]
      · show (treeShT (dd :: ds) (dd.trees.length + offT ds r + k)).map (·.a) = some d
        rw [treeShT_cons, if_neg (by omega),
          show dd.trees.length + offT ds r + k - dd.trees.length = offT ds r + k by omega]
        exact hdep
      · show rootT C b (dd :: ds) (rr, R) (dd.trees.length + offT ds r + k) = some rt
        simp only [rootT]
        rw [if_neg (by omega),
          show dd.trees.length + offT ds r + k - dd.trees.length = offT ds r + k by omega]
        exact hrt

end Stretch

/-! ### The file -/

section Whole
variable {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
  {TF TJ T3 : Type} (tF : TF) (tJ : TJ) (t3 : T3)

/-- **The chain root of file tree `n`**, from the chain's roots `rts` over the file's rounds (h1's
`chainBX` value): as `ownPosOf` numbers trees, tree `n` of stretch 1 (local, slot roots), of
stretch 2 (`n - D.t₁`, shared, shared roots) or of stretch 3 (`n - D.t₁ - D.t₂`, local). -/
def rootW (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh) (n : ℕ) : Option (Dig 256) :=
  if n < D.t₁ then
    rootT C true D.ds₁ (rtFst (chainsOf C D tF tJ t3).s₁ (chainsOf C D tF tJ t3).shJ
      (rtTail (r := (chainsOf C D tF tJ t3).rF)
        (s := (chainsOf C D tF tJ t3).s₁ ++ (chainsOf C D tF tJ t3).shJ) rts)) n
  else if n - D.t₁ < D.t₂ then
    rootT C false D.ds₂ (rtFst (chainsOf C D tF tJ t3).s₂ (chainsOf C D tF tJ t3).sh₃
      (rtTail (r := (chainsOf C D tF tJ t3).rJ)
        (s := (chainsOf C D tF tJ t3).s₂ ++ (chainsOf C D tF tJ t3).sh₃)
        (rtSnd (chainsOf C D tF tJ t3).s₁ (chainsOf C D tF tJ t3).shJ
          (rtTail (r := (chainsOf C D tF tJ t3).rF)
            (s := (chainsOf C D tF tJ t3).s₁ ++ (chainsOf C D tF tJ t3).shJ) rts)))) (n - D.t₁)
  else
    rootT C true D.ds₃ (rtTail (r := (chainsOf C D tF tJ t3).r3) (s := (chainsOf C D tF tJ t3).s₃)
      (rtSnd (chainsOf C D tF tJ t3).s₂ (chainsOf C D tF tJ t3).sh₃
        (rtTail (r := (chainsOf C D tF tJ t3).rJ)
          (s := (chainsOf C D tF tJ t3).s₂ ++ (chainsOf C D tF tJ t3).sh₃)
          (rtSnd (chainsOf C D tF tJ t3).s₁ (chainsOf C D tF tJ t3).shJ
            (rtTail (r := (chainsOf C D tF tJ t3).rF)
              (s := (chainsOf C D tF tJ t3).s₁ ++ (chainsOf C D tF tJ t3).shJ) rts)))))
      (n - D.t₁ - D.t₂)

/-- **The tree-number lift over the whole file, with depth and root.** An `OwnAt` of `lessWhole`
at round-local tree `k` has an offset `n₀` such that every position it gives at (tree `k'`, leaf
`j`) is the file's own position of `.tree (n₀ + k') j`, and file tree `n₀ + k` has depth `d`
(`WholeD.depth`) and chain root `rt` (`rootW`). -/
theorem ownAt_lessWhole (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh)
    (pa : ℕ → ℕ → Option (OPos (chainsOf C D tF tJ t3).sh)) (k d : ℕ) (rt : Dig 256)
    (h : OwnAt (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) rts pa k d rt) :
    ∃ n₀ : ℕ, (∀ k' j Q, pa k' j = some Q →
        ownPosOf C D tF tJ t3 (.tree (n₀ + k') j) = some Q) ∧
      D.depth (n₀ + k) = some d ∧ rootW C D tF tJ t3 rts (n₀ + k) = some rt := by
  obtain ⟨pa₁, hpa₁, hs₁⟩ := ownAt_skip (chainsOf C D tF tJ t3).rF
      ((chainsOf C D tF tJ t3).s₁ ++ (chainsOf C D tF tJ t3).shJ) (lessSilent (K + 1) TF tF)
      (WireSL.app (lessLo C K chal D.ds₁) (lessJ C K chal D tF tJ t3)) rts pa k d rt h rfl rfl
  rcases ownAt_app _ _ (lessLo C K chal D.ds₁) (lessJ C K chal D tF tJ t3) _ pa₁ k d rt hpa₁ with
    ⟨pb, hpb, hl⟩ | ⟨pc, hpc, hr⟩
  · -- stretch 1, base 0
    obtain ⟨r, hpl, hdep, hrt⟩ := ownAt_place C true D.ds₁ (lessLo C K chal D.ds₁) _ pb k d rt
      (wireS_lessLo C K chal D.ds₁) hpb
    have hlt : offT D.ds₁ r + k < D.t₁ := treeShT_lt hdep
    refine ⟨offT D.ds₁ r, fun k' j Q hQ => ?_, ?_, ?_⟩
    · obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k' j Q hQ
      obtain ⟨q, hq, rfl⟩ := hl k' j Q₁ hQ₁
      have e := hpl k' j q hq
      have e1 : OnBytes.Maker.treeAt C D.ds₁ q = offT D.ds₁ r + k' := congrArg Prod.fst e
      have e2 : OnBytes.Maker.leafAt C D.ds₁ q = j := congrArg Prod.snd e
      exact (ownPos₁ C D tF tJ t3 (offT D.ds₁ r + k') j q).2 ⟨e1.symm, e2.symm⟩
    · unfold WholeD.depth
      rw [if_pos hlt]
      exact hdep
    · unfold rootW
      rw [if_pos hlt]
      exact hrt
  obtain ⟨pd, hpd, hs₂⟩ := ownAt_skip (chainsOf C D tF tJ t3).rJ
      ((chainsOf C D tF tJ t3).s₂ ++ (chainsOf C D tF tJ t3).sh₃) (lessSilent (K + 1) TJ tJ)
      (WireSL.app (lessSh C K chal D.ds₂) (less₃ C K chal D tF tJ t3)) _ pc k d rt hpc rfl rfl
  rcases ownAt_app _ _ (lessSh C K chal D.ds₂) (less₃ C K chal D tF tJ t3) _ pd k d rt hpd with
    ⟨pe, hpe, hl₂⟩ | ⟨pf, hpf, hr₂⟩
  · -- stretch 2, base D.t₁
    obtain ⟨r, hpl, hdep, hrt⟩ := ownAt_place C false D.ds₂ (lessSh C K chal D.ds₂) _ pe k d rt
      (wireS_lessSh C K chal D.ds₂) hpe
    have hlt : offT D.ds₂ r + k < D.t₂ := treeShT_lt hdep
    refine ⟨D.t₁ + offT D.ds₂ r, fun k' j Q hQ => ?_, ?_, ?_⟩
    · obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k' j Q hQ
      obtain ⟨Q₂, hQ₂, rfl⟩ := hr k' j Q₁ hQ₁
      obtain ⟨Q₃, hQ₃, rfl⟩ := hs₂ k' j Q₂ hQ₂
      obtain ⟨q, hq, rfl⟩ := hl₂ k' j Q₃ hQ₃
      have e := hpl k' j q hq
      have e1 : OnBytes.Maker.treeAt C D.ds₂ q = offT D.ds₂ r + k' := congrArg Prod.fst e
      have e2 : OnBytes.Maker.leafAt C D.ds₂ q = j := congrArg Prod.snd e
      exact (ownPos₂ C D tF tJ t3 (D.t₁ + offT D.ds₂ r + k') j q).2 ⟨by omega, e2.symm⟩
    · unfold WholeD.depth
      rw [if_neg (show ¬ (D.t₁ + offT D.ds₂ r + k < D.t₁) by omega),
        show D.t₁ + offT D.ds₂ r + k - D.t₁ = offT D.ds₂ r + k by omega, if_pos hlt]
      exact hdep
    · unfold rootW
      rw [if_neg (show ¬ (D.t₁ + offT D.ds₂ r + k < D.t₁) by omega),
        show D.t₁ + offT D.ds₂ r + k - D.t₁ = offT D.ds₂ r + k by omega, if_pos hlt]
      exact hrt
  obtain ⟨pg, hpg, hs₃⟩ := ownAt_skip (chainsOf C D tF tJ t3).r3 (chainsOf C D tF tJ t3).s₃
      (lessSilent (K + 1) T3 t3) (lessLo C K chal D.ds₃) _ pf k d rt hpf rfl rfl
  -- stretch 3, base D.t₁ + D.t₂
  obtain ⟨r, hpl, hdep, hrt⟩ := ownAt_place C true D.ds₃ (lessLo C K chal D.ds₃) _ pg k d rt
    (wireS_lessLo C K chal D.ds₃) hpg
  refine ⟨D.t₁ + D.t₂ + offT D.ds₃ r, fun k' j Q hQ => ?_, ?_, ?_⟩
  · obtain ⟨Q₁, hQ₁, rfl⟩ := hs₁ k' j Q hQ
    obtain ⟨Q₂, hQ₂, rfl⟩ := hr k' j Q₁ hQ₁
    obtain ⟨Q₃, hQ₃, rfl⟩ := hs₂ k' j Q₂ hQ₂
    obtain ⟨Q₄, hQ₄, rfl⟩ := hr₂ k' j Q₃ hQ₃
    obtain ⟨q, hq, rfl⟩ := hs₃ k' j Q₄ hQ₄
    have e := hpl k' j q hq
    have e1 : OnBytes.Maker.treeAt C D.ds₃ q = offT D.ds₃ r + k' := congrArg Prod.fst e
    have e2 : OnBytes.Maker.leafAt C D.ds₃ q = j := congrArg Prod.snd e
    exact (ownPos₃ C D tF tJ t3 (D.t₁ + D.t₂ + offT D.ds₃ r + k') j q).2 ⟨by omega, e2.symm⟩
  · unfold WholeD.depth
    rw [if_neg (show ¬ (D.t₁ + D.t₂ + offT D.ds₃ r + k < D.t₁) by omega),
      if_neg (show ¬ (D.t₁ + D.t₂ + offT D.ds₃ r + k - D.t₁ < D.t₂) by omega),
      show D.t₁ + D.t₂ + offT D.ds₃ r + k - D.t₁ - D.t₂ = offT D.ds₃ r + k by omega]
    exact hdep
  · unfold rootW
    rw [if_neg (show ¬ (D.t₁ + D.t₂ + offT D.ds₃ r + k < D.t₁) by omega),
      if_neg (show ¬ (D.t₁ + D.t₂ + offT D.ds₃ r + k - D.t₁ < D.t₂) by omega),
      show D.t₁ + D.t₂ + offT D.ds₃ r + k - D.t₁ - D.t₂ = offT D.ds₃ r + k by omega]
    exact hrt

/-- **Every own check of the whole file's forests, at its file tree, with that tree's root and
depth.** `forestsBX_whole`, and for the SAME file tree number `n`: the forest's depth is file tree
`n`'s `a` (`D.depth n = some F.depth`) and its root is the chain root of file tree `n`
(`rootW … rts n = some (F.treeRoot 0)`). -/
theorem forestsBX_root {I X : Type} {L : BatchProtocolWithLeafBody I X}
    (emb : (p : OPos (chainsOf C D tF tJ t3).sh) → OSym (chainsOf C D tF tJ t3).sh p → Body L)
    (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh)
    (f : (p : OPos (chainsOf C D tF tJ t3).sh) →
      Option (Opening 256 (OSym (chainsOf C D tF tJ t3).sh p)))
    (rd : Leaves) (A : List (Forest 256 L))
    (h : forestsBX (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) emb rts f rd =
      some A) :
    ∀ F ∈ A, ∀ e ∈ F.cs, e.1 = 0 ∧ ∃ (n : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
      (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q)),
      ownPosOf C D tF tJ t3 (.tree n e.2.j) = some Q ∧ f Q = some op ∧ e.2.path = op.path ∧
        e.2.inp = ⟨emb Q op.sym, op.salt⟩ ∧ e.2.root = F.treeRoot 0 ∧ e.2.depth = F.depth ∧
        D.depth n = some F.depth ∧ rootW C D tF tJ t3 rts n = some (F.treeRoot 0) := by
  intro F hF e he
  obtain ⟨h0, pa, k, hown, q, op, h1, h2, h3, h4, h5, h6⟩ :=
    forestsBX_at _ (lessWhole C K chal D tF tJ t3) emb rts f rd A h F hF e he
  obtain ⟨n₀, hn, hdep, hrt⟩ := ownAt_lessWhole C chal D tF tJ t3 rts pa k _ _ hown
  exact ⟨h0, n₀ + k, q, op, hn k e.2.j q h1, h2, h3, h4, h5, h6, hdep, hrt⟩

end Whole

end FlashVerify.Arm.ForestRoot
