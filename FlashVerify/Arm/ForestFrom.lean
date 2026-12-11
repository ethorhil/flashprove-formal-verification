import FlashVerify.Arm.ForestOwn

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties: which leaf, which tree (richer `FromOpen`, own and stored)

`ForestOwn.FromOpen` records only the path and leaf input of the opening a check was made from.
Here every check also records its tree number (`0`), its leaf number `j` (the read position's value
under the wire's `posAt`), and the root and depth of the forest it hangs under. Both are generic
over the protocol (no arm instance, no hashing).

* Own: `FromOpenAt`, `forestsBX_fromAt` (from `checksCompL`/`checksTreesL`/`forestsT`).
* Stored: `checksExtL_from`, `forestExtL_from` (and `forestExtL_from_tree0` for tree-0 wires,
  `wlOne`).

Not recorded for own checks: which entry of the read list `rd` the leaf number came from.
-/

namespace FlashVerify.Arm.ForestOwn
open FlashVerify.Merkle FlashVerify.Merkle.GridRowT Octopus
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

section
variable {I X : Type} {lam K : ℕ} {L : BatchProtocolWithLeafBody I X}

/-- A check at root `rt`, depth `d`, made from the opening `op` at position `q`, where `posAt1`
(one tree's position map) sends the check's leaf number `j` to `q`. -/
def CheckAt {Pos : Type} {Sym : Pos → Type} (emb : (p : Pos) → Sym p → Body L)
    (f : (p : Pos) → Option (Opening lam (Sym p))) (rt : Dig lam) (d : ℕ)
    (posAt1 : ℕ → Option Pos) (c : Check lam L) : Prop :=
  ∃ q op, posAt1 c.j = some q ∧ f q = some op ∧ c.path = op.path ∧
    c.inp = ⟨emb q op.sym, op.salt⟩ ∧ c.root = rt ∧ c.depth = d

/-- **The richer `FromOpen`** for an own check `e` of a forest with root `rt` and depth `d`:
tree number `0`, and for some tree `k` of the round, `posAt k e.2.j = some q`, `f q = some op`,
the path and leaf input of `op`, root `rt`, depth `d`. -/
def FromOpenAt {Pos : Type} {Sym : Pos → Type} (emb : (p : Pos) → Sym p → Body L)
    (f : (p : Pos) → Option (Opening lam (Sym p))) (rt : Dig lam) (d : ℕ)
    (posAt : ℕ → ℕ → Option Pos) (e : ℕ × Check lam L) : Prop :=
  e.1 = 0 ∧ ∃ k, CheckAt emb f rt d (posAt k) e.2

theorem checksCompL_fromAt {r : Round} (posAt : ℕ → Option r.Pos) (depth : ℕ)
    (emb : (p : r.Pos) → r.Sym p → Body L) (rt : Dig lam)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (js : List ℕ) (cs : List (Check lam L)), checksCompL posAt depth emb rt f js = some cs →
      ∀ c ∈ cs, CheckAt emb f rt depth posAt c
  | [], cs, h, c, hc => by
    simp only [checksCompL, Option.some.injEq] at h; subst h; cases hc
  | j :: js, cs, h, c, hc => by
    unfold checksCompL at h
    split at h
    · rename_i q hq
      split at h
      · rename_i op cs' hop hcs'
        simp only [Option.some.injEq] at h; subst h
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨q, op, hq, hop, rfl, rfl, rfl, rfl⟩
        · exact checksCompL_fromAt posAt depth emb rt f js cs' hcs' c hc
      · cases h
    · exact checksCompL_fromAt posAt depth emb rt f js cs h c hc

theorem checksTreesL_fromAt {r : Round} (posAt : ℕ → ℕ → Option r.Pos)
    (emb : (p : r.Pos) → r.Sym p → Body L)
    (f : (p : r.Pos) → Option (Opening lam (r.Sym p))) :
    ∀ (k : ℕ) (ds : List ℕ) (cs : List (Dig lam)) (jss : List (List ℕ)) a,
      checksTreesL posAt emb f k ds cs jss = some a → ∀ z ∈ a, ∀ c ∈ z.2.2,
        ∃ k', CheckAt emb f z.2.1 z.1 (posAt k') c
  | k, d :: ds, c :: cs, jss, a, h, z, hz, x, hx => by
    unfold checksTreesL at h
    split at h
    · rename_i a' b' ha hb
      simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨k, checksCompL_fromAt (posAt k) d emb c f _ _ ha x hx⟩
      · exact checksTreesL_fromAt posAt emb f (k + 1) ds cs jss.tail b' hb z hz x hx
    · cases h
  | _, [], _, _, a, h, z, hz, _, _ => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz
  | _, _ :: _, [], _, a, h, z, hz, _, _ => by
    simp only [checksTreesL, Option.some.injEq] at h; subst h; cases hz

/-- The forests of `forestsT` carry tree number `0`, and a property `Q` of (depth, root, check)
that holds of every tree's own depth, root and checks. -/
theorem forestsT_fromAt (Q : ℕ → Dig lam → Check lam L → Prop) (pr : Bool)
    (l : List (ℕ × Dig lam × List (Check lam L))) (hl : ∀ z ∈ l, ∀ c ∈ z.2.2, Q z.1 z.2.1 c) :
    ∀ F ∈ forestsT pr l, ∀ e ∈ F.cs, e.1 = 0 ∧ Q F.depth (F.treeRoot 0) e.2 := by
  intro F hF e he
  unfold forestsT at hF
  obtain ⟨z, hz, hF⟩ := List.mem_flatMap.1 hF
  unfold Forest.split at hF
  split at hF
  · rw [List.mem_singleton.1 hF] at he ⊢
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    exact ⟨rfl, hl z hz c hc⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hF
    rw [List.mem_singleton.1 he] at *
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he'
    exact ⟨rfl, hl z hz c hc⟩

/-- `pa` is the position map of one component (`posAt0` or `posAtJ`) of one round of the wire. -/
def OwnPosAt : (s : Shape) → WireSL lam K s → (ℕ → ℕ → Option (OPos s)) → Prop
  | [], _, _ => False
  | r :: s, (w, W), pa =>
      pa = (fun k j => (w.posAt0 k j).map Sum.inl) ∨
      pa = (fun k j => (w.posAtJ k j).map Sum.inl) ∨
      ∃ pa', OwnPosAt s W pa' ∧ pa = (fun k j => (pa' k j).map Sum.inr)

/-- **Every own check reads one opening, at a known leaf, under a known forest.** Every check of
every forest of `forestsBX` is `FromOpenAt` with the forest's own root `F.treeRoot 0` and depth
`F.depth`, for the position map `posAt` of one component of one round (`OwnPosAt`). -/
theorem forestsBX_fromAt :
    ∀ (s : Shape) (sl : WireSL lam K s) (emb : (p : OPos s) → OSym s p → Body L)
      (rts : RootsOfChain lam s) (f : (p : OPos s) → Option (Opening lam (OSym s p)))
      (rd : Leaves) (A : List (Forest lam L)), forestsBX s sl emb rts f rd = some A →
      ∀ F ∈ A, ∀ e ∈ F.cs, ∃ posAt, OwnPosAt s sl posAt ∧
        FromOpenAt emb f (F.treeRoot 0) F.depth posAt e
  | [], _, _, _, _, _, A, h, F, hF, _, _ => by
    simp only [forestsBX, Option.some.injEq] at h; subst h; cases hF
  | _ :: s, (w, W), emb, (rt, rts), f, rd, A, h, F, hF, e, he => by
    unfold forestsBX at h
    split at h
    · rename_i a b c ha hb hc
      simp only [Option.some.injEq] at h; subst h
      have lift : ∀ (posAt : ℕ → ℕ → Option _) (rt' : Dig lam) (d : ℕ) (x : ℕ × Check lam L),
          (x.1 = 0 ∧ ∃ k, CheckAt (fun p => emb (.inl p)) (fun p => f (.inl p)) rt' d
            (posAt k) x.2) →
          FromOpenAt emb f rt' d (fun k j => (posAt k j).map Sum.inl) x :=
        fun posAt rt' d x ⟨h0, k, q, op, h1, h2, h3, h4, h5, h6⟩ =>
          ⟨h0, k, .inl q, op, by simp only [h1, Option.map_some], h2, h3, h4, h5, h6⟩
      rcases List.mem_append.1 hF with hF | hF
      · have := forestsT_fromAt (fun d rt' c => ∃ k, CheckAt (fun p => emb (.inl p))
          (fun p => f (.inl p)) rt' d (w.posAt0 k) c) _ a
          (checksTreesL_fromAt _ _ _ 0 w.depth0 (rt.1.getD []) _ a ha) F hF e he
        exact ⟨_, Or.inl rfl, lift _ _ _ e this⟩
      rcases List.mem_append.1 hF with hF | hF
      · have := forestsT_fromAt (fun d rt' c => ∃ k, CheckAt (fun p => emb (.inl p))
          (fun p => f (.inl p)) rt' d (w.posAtJ k) c) _ b
          (checksTreesL_fromAt _ _ _ 0 w.depthJ (rt.2.getD []) _ b hb) F hF e he
        exact ⟨_, Or.inr (Or.inl rfl), lift _ _ _ e this⟩
      · obtain ⟨pa, hpa, h0, k, q, op, h1, h2, h3, h4, h5, h6⟩ :=
          forestsBX_fromAt s W (fun p => emb (.inr p)) rts (fun p => f (.inr p)) rd.tail c hc F hF e he
        exact ⟨_, Or.inr (Or.inr ⟨pa, hpa, rfl⟩), h0, k, .inr q, op,
          by simp only [h1, Option.map_some] <;> rfl, h2, h3, h4, h5, h6⟩
    · cases h

end

/-! ### Stored side -/

section
variable {lam : ℕ} {I X : Type} {L : BatchProtocolWithLeafBody I X} {E : ExtSpec}

/-- A check of the stored forest, made at read position `p ∈ rd` from `g p = some op`. -/
def ExtCheckFrom (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) (rd : List E.Pos) (e : ℕ × Check lam L) : Prop :=
  ∃ p ∈ rd, ∃ op, g p = some op ∧ e.1 = wl.which p ∧ e.2.path = op.path ∧
    e.2.inp = ⟨emb op.sym, op.salt⟩ ∧ e.2.j = wl.leaf p ∧
    e.2.root = cms.getD (wl.which p) default ∧ e.2.depth = wl.depth

/-- **Every stored check reads one opening** (the analogue of `forestsBX_fromAt`): each check of
`checksExtL` comes from a listed position `p` with `g p = some op`: its tree is `wl.which p`, its
leaf number `wl.leaf p`, its path and leaf input are `op`'s, its root `cms.getD (wl.which p)` and
its depth `wl.depth`. -/
theorem checksExtL_from (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) :
    ∀ (rd : List E.Pos) (cs : List (ℕ × Check lam L)), checksExtL wl emb cms g rd = some cs →
      ∀ e ∈ cs, ExtCheckFrom wl emb cms g rd e
  | [], cs, h, e, he => by
    simp only [checksExtL, Option.some.injEq] at h; subst h; cases he
  | p :: ps, cs, h, e, he => by
    cases hg : g p <;> cases hc : checksExtL wl emb cms g ps <;>
      simp only [checksExtL, hg, hc, reduceCtorEq, Option.some.injEq] at h
    rename_i op cs'
    subst h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨p, List.mem_cons_self, op, hg, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨p', hp', op', h1, h2, h3, h4, h5, h6, h7⟩ :=
        checksExtL_from wl emb cms g ps cs' hc e he
      exact ⟨p', List.mem_cons_of_mem _ hp', op', h1, h2, h3, h4, h5, h6, h7⟩

/-- **The stored forests.** Every forest of `forestExtL` has depth `wl.depth` and tree roots
`cms.getD t default` (so `treeRoot 0 = cms.getD 0 default`), and each of its checks is
`ExtCheckFrom`, with root `F.treeRoot e.1` and depth `F.depth`. -/
theorem forestExtL_from (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) (rd : List E.Pos) (B : List (Forest lam L))
    (h : forestExtL wl emb cms g rd = some B) :
    ∀ F ∈ B, F.depth = wl.depth ∧ (∀ t, F.treeRoot t = cms.getD t default) ∧
      ∀ e ∈ F.cs, ExtCheckFrom wl emb cms g rd e ∧ e.2.root = F.treeRoot e.1 ∧
        e.2.depth = F.depth := by
  unfold forestExtL at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
  intro F hF
  have hc := checksExtL_from wl emb cms g rd cs hcs
  have key : ∀ e ∈ cs, ExtCheckFrom wl emb cms g rd e →
      e.2.root = cms.getD e.1 default ∧ e.2.depth = wl.depth :=
    fun e _ ⟨p, _, op, _, h1, _, _, _, h5, h6⟩ => ⟨by rw [h1]; exact h5, h6⟩
  unfold Forest.split at hF
  split at hF
  · rw [List.mem_singleton.1 hF]
    refine ⟨rfl, fun _ => rfl, fun e he => ⟨hc e he, (key e he (hc e he)).1,
      (key e he (hc e he)).2⟩⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hF
    refine ⟨rfl, fun _ => rfl, fun e he => ?_⟩
    rw [List.mem_singleton.1 he]
    exact ⟨hc e' he', (key e' he' (hc e' he')).1, (key e' he' (hc e' he')).2⟩

/-- For a wire with every position in tree 0 (`wlOne`): every stored check is tree 0 with root
`cms.getD 0 default` (= the forest's `treeRoot 0`), depth `F.depth`, leaf number `wl.leaf p`. -/
theorem forestExtL_from_tree0 (wl : WireELess E) (emb : E.Sym → Body L) (cms : List (Dig lam))
    (g : E.Pos → Option (Opening lam E.Sym)) (rd : List E.Pos) (B : List (Forest lam L))
    (hw : ∀ p, wl.which p = 0) (h : forestExtL wl emb cms g rd = some B) :
    ∀ F ∈ B, F.treeRoot 0 = cms.getD 0 default ∧ ∀ e ∈ F.cs, e.1 = 0 ∧
      (∃ p ∈ rd, ∃ op, g p = some op ∧ e.2.path = op.path ∧ e.2.inp = ⟨emb op.sym, op.salt⟩ ∧
        e.2.j = wl.leaf p) ∧ e.2.root = F.treeRoot 0 ∧ e.2.depth = F.depth := by
  intro F hF
  obtain ⟨hd, hr, hF'⟩ := forestExtL_from wl emb cms g rd B h F hF
  refine ⟨hr 0, fun e he => ?_⟩
  obtain ⟨⟨p, hp, op, hg, h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hF' e he
  have h0 : e.1 = 0 := by rw [h1, hw]
  refine ⟨h0, ⟨p, hp, op, hg, h2, h3, h4⟩, ?_, h8⟩
  rw [h7, h0]


end
end FlashVerify.Arm.ForestOwn
