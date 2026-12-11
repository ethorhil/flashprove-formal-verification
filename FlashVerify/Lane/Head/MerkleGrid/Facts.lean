import FlashVerify.Lane.Head.MerkleGrid.Spec
import Fmt.Blake2bLaws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2a: the slot rows' value facts

Card RC-2 stage 2a (Head lane). Proofs of the facts `MerkleGrid/Spec.lean` states, for both G1
routes (route B chosen, PLAN decision 13): `push : PushFact`, `pushOne : PushOneFact`,
`opensOfOne : OpensOfOneFact`, `bind : BindFact`, `unique : UniqueFact`, `reads : ReadsFact`,
`join : JoinFact` (route B), and `joinB` (the same against the premise
`VertexCollision → Blake2bCollision`, until 4.1's `Blake2bCollision` lands). `SplitFact` and the
cursor are not needed (route A dropped).

**How.**
* A *hashed path* (`PathHashed H d f s q`): node values `f t`, sibling values `s t`, places `q t`,
  with `f (t + 1)` the hash of `f t` and `s t` in the order of `q t`'s low bit.
* **No collision ⇒ one path** (`descend`): two hashed paths with equal tops, 32-byte bottoms and the
  same low bits from height `t` up agree at height `t` (each step undoes one `vtx`: `vtx_inj`).
  `bind`, `unique` and `join` use it.
* **Neighbour links ⇒ one valuation** (`ChainAt`, `valW`): sorted abstract slots whose neighbours
  copy (same place) and cross (sibling places) have one valuation `valW` of the grid (`copy_all`,
  `cross_all`: equal places are contiguous, so neighbour checks reach every pair). `forestGTP_of_chain`
  turns it into `ForestGTP`. `push`, `pushOne` (from the row's `Live` facts) and `join` (from the
  openings' own valuations and `descend`) use it.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Merkle.GridRow (posN BitsN)

/-! ## 1. The hash, through normal forms -/

/-- A byte string's 256-bit normal form (what `vhT` hashes). -/
abbrev nm (x : ByteArray) : ByteArray := _root_.Run.digToBytes (_root_.Run.bytesToDig x)

theorem size_nm (x : ByteArray) : (nm x).size = 32 := _root_.Run.size_digToBytes _

theorem nm_of_size {x : ByteArray} (h : x.size = 32) : nm x = x := _root_.Run.TieTree.dig_bytes x h

/-- **`VhSized` holds** for every configuration: the vertex hash is BLAKE2b at `dlen 166 = 32`
(`Fmt.size_blake2b`). -/
theorem vhSized (c : ByteArray) : VhSized c := fun l r _ _ => by
  unfold Merkle.Proto.vh Fmt.formatHash
  rw [Fmt.size_blake2b _ _ _ _ (by decide)]
  decide

theorem size_vtx {c : ByteArray} (hS : VhSized c) (l r : ByteArray) : (vtx c l r).size = 32 :=
  hS _ _ (size_nm l) (size_nm r)

/-- **One vertex undone**: without a vertex collision, equal outputs have equal inputs (as digests). -/
theorem vtx_inj {c l r l' r' : ByteArray} (hnc : ¬ VertexCollision c)
    (h : vtx c l r = vtx c l' r') : nm l = nm l' ∧ nm r = nm r' := by
  by_contra hne
  apply hnc
  refine ⟨nm l, nm r, nm l', nm r', size_nm _, size_nm _, size_nm _, size_nm _, fun he => hne ?_, h⟩
  simp only [Prod.mk.injEq] at he
  exact he

theorem size_digestOf (v : Vector (F P) 32) : (digestOf v).size = 32 := FlashVerify.Bytes.size_toBA v

/-! ## 2. Hashed paths and the descent -/

theorem div_succ (x t : ℕ) : x / 2 ^ (t + 1) = x / 2 ^ t / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem div_up {x y t u : ℕ} (htu : t ≤ u) (h : x / 2 ^ t = y / 2 ^ t) : x / 2 ^ u = y / 2 ^ u := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le htu
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- **A hashed path**: at each level `t < d` the node above is the hash of the node `f t` and the
sibling `s t`, ordered by the place `q t`'s low bit. -/
def PathHashed (H : ByteArray → ByteArray → ByteArray) (d : ℕ) (f s : ℕ → ByteArray) (q : ℕ → ℕ) :
    Prop :=
  ∀ t < d, f (t + 1) = if q t % 2 = 0 then H (f t) (s t) else H (s t) (f t)

theorem size_path {c : ByteArray} {d : ℕ} {f s : ℕ → ByteArray} {q : ℕ → ℕ} (hS : VhSized c)
    (hf : PathHashed (vtx c) d f s q) (h0 : (f 0).size = 32) : ∀ t ≤ d, (f t).size = 32
  | 0, _ => h0
  | t + 1, ht => by
    rw [hf t (by omega)]
    split <;> exact size_vtx hS _ _

theorem step_same {c : ByteArray} {d : ℕ} {f s f' s' : ℕ → ByteArray} {q q' : ℕ → ℕ}
    (hnc : ¬ VertexCollision c) {t : ℕ} (ht : t < d) (hf : PathHashed (vtx c) d f s q)
    (hf' : PathHashed (vtx c) d f' s' q') (he : f (t + 1) = f' (t + 1))
    (hq : q t % 2 = q' t % 2) : nm (f t) = nm (f' t) ∧ nm (s t) = nm (s' t) := by
  rw [hf t ht, hf' t ht, ← hq] at he
  by_cases h0 : q t % 2 = 0
  · rw [if_pos h0, if_pos h0] at he
    exact vtx_inj hnc he
  · rw [if_neg h0, if_neg h0] at he
    exact ⟨(vtx_inj hnc he).2, (vtx_inj hnc he).1⟩

theorem step_cross {c : ByteArray} {d : ℕ} {f s f' s' : ℕ → ByteArray} {q q' : ℕ → ℕ}
    (hnc : ¬ VertexCollision c) {t : ℕ} (ht : t < d) (hf : PathHashed (vtx c) d f s q)
    (hf' : PathHashed (vtx c) d f' s' q') (he : f (t + 1) = f' (t + 1))
    (hq : q t % 2 ≠ q' t % 2) : nm (f t) = nm (s' t) ∧ nm (s t) = nm (f' t) := by
  rw [hf t ht, hf' t ht] at he
  by_cases h0 : q t % 2 = 0
  · have h1 : ¬ q' t % 2 = 0 := by omega
    rw [if_pos h0, if_neg h1] at he
    exact vtx_inj hnc he
  · have h1 : q' t % 2 = 0 := by omega
    rw [if_neg h0, if_pos h1] at he
    exact ⟨(vtx_inj hnc he).2, (vtx_inj hnc he).1⟩

/-- **The descent.** Without a vertex collision, two hashed paths with equal tops and 32-byte
bottoms agree at every height `t` from which on their low bits agree. -/
theorem descend {c : ByteArray} {d : ℕ} {f s f' s' : ℕ → ByteArray} {q q' : ℕ → ℕ}
    (hS : VhSized c) (hnc : ¬ VertexCollision c) (hf : PathHashed (vtx c) d f s q)
    (hf' : PathHashed (vtx c) d f' s' q') (h0 : (f 0).size = 32) (h0' : (f' 0).size = 32)
    (htop : f d = f' d) :
    ∀ n t, t + n = d → (∀ u, t ≤ u → u < d → q u % 2 = q' u % 2) → f t = f' t
  | 0, t, h, _ => by rw [show t = d by omega]; exact htop
  | n + 1, t, h, hq => by
    have ih := descend hS hnc hf hf' h0 h0' htop n (t + 1) (by omega)
      (fun u h1 h2 => hq u (by omega) h2)
    have e := (step_same hnc (by omega : t < d) hf hf' ih (hq t le_rfl (by omega))).1
    rwa [nm_of_size (size_path hS hf h0 t (by omega)),
      nm_of_size (size_path hS hf' h0' t (by omega))] at e

/-- **Two paths of one forest without a collision**: where their places agree at height `t` they
have one node and one sibling there; where they are siblings at height `t` each one's sibling is the
other's node. (The neighbour link, from hashes instead of cells.) -/
theorem pair_of_paths {c : ByteArray} {d : ℕ} {f s f' s' : ℕ → ByteArray} {x y : ℕ}
    (hS : VhSized c) (hnc : ¬ VertexCollision c)
    (hf : PathHashed (vtx c) d f s (fun t => x / 2 ^ t))
    (hf' : PathHashed (vtx c) d f' s' (fun t => y / 2 ^ t))
    (h0 : (f 0).size = 32) (h0' : (f' 0).size = 32)
    (hs : ∀ t < d, (s t).size = 32) (hs' : ∀ t < d, (s' t).size = 32)
    (htop : x / 2 ^ d = y / 2 ^ d → f d = f' d) :
    (∀ t < d, x / 2 ^ t = y / 2 ^ t → f t = f' t ∧ s t = s' t) ∧
    (∀ t < d, x / 2 ^ t ≠ y / 2 ^ t → x / 2 ^ (t + 1) = y / 2 ^ (t + 1) →
      f t = s' t ∧ s t = f' t) := by
  have up : ∀ t, t < d → x / 2 ^ (t + 1) = y / 2 ^ (t + 1) → f (t + 1) = f' (t + 1) := by
    intro t ht he
    refine descend hS hnc hf hf' h0 h0' (htop (div_up (by omega) he)) (d - (t + 1)) (t + 1)
      (by omega) fun u hu _ => ?_
    rw [div_up hu he]
  refine ⟨fun t ht he => ?_, fun t ht hne he => ?_⟩
  · have e := step_same hnc ht hf hf' (up t ht (div_up (by omega) he)) (by simp only [he])
    rw [nm_of_size (size_path hS hf h0 t ht.le), nm_of_size (size_path hS hf' h0' t ht.le),
      nm_of_size (hs t ht), nm_of_size (hs' t ht)] at e
    exact e
  · have hq : x / 2 ^ t % 2 ≠ y / 2 ^ t % 2 := by
      rw [div_succ, div_succ] at he
      omega
    have e := step_cross hnc ht hf hf' (up t ht he) hq
    rw [nm_of_size (size_path hS hf h0 t ht.le), nm_of_size (size_path hS hf' h0' t ht.le),
      nm_of_size (hs t ht), nm_of_size (hs' t ht)] at e
    exact e

/-- A valuation that is consistent above slot `k` gives a hashed path along `k`. -/
theorem hashed_of_pcons {n a d : ℕ} {H : ByteArray → ByteArray → ByteArray} {ys : Fin n → ℕ}
    {V : ℕ → ℕ → ByteArray} (hp : Merkle.PCons H a ys V d) (k : Fin n) :
    PathHashed H d (fun t => V (a - t) (ys k / 2 ^ t))
      (fun t => V (a - t) (Octopus.sibOf (ys k / 2 ^ t))) (fun t => ys k / 2 ^ t) := by
  intro t ht
  have h := hp t ht (ys k / 2 ^ (t + 1)) ⟨k, rfl⟩
  simp only
  rw [h, div_succ]
  generalize ys k / 2 ^ t = x
  unfold Octopus.sibOf
  by_cases h2 : x % 2 = 0
  · rw [if_pos h2, if_pos h2, show 2 * (x / 2) = x by omega]
  · rw [if_neg h2, if_neg h2, show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega]

/-- A known tree gives a hashed path along any place sequence that halves. -/
theorem tree_hashed (H : ByteArray → ByteArray → ByteArray) (lv : ℕ → ByteArray) (d : ℕ)
    (q : ℕ → ℕ) (hq : ∀ t < d, q (t + 1) = q t / 2) :
    PathHashed H d (fun t => treeNode H lv t (q t))
      (fun t => treeNode H lv t (Octopus.sibOf (q t))) q := by
  intro t ht
  simp only
  rw [hq t ht]
  simp only [treeNode]
  generalize q t = x
  unfold Octopus.sibOf
  by_cases h2 : x % 2 = 0
  · rw [if_pos h2, if_pos h2, show 2 * (x / 2) = x by omega]
  · rw [if_neg h2, if_neg h2, show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega]

theorem mod_div_bit (x d t : ℕ) (ht : t < d) : x % 2 ^ d / 2 ^ t % 2 = x / 2 ^ t % 2 := by
  have h1 := Nat.testBit_mod_two_pow x d t
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h1
  simp only [ht, decide_true, Bool.true_and, decide_eq_decide] at h1
  have := Nat.mod_two_eq_zero_or_one (x % 2 ^ d / 2 ^ t)
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ t)
  omega

/-! ## 3. The facts on one opening -/

theorem getD_map_toList {α β : Type} {n : ℕ} (v : Vector α n) (f : α → β) (t : ℕ) (ht : t < n)
    (dflt : β) : (v.toList.map f).getD t dflt = f v[t] := by
  simp [List.getD_eq_getElem?_getD, ht]

/-- What a 1-slot opening's guarantee gives along its slot: a hashed path whose siblings are the
path's digests, from the leaf digest to the tree's root. -/
theorem one_facts {a T d : ℕ} (m : OMsgP 1 a T d (F P)) (V : ℕ → ℕ → ByteArray) (hd : d ≤ a)
    (hV : Merkle.GridRowT.ForestGTV d m.base V)
    (hP : Merkle.PathsOK (fun e i => V (e + (a - d)) i) d (slotPaths m)) :
    PathHashed (vtx (digestOf m.base.cfg)) d (fun t => V (a - t) (posN m.base.b[0] / 2 ^ t))
      (fun t => V (a - t) (Octopus.sibOf (posN m.base.b[0] / 2 ^ t)))
      (fun t => posN m.base.b[0] / 2 ^ t) ∧
    (∀ (t : ℕ) (ht : t < d),
      V (a - t) (Octopus.sibOf (posN m.base.b[0] / 2 ^ t)) = digestOf m.paths[0][t]) ∧
    V a (posN m.base.b[0]) = digestOf m.base.lf[0] ∧
    V (a - d) (posN m.base.b[0] / 2 ^ d) =
      Merkle.GridRowT.rootOfT m.base (posN m.base.b[0] / 2 ^ d) := by
  obtain ⟨-, -, -, hp, hlf, hr⟩ := hV
  refine ⟨hashed_of_pcons hp 0, fun t ht => ?_, hlf 0, (hr 0).symm⟩
  have hx : (posN m.base.b[0], m.paths[0].toList.map digestOf) ∈ slotPaths m :=
    List.mem_ofFn.2 ⟨0, rfl⟩
  have e := hP _ hx t ht (fun y hy _ => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      rw [Fin.fin_one_eq_zero j]
      exact le_rfl)
    (fun y hy => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      rw [Fin.fin_one_eq_zero j]
      exact (Merkle.sibOf_ne_self _).symm)
  simp only at e
  rw [getD_map_toList _ _ _ ht, show d - t + (a - d) = a - t by omega] at e
  exact e.symm

/-- `foldPath` along a hashed path. -/
theorem fold_of_path {H : ByteArray → ByteArray → ByteArray} {d : ℕ} {f s : ℕ → ByteArray}
    {pos : ℕ} (hf : PathHashed H d f s (fun t => pos / 2 ^ t)) :
    ∀ (L : List ByteArray) (t : ℕ), t + L.length ≤ d → (∀ i (hi : i < L.length), L[i] = s (t + i)) →
      foldPath H (pos / 2 ^ t) (f t) L = f (t + L.length)
  | [], t, _, _ => by simp [foldPath]
  | x :: L, t, hl, hL => by
    simp only [List.length_cons] at hl
    have hx : x = s t := by simpa using hL 0 (by simp)
    have e : (if pos / 2 ^ t % 2 = 0 then H (f t) x else H x (f t)) = f (t + 1) := by
      rw [hf t (by omega), hx]
    simp only [foldPath]
    rw [e, ← div_succ, fold_of_path hf L (t + 1) (by omega) (fun i hi => by
      have := hL (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)]
    simp only [List.length_cons]
    congr 1
    omega

/-- **`OpensOfOneFact`**: a 1-slot opening's whole path folds from its leaf to its tree's root. -/
theorem opensOfOne : OpensOfOneFact := by
  intro a T d m hd hG
  obtain ⟨V, hV, hP⟩ := hG
  obtain ⟨hh, hsib, hlf, htop⟩ := one_facts m V hd hV hP
  unfold PathOpens
  have h := fold_of_path hh (m.paths[0].toList.map digestOf) 0 (by simp) (fun i hi => by
    have hi' : i < d := by simpa using hi
    simp only [List.getElem_map, Vector.getElem_toList, Nat.zero_add]
    exact (hsib i hi').symm)
  simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.zero_add, List.length_map,
    Vector.length_toList] at h
  rw [← hlf, h, htop]

/-- **`BindFact`**: roots of known trees bind every opened leaf, or there is a vertex collision. -/
theorem bind : BindFact := by
  intro N a T d m lv hd hS hlv hG hroots k
  by_cases hnc : VertexCollision (digestOf m.base.cfg)
  · exact Or.inr hnc
  left
  obtain ⟨V, hV, -⟩ := hG
  obtain ⟨-, -, hT, hp, hlf, hr⟩ := hV
  have hf : PathHashed (vtx (digestOf m.base.cfg)) d
      (fun t => V (a - t) (posN m.base.b[k] / 2 ^ t))
      (fun t => V (a - t) (Octopus.sibOf (posN m.base.b[k] / 2 ^ t)))
      (fun t => posN m.base.b[k] / 2 ^ t) := hashed_of_pcons hp k
  have hg := tree_hashed (vtx (digestOf m.base.cfg)) (lv (posN m.base.b[k] / 2 ^ d)) d
    (fun t => posN m.base.b[k] % 2 ^ d / 2 ^ t) (fun t _ => div_succ _ _)
  have h0 : (V (a - 0) (posN m.base.b[k] / 2 ^ 0)).size = 32 := by
    simp only [Nat.sub_zero, pow_zero, Nat.div_one]
    rw [hlf k]
    exact size_digestOf _
  have htop : V (a - d) (posN m.base.b[k] / 2 ^ d) =
      treeNode (vtx (digestOf m.base.cfg)) (lv (posN m.base.b[k] / 2 ^ d)) d
        (posN m.base.b[k] % 2 ^ d / 2 ^ d) := by
    rw [← hr k, hroots _ (hT k), Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos d))]
    rfl
  have e := descend hS hnc hf hg h0 (hlv _ _) htop d 0 (by omega)
    (fun u _ hu => (mod_div_bit _ _ _ hu).symm)
  simp only [Nat.sub_zero, pow_zero, Nat.div_one] at e
  exact (hlf k).symm.trans e

/-- **`UniqueFact`**: two openings at one position under one root agree, or there is a vertex
collision. -/
theorem unique : UniqueFact := by
  intro N₁ N₂ a T d m₁ m₂ j k hd hcfg hS hG₁ hG₂ hpos hroot
  by_cases hnc : VertexCollision (digestOf m₁.base.cfg)
  · exact Or.inr hnc
  left
  obtain ⟨V₁, ⟨-, -, -, hp₁, hlf₁, hr₁⟩, -⟩ := hG₁
  obtain ⟨V₂, ⟨-, -, -, hp₂, hlf₂, hr₂⟩, -⟩ := hG₂
  have hf : PathHashed (vtx (digestOf m₁.base.cfg)) d
      (fun t => V₁ (a - t) (posN m₁.base.b[j] / 2 ^ t))
      (fun t => V₁ (a - t) (Octopus.sibOf (posN m₁.base.b[j] / 2 ^ t)))
      (fun t => posN m₁.base.b[j] / 2 ^ t) := hashed_of_pcons hp₁ j
  have hg : PathHashed (vtx (digestOf m₁.base.cfg)) d
      (fun t => V₂ (a - t) (posN m₁.base.b[j] / 2 ^ t))
      (fun t => V₂ (a - t) (Octopus.sibOf (posN m₁.base.b[j] / 2 ^ t)))
      (fun t => posN m₁.base.b[j] / 2 ^ t) := by
    rw [hcfg, hpos]
    exact hashed_of_pcons hp₂ k
  have h0 : (V₁ (a - 0) (posN m₁.base.b[j] / 2 ^ 0)).size = 32 := by
    simp only [Nat.sub_zero, pow_zero, Nat.div_one]
    rw [hlf₁ j]
    exact size_digestOf _
  have h0' : (V₂ (a - 0) (posN m₁.base.b[j] / 2 ^ 0)).size = 32 := by
    simp only [Nat.sub_zero, pow_zero, Nat.div_one]
    rw [hpos, hlf₂ k]
    exact size_digestOf _
  have htop : V₁ (a - d) (posN m₁.base.b[j] / 2 ^ d) = V₂ (a - d) (posN m₁.base.b[j] / 2 ^ d) := by
    rw [← hr₁ j, hroot, hpos, hr₂ k]
  have e := descend hS hnc hf hg h0 h0' htop d 0 (by omega) (fun _ _ _ => rfl)
  simp only [Nat.sub_zero, pow_zero, Nat.div_one] at e
  exact (hlf₁ j).symm.trans (e.trans (by rw [hpos]; exact hlf₂ k))

section Reads
open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- **`ReadsFact`** (4.0's `reads_of_paths`): the message's valuation gives the executable's reads. -/
theorem reads : ReadsFact := by
  intro I X L Fo N a T d m hd hdep hidx hmem hG
  obtain ⟨V, hV, hP⟩ := hG
  refine ⟨V, hV, ?_⟩
  have h := Merkle.reads_of_paths Fo (A := a) (fun e i => _root_.Run.bytesToDig (V e i)) hidx ?_
  · rw [h, hdep, Merkle.sibVals_map]
  · rw [hdep]
    intro x hx t ht hfirst hno
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hmem x).1 hx)
    have e := hP y hy t ht
      (fun z hz he => hfirst (z.1, z.2.map _root_.Run.bytesToDig)
        ((hmem _).2 (List.mem_map.2 ⟨z, hz, rfl⟩)) he)
      (fun z hz => hno (z.1, z.2.map _root_.Run.bytesToDig)
        ((hmem _).2 (List.mem_map.2 ⟨z, hz, rfl⟩)))
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
    simp only at e ⊢
    rw [getD_map_toList _ _ _ ht] at e
    rw [List.map_map, getD_map_toList _ _ _ ht, Function.comp_apply, e]

end Reads

/-! ## 4. Neighbour links give one valuation -/

/-- The neighbour link on abstract slots (positions `pos`, nodes `nd`, siblings `sb`). -/
structure PairAt {n : ℕ} (d : ℕ) (pos : Fin n → ℕ) (nd sb : Fin n → ℕ → ByteArray) (j k : Fin n) :
    Prop where
  copy : ∀ t < d, pos j / 2 ^ t = pos k / 2 ^ t → nd j t = nd k t ∧ sb j t = sb k t
  cross : ∀ t < d, pos j / 2 ^ t ≠ pos k / 2 ^ t → pos j / 2 ^ (t + 1) = pos k / 2 ^ (t + 1) →
    nd j t = sb k t ∧ sb j t = nd k t

/-- **Abstract slots chained by the neighbour link**: sorted, hashed along each slot, the top the
tree's root, and the link between consecutive slots. -/
structure ChainAt {n : ℕ} (H : ByteArray → ByteArray → ByteArray) (d : ℕ) (pos : Fin n → ℕ)
    (nd sb : Fin n → ℕ → ByteArray) (root : ℕ → ByteArray) : Prop where
  mono : Monotone pos
  hashed : ∀ k : Fin n, PathHashed H d (nd k) (sb k) (fun t => pos k / 2 ^ t)
  top : ∀ k : Fin n, nd k d = root (pos k / 2 ^ d)
  pair : ∀ (k : ℕ) (hk : k + 1 < n), PairAt d pos nd sb ⟨k, by omega⟩ ⟨k + 1, hk⟩

section Chain
variable {n : ℕ} {H : ByteArray → ByteArray → ByteArray} {d : ℕ} {pos : Fin n → ℕ}
  {nd sb : Fin n → ℕ → ByteArray} {root : ℕ → ByteArray}

theorem copy_all (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (j k : Fin n)
    (he : pos j / 2 ^ t = pos k / 2 ^ t) : nd j t = nd k t ∧ sb j t = sb k t := by
  have hm : Monotone fun k : Fin n => pos k / 2 ^ t := fun _ _ h => Nat.div_le_div_right (hc.mono h)
  have key := Merkle.copy_chain (fun k : Fin n => pos k / 2 ^ t) (fun k => (nd k t, sb k t)) hm
    (fun j k hjk hf => by
      obtain ⟨kv, hkv⟩ := k
      simp only at hjk
      subst hjk
      have hp := (hc.pair j.val hkv).copy t ht hf
      show (nd _ t, sb _ t) = (nd j t, sb j t)
      rw [Prod.mk.injEq]
      exact ⟨hp.1.symm, hp.2.symm⟩)
  rcases le_total j.val k.val with h | h
  · have := key (k.val - j.val) j k (by omega) he
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · have := key (j.val - k.val) k j (by omega) he.symm
    simp only [Prod.mk.injEq] at this
    exact this

theorem cross_lt (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (j k : Fin n)
    (hlt : pos j / 2 ^ t < pos k / 2 ^ t) (he : pos j / 2 ^ (t + 1) = pos k / 2 ^ (t + 1)) :
    nd j t = sb k t ∧ sb j t = nd k t := by
  classical
  have hm : ∀ {x y : Fin n}, x ≤ y → pos x / 2 ^ t ≤ pos y / 2 ^ t :=
    fun h => Nat.div_le_div_right (hc.mono h)
  have hm1 : ∀ {x y : Fin n}, x ≤ y → pos x / 2 ^ (t + 1) ≤ pos y / 2 ^ (t + 1) :=
    fun h => Nat.div_le_div_right (hc.mono h)
  have hjk : j.val < k.val := by
    by_contra hh
    have := hm (show k ≤ j from Fin.le_def.2 (by omega))
    omega
  have hex : ∃ i, ∃ h : j.val + i + 1 < n, pos ⟨j.val + i + 1, h⟩ / 2 ^ t ≠ pos j / 2 ^ t :=
    ⟨k.val - j.val - 1, by omega, by
      rw [show (⟨j.val + (k.val - j.val - 1) + 1, _⟩ : Fin n) = k from Fin.ext (by simp; omega)]
      omega⟩
  obtain ⟨hlt0, hne0⟩ := Nat.find_spec hex
  set i0 := Nat.find hex with hi0
  have hmin : i0 ≤ k.val - j.val - 1 := Nat.find_min' hex ⟨by omega, by
      rw [show (⟨j.val + (k.val - j.val - 1) + 1, _⟩ : Fin n) = k from Fin.ext (by simp; omega)]
      omega⟩
  let m : Fin n := ⟨j.val + i0, by omega⟩
  let m1 : Fin n := ⟨j.val + i0 + 1, hlt0⟩
  have hmj : pos m / 2 ^ t = pos j / 2 ^ t := by
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · show pos ⟨j.val + i0, _⟩ / 2 ^ t = _
      rw [show (⟨j.val + i0, _⟩ : Fin n) = j from Fin.ext (by simp; omega)]
    · have hn := Nat.find_min hex (show i0 - 1 < i0 by omega)
      simp only [not_exists, not_not] at hn
      have := hn (by omega)
      rw [show (⟨j.val + (i0 - 1) + 1, _⟩ : Fin n) = m from Fin.ext (by simp [m]; omega)] at this
      exact this
  have hm1k : pos m1 / 2 ^ t = pos k / 2 ^ t := by
    have a1 := hm (show j ≤ m1 from Fin.le_def.2 (show j.val ≤ j.val + i0 + 1 by omega))
    have a2 := hm (show m1 ≤ k from Fin.le_def.2 (show j.val + i0 + 1 ≤ k.val by omega))
    have b1 : pos m1 / 2 ^ t ≠ pos j / 2 ^ t := hne0
    rw [div_succ, div_succ] at he
    omega
  have hpar : pos m / 2 ^ (t + 1) = pos m1 / 2 ^ (t + 1) := by
    have a1 := hm1 (show j ≤ m from Fin.le_def.2 (show j.val ≤ j.val + i0 by omega))
    have a2 := hm1 (show m ≤ m1 from Fin.le_def.2 (show j.val + i0 ≤ j.val + i0 + 1 by omega))
    have a3 := hm1 (show m1 ≤ k from Fin.le_def.2 (show j.val + i0 + 1 ≤ k.val by omega))
    omega
  have hx := (hc.pair (j.val + i0) hlt0).cross t ht (by
      show pos m / 2 ^ t ≠ pos m1 / 2 ^ t
      rw [hmj, hm1k]; omega) hpar
  have c1 := copy_all hc ht j m hmj.symm
  have c2 := copy_all hc ht m1 k hm1k
  exact ⟨c1.1.trans (hx.1.trans c2.2), c1.2.trans (hx.2.trans c2.1)⟩

theorem cross_all (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (j k : Fin n)
    (hne : pos j / 2 ^ t ≠ pos k / 2 ^ t) (he : pos j / 2 ^ (t + 1) = pos k / 2 ^ (t + 1)) :
    nd j t = sb k t ∧ sb j t = nd k t := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact cross_lt hc ht j k h he
  · have := cross_lt hc ht k j h he.symm
    exact ⟨this.2.symm, this.1.symm⟩

/-- **The one valuation** of chained slots: at height `t`, a slot's node where a slot sits, else a
slot's sibling where one names the place as its sibling. -/
noncomputable def valW (pos : Fin n → ℕ) (nd sb : Fin n → ℕ → ByteArray) (t i : ℕ) : ByteArray :=
  open Classical in
  if h : ∃ k, pos k / 2 ^ t = i then nd (Classical.choose h) t
  else if h' : ∃ k, Octopus.sibOf (pos k / 2 ^ t) = i then sb (Classical.choose h') t
  else ByteArray.empty

theorem valW_node (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (k : Fin n) :
    valW pos nd sb t (pos k / 2 ^ t) = nd k t := by
  have h : ∃ j, pos j / 2 ^ t = pos k / 2 ^ t := ⟨k, rfl⟩
  rw [valW, dif_pos h]
  exact (copy_all hc ht _ _ (Classical.choose_spec h)).1

theorem valW_top (hc : ChainAt H d pos nd sb root) (k : Fin n) :
    valW pos nd sb d (pos k / 2 ^ d) = root (pos k / 2 ^ d) := by
  have h : ∃ j, pos j / 2 ^ d = pos k / 2 ^ d := ⟨k, rfl⟩
  rw [valW, dif_pos h, hc.top, Classical.choose_spec h]

theorem valW_node' (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t ≤ d) (k : Fin n) :
    valW pos nd sb t (pos k / 2 ^ t) = nd k t := by
  rcases Nat.lt_or_eq_of_le ht with h | rfl
  · exact valW_node hc h k
  · rw [valW_top hc k, hc.top]

theorem valW_sib (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (k : Fin n)
    (hno : ∀ j, pos j / 2 ^ t ≠ Octopus.sibOf (pos k / 2 ^ t)) :
    valW pos nd sb t (Octopus.sibOf (pos k / 2 ^ t)) = sb k t := by
  have h' : ∃ j, Octopus.sibOf (pos j / 2 ^ t) = Octopus.sibOf (pos k / 2 ^ t) := ⟨k, rfl⟩
  rw [valW, dif_neg (by rintro ⟨j, hj⟩; exact hno j hj), dif_pos h']
  exact (copy_all hc ht _ _ (Merkle.sibOf_inj (Classical.choose_spec h'))).2

theorem valW_sibval (hc : ChainAt H d pos nd sb root) {t : ℕ} (ht : t < d) (k : Fin n) :
    valW pos nd sb t (Octopus.sibOf (pos k / 2 ^ t)) = sb k t := by
  by_cases hex : ∃ j, pos j / 2 ^ t = Octopus.sibOf (pos k / 2 ^ t)
  · obtain ⟨j, hj⟩ := hex
    rw [← hj, valW_node hc ht j]
    refine ((cross_all hc ht k j ?_ ?_).2).symm
    · rw [hj]; exact (Merkle.sibOf_ne_self _).symm
    · rw [div_succ, div_succ, hj]
      generalize pos k / 2 ^ t = x
      unfold Octopus.sibOf
      split <;> omega
  · exact valW_sib hc ht k (fun j hj => hex ⟨j, hj⟩)

theorem valW_cons (hc : ChainAt H d pos nd sb root) {s : ℕ} (hs : s < d) (k : Fin n) :
    valW pos nd sb (s + 1) (pos k / 2 ^ (s + 1)) =
      H (valW pos nd sb s (2 * (pos k / 2 ^ (s + 1))))
        (valW pos nd sb s (2 * (pos k / 2 ^ (s + 1)) + 1)) := by
  rw [valW_node' hc (by omega : s + 1 ≤ d) k, hc.hashed k s hs]
  have e1 := valW_node hc hs k
  have e2 := valW_sibval hc hs k
  simp only
  rw [div_succ]
  obtain ⟨x, hx⟩ : ∃ x, pos k / 2 ^ s = x := ⟨_, rfl⟩
  simp only [hx] at e1 e2 ⊢
  unfold Octopus.sibOf at e2
  by_cases h2 : x % 2 = 0
  · rw [if_pos h2] at e2
    rw [if_pos h2, show 2 * (x / 2) = x by omega, e1, e2]
  · rw [if_neg h2] at e2
    rw [if_neg h2, show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega, e1, e2]

end Chain

/-- **Chained slots meet the forest guarantee.** Abstract slots of a message (positions its bits,
nodes from its leaves to its roots, siblings its paths), chained by the neighbour link. -/
theorem forestGTP_of_chain {n a T d : ℕ} (hd : d ≤ a) (m : OMsgP n a T d (F P))
    (pos : Fin n → ℕ) (nd sb : Fin n → ℕ → ByteArray)
    (hpos : ∀ k, pos k = posN m.base.b[k]) (hbits : ∀ k : Fin n, BitsN m.base.b[k])
    (hc : ChainAt (vtx (digestOf m.base.cfg)) d pos nd sb (Merkle.GridRowT.rootOfT m.base))
    (hT : ∀ k : Fin n, pos k / 2 ^ d < T)
    (hlf : ∀ k : Fin n, nd k 0 = digestOf m.base.lf[k])
    (hsb : ∀ (k : Fin n) (t : ℕ) (ht : t < d), sb k t = digestOf m.paths[k][t]) :
    ForestGTP d m := by
  obtain rfl : pos = fun k => posN m.base.b[k] := funext hpos
  refine ⟨fun e i => valW (fun k => posN m.base.b[k]) nd sb (a - e) i,
    ⟨hbits, hc.mono, hT, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs i ⟨k, hk⟩
    subst hk
    show valW _ nd sb (a - (a - (s + 1))) _ = vtx (digestOf m.base.cfg) (valW _ nd sb (a - (a - s)) _)
      (valW _ nd sb (a - (a - s)) _)
    rw [show a - (a - (s + 1)) = s + 1 by omega, show a - (a - s) = s by omega]
    exact valW_cons hc hs k
  · intro k
    show valW _ nd sb (a - a) _ = _
    have := valW_node' hc (Nat.zero_le d) k
    simp only [pow_zero, Nat.div_one] at this
    rw [Nat.sub_self, this, hlf]
    rfl
  · intro k
    show _ = valW _ nd sb (a - (a - d)) _
    rw [show a - (a - d) = d by omega, valW_top hc k]
  · intro x hx t ht _ hno
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    simp only
    rw [getD_map_toList _ _ _ ht, show a - (d - t + (a - d)) = t by omega, ← hsb k t ht]
    exact (valW_sib hc ht k (fun j hj => hno _ (List.mem_ofFn.2 ⟨j, rfl⟩) hj)).symm

/-! ## 5. The push -/

theorem mono_of_succ {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ (k : ℕ) (hk : k + 1 < n), f ⟨k, by omega⟩ ≤ f ⟨k + 1, hk⟩) : Monotone f := by
  refine Merkle.GridRow.mono_of_prev fun k hk => ?_
  have := h (k.val - 1) (by omega)
  rw [show (⟨k.val - 1 + 1, _⟩ : Fin n) = k from Fin.ext (by simp; omega)] at this
  exact this

/-- Slots of a message, with `Live`'s facts, meet the forest guarantee. -/
theorem forestGTP_of_slots {n a T d : ℕ} (hd : d ≤ a) (m : OMsgP n a T d (F P))
    (s : Fin n → Slot a d (F P)) (hb : ∀ k, m.base.b[k] = (s k).b) (hl : ∀ k, m.base.lf[k] = (s k).lf)
    (hpa : ∀ k, m.paths[k] = (s k).sib) (hbits : ∀ k, BitsN (s k).b)
    (hh : ∀ k, (s k).Hashed (digestOf m.base.cfg))
    (hr : ∀ k, (s k).Rooted (fun t => digestOf m.base.R[t]))
    (hp : ∀ (k : ℕ) (hk : k + 1 < n), PairOK (s ⟨k, by omega⟩) (s ⟨k + 1, hk⟩)) :
    ForestGTP d m := by
  refine forestGTP_of_chain hd m (fun k => (s k).pos) (fun k t => (s k).nodeAt t)
    (fun k t => (s k).sibAt t) (fun k => by simp only [Slot.pos, hb]) (fun k => by rw [hb]; exact hbits k)
    ⟨mono_of_succ fun k hk => (hp k hk).le, fun k => hh k, fun k => ?_,
      fun k hk => ⟨(hp k hk).copy, (hp k hk).cross⟩⟩
    (fun k => (hr k).1) (fun k => by simp [Slot.nodeAt, hl]) (fun k t ht => by
      simp [Slot.sibAt, ht, hpa])
  obtain ⟨h, e⟩ := hr k
  show (s k).nodeAt d = Merkle.GridRowT.rootOfT m.base (place (s k) d)
  rw [e]
  simp [Merkle.GridRowT.rootOfT, h]
  rfl

/-- **`PushFact`**: an accepted row's `N`-slot message meets `ForestGTP` (no collision). -/
theorem push : PushFact := by
  intro N a T d r hd hr hm
  have hl := hr.live (hr.mult hm)
  exact forestGTP_of_slots hd r.msg (fun k => r.s[k]) (fun k => by simp [SlotRow.msg])
    (fun k => by simp [SlotRow.msg]) (fun k => by simp [SlotRow.msg]) hl.bits hl.hashed hl.rooted
    hl.pair

/-- **`PushOneFact`**: each slot's own 1-slot message meets `ForestGTP` (no neighbour needed). -/
theorem pushOne : PushOneFact := by
  intro N a T d r k hd hr hm
  have hl := hr.live (hr.mults k hm)
  refine forestGTP_of_slots hd (r.slotMsg k) (fun _ => r.s[k]) (fun j => ?_) (fun j => ?_)
    (fun j => ?_) (fun _ => hl.bits k) (fun _ => hl.hashed k) (fun _ => hl.rooted k)
    (fun j hj => absurd hj (by omega))
  all_goals rw [Fin.fin_one_eq_zero j]; rfl

/-! ## 6. Joining independent openings (route B) -/

theorem rootOfT_congr {a T n n' : ℕ} {m : Merkle.GridRowT.OMsgFT n a T (F P)}
    {m' : Merkle.GridRowT.OMsgFT n' a T (F P)} (h : m.R = m'.R) (x : ℕ) :
    Merkle.GridRowT.rootOfT m x = Merkle.GridRowT.rootOfT m' x := by
  unfold Merkle.GridRowT.rootOfT; rw [h]

/-- **`JoinFact`**: sorted 1-slot openings of one forest (one configuration, one root list) meet
`ForestGTP` as one message, or there is a vertex collision. -/
theorem join : JoinFact := by
  intro a T d cfg R ms hd hS hms hsort
  by_cases hnc : VertexCollision (digestOf cfg)
  · exact Or.inr hnc
  left
  have hG : ∀ k : Fin ms.length, ForestGTP d (ms.get k) := fun k => (hms _ (List.get_mem ms k)).2.2
  have hcf : ∀ k : Fin ms.length, (ms.get k).base.cfg = cfg := fun k => (hms _ (List.get_mem ms k)).1
  have hR : ∀ k : Fin ms.length, (ms.get k).base.R = R := fun k => (hms _ (List.get_mem ms k)).2.1
  choose V hV hP using hG
  have hf := fun k => one_facts (ms.get k) (V k) hd (hV k) (hP k)
  let pos : Fin ms.length → ℕ := fun k => posN (ms.get k).base.b[0]
  let nd : Fin ms.length → ℕ → ByteArray := fun k t => V k (a - t) (pos k / 2 ^ t)
  let sb : Fin ms.length → ℕ → ByteArray := fun k t => V k (a - t) (Octopus.sibOf (pos k / 2 ^ t))
  have hh : ∀ k, PathHashed (vtx (digestOf cfg)) d (nd k) (sb k) (fun t => pos k / 2 ^ t) := by
    intro k
    have := (hf k).1
    rw [hcf k] at this
    exact this
  have hsz : ∀ k, (nd k 0).size = 32 := by
    intro k
    show (V k (a - 0) (pos k / 2 ^ 0)).size = 32
    simp only [Nat.sub_zero, pow_zero, Nat.div_one]
    rw [(hf k).2.2.1]
    exact size_digestOf _
  have hssz : ∀ k, ∀ t < d, (sb k t).size = 32 := by
    intro k t ht
    show (V k (a - t) _).size = 32
    rw [(hf k).2.1 t ht]
    exact size_digestOf _
  have htop : ∀ k, nd k d = Merkle.GridRowT.rootOfT (joinOne cfg R ms).base (pos k / 2 ^ d) := by
    intro k
    show V k (a - d) _ = _
    rw [(hf k).2.2.2]
    exact rootOfT_congr ((hR k).trans rfl) _
  refine forestGTP_of_chain hd (joinOne cfg R ms) pos nd sb (fun k => by simp [joinOne, pos])
    (fun k => by simpa [joinOne] using (hV k).1 0)
    ⟨fun j k hjk => ?_, hh, htop, fun k hk => ?_⟩ (fun k => by simpa [pos] using (hV k).2.2.1 0)
    (fun k => by
      show V k (a - 0) (posN (ms.get k).base.b[0] / 2 ^ 0) = _
      simp only [Nat.sub_zero, pow_zero, Nat.div_one]
      rw [(hf k).2.2.1]
      simp [joinOne])
    (fun k t ht => by
      show V k (a - t) (Octopus.sibOf (posN (ms.get k).base.b[0] / 2 ^ t)) = _
      rw [(hf k).2.1 t ht]
      simp [joinOne])
  · rcases Nat.lt_or_eq_of_le (Fin.le_def.1 hjk) with h | h
    · have := List.pairwise_iff_getElem.1 hsort j.val k.val (by simp) (by simp) h
      simpa [pos] using this
    · rw [show j = k from Fin.ext h]
  · obtain ⟨c1, c2⟩ := pair_of_paths hS hnc (hh ⟨k, by omega⟩) (hh ⟨k + 1, hk⟩) (hsz _) (hsz _)
      (hssz _) (hssz _) (fun he => by rw [htop, htop, he])
    exact ⟨c1, c2⟩

/-- **`JoinFact` against the main disjunct** (route B, PLAN decision 13): with the premise that a
vertex collision is a BLAKE2b collision, the join holds or there is a BLAKE2b collision.
`Blake2bCollision` is a parameter here until 4.1's `Statement.lean` change lands; then pass 4.1's
`Blake2bCollision` and its vertex case. -/
theorem joinB {Blake2bCollision : Prop}
    (hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision)
    (a T d : ℕ) (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (ms : List (OMsgP 1 a T d (F P))) (hd : d ≤ a) (hS : VhSized (digestOf cfg))
    (hms : ∀ m ∈ ms, m.base.cfg = cfg ∧ m.base.R = R ∧ ForestGTP d m)
    (hsort : (ms.map fun m => posN m.base.b[0]).Pairwise (· ≤ ·)) :
    ForestGTP d (joinOne cfg R ms) ∨ Blake2bCollision :=
  (join a T d cfg R ms hd hS hms hsort).imp_right (hB _)

/-- The forest message of `n` independent 1-slot openings given as a function (the `Fin n` form of
`joinOne`: no length cast, so a reader's `N` pulls give an `OMsgP N …` directly). -/
def joinVec {n a T d : ℕ} (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (f : Fin n → OMsgP 1 a T d (F P)) : OMsgP n a T d (F P) :=
  ⟨⟨cfg, Vector.ofFn fun k => (f k).base.b[0], Vector.ofFn fun k => (f k).base.lf[0], R⟩,
    Vector.ofFn fun k => (f k).paths[0]⟩

/-- **`JoinFact` in `Fin n` form** (RC-2 2b): sorted 1-slot openings `f k` with one configuration and
one root list meet `ForestGTP` as one message `joinVec cfg R f`, or there is a vertex collision. -/
theorem joinF {n a T d : ℕ} (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (f : Fin n → OMsgP 1 a T d (F P)) (hd : d ≤ a) (hS : VhSized (digestOf cfg))
    (hcf : ∀ k, (f k).base.cfg = cfg) (hR : ∀ k, (f k).base.R = R) (hG : ∀ k, ForestGTP d (f k))
    (hsort : Monotone fun k => posN (f k).base.b[0]) :
    ForestGTP d (joinVec cfg R f) ∨ VertexCollision (digestOf cfg) := by
  by_cases hnc : VertexCollision (digestOf cfg)
  · exact Or.inr hnc
  left
  choose V hV hP using hG
  have hf := fun k => one_facts (f k) (V k) hd (hV k) (hP k)
  let pos : Fin n → ℕ := fun k => posN (f k).base.b[0]
  let nd : Fin n → ℕ → ByteArray := fun k t => V k (a - t) (pos k / 2 ^ t)
  let sb : Fin n → ℕ → ByteArray := fun k t => V k (a - t) (Octopus.sibOf (pos k / 2 ^ t))
  have hh : ∀ k, PathHashed (vtx (digestOf cfg)) d (nd k) (sb k) (fun t => pos k / 2 ^ t) := by
    intro k
    have := (hf k).1
    rw [hcf k] at this
    exact this
  have hsz : ∀ k, (nd k 0).size = 32 := by
    intro k
    show (V k (a - 0) (pos k / 2 ^ 0)).size = 32
    simp only [Nat.sub_zero, pow_zero, Nat.div_one]
    rw [(hf k).2.2.1]
    exact size_digestOf _
  have hssz : ∀ k, ∀ t < d, (sb k t).size = 32 := by
    intro k t ht
    show (V k (a - t) _).size = 32
    rw [(hf k).2.1 t ht]
    exact size_digestOf _
  have htop : ∀ k, nd k d = Merkle.GridRowT.rootOfT (joinVec cfg R f).base (pos k / 2 ^ d) := by
    intro k
    show V k (a - d) _ = _
    rw [(hf k).2.2.2]
    exact rootOfT_congr ((hR k).trans rfl) _
  refine forestGTP_of_chain hd (joinVec cfg R f) pos nd sb (fun k => by simp [joinVec, pos])
    (fun k => by simpa [joinVec] using (hV k).1 0)
    ⟨hsort, hh, htop, fun k hk => ?_⟩ (fun k => by simpa [pos] using (hV k).2.2.1 0)
    (fun k => by
      show V k (a - 0) (posN (f k).base.b[0] / 2 ^ 0) = _
      simp only [Nat.sub_zero, pow_zero, Nat.div_one]
      rw [(hf k).2.2.1]
      simp [joinVec])
    (fun k t ht => by
      show V k (a - t) (Octopus.sibOf (posN (f k).base.b[0] / 2 ^ t)) = _
      rw [(hf k).2.1 t ht]
      simp [joinVec])
  obtain ⟨c1, c2⟩ := pair_of_paths hS hnc (hh ⟨k, by omega⟩) (hh ⟨k + 1, hk⟩) (hsz _) (hsz _)
    (hssz _) (hssz _) (fun he => by rw [htop, htop, he])
  exact ⟨c1, c2⟩

/-- **`joinF` against the main disjunct** (route B): with the premise `VertexCollision →
Blake2bCollision` (a parameter until 4.1's `Statement.lean` lands on this branch). -/
theorem joinFB {Blake2bCollision : Prop}
    (hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision)
    {n a T d : ℕ} (cfg : Vector (F P) 32) (R : ProvableVector (fields 32) T (F P))
    (f : Fin n → OMsgP 1 a T d (F P)) (hd : d ≤ a)
    (hcf : ∀ k, (f k).base.cfg = cfg) (hR : ∀ k, (f k).base.R = R) (hG : ∀ k, ForestGTP d (f k))
    (hsort : Monotone fun k => posN (f k).base.b[0]) :
    ForestGTP d (joinVec cfg R f) ∨ Blake2bCollision :=
  (joinF cfg R f hd (vhSized _) hcf hR hG hsort).imp_right (hB _)

end FlashVerify.Lane.Head.MerkleGrid
