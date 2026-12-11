/-
FlashVerify/Merkle/Walk.lean: from a consistent valuation of the vertices on the opened paths to
FlashProve's walk through a Merkle opening (format rule R7.10). Design: docs/merkle-design.md.

FlashProve proves the walk equal to the library's pruned walk `Octopus.octF`
(`Run.WalkTie.walk_full`). Here: the converse direction that a circuit needs.
  `Cons hN V d js`: V (depth ↦ place ↦ value) is consistent on the walk from the level js at depth
    d up to the root: each parent is hN of its two children's values.
  `octF_of_cons` (T1): then `octF` on the leaves' values and the given digests read from V at
    `sibs d js` ends in the values of V at the root level.
-/
import Run.WalkTieProofs
import Run.WalkPaths
import Fmt.Rules6Laws
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.Sort

namespace FlashVerify.Merkle
open Octopus Run.WalkTie

section
variable {D : Type} [Inhabited D] (hN : D → D → D)

/-- V is consistent on the walk from the level js (at depth d) up to the root. -/
def Cons (V : ℕ → ℕ → D) : ℕ → List ℕ → Prop
  | 0, _ => True
  | d + 1, js =>
    (∀ i ∈ up js, V d i = hN (V (d + 1) (2 * i)) (V (d + 1) (2 * i + 1))) ∧ Cons V d (up js)

omit [Inhabited D] in
/-- A parent's value from a vertex i and its sibling's value. -/
theorem lone_cons (V : ℕ → ℕ → D) (d i : ℕ)
    (h : V d (i / 2) = hN (V (d + 1) (2 * (i / 2))) (V (d + 1) (2 * (i / 2) + 1))) :
    loneF hN i (V (d + 1) i) (V (d + 1) (sibOf i)) = V d (i / 2) := by
  rw [h]; unfold loneF sibOf
  by_cases hi : i % 2 = 0
  · rw [if_pos hi, if_pos hi, show 2 * (i / 2) = i by omega]
  · rw [if_neg hi, if_neg hi, show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega]

/-- One level of the pruned walk on a consistent valuation. -/
theorem stepF_cons (V : ℕ → ℕ → D) (d : ℕ) :
    ∀ (js : List ℕ) (e : List D),
      (∀ i ∈ up js, V d i = hN (V (d + 1) (2 * i)) (V (d + 1) (2 * i + 1))) →
      stepF hN js (js.map (V (d + 1))) ((sibs1 (d + 1) js).map (fun p => V p.1 p.2) ++ e) =
        (up js).map (V d)
  | [], _, _ => rfl
  | [i], e, hc => by
    have h := hc (i / 2) (by simp [up])
    show [loneF hN i _ _] = [V d (i / 2)]
    simp only [List.map_cons, List.map_nil, List.headD_cons, sibs1, List.cons_append]
    rw [lone_cons hN V d i h]
  | i :: j :: l, e, hc => by
    by_cases hs : sib i j
    · have hu : up (i :: j :: l) = i / 2 :: up l := by simp [up, hs]
      rw [hu] at hc
      have ih := stepF_cons V d l e (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      have h := hc (i / 2) List.mem_cons_self
      have e1 : stepF hN (i :: j :: l) ((i :: j :: l).map (V (d + 1)))
            ((sibs1 (d + 1) (i :: j :: l)).map (fun p => V p.1 p.2) ++ e) =
          hN (V (d + 1) i) (V (d + 1) j) ::
            stepF hN l (l.map (V (d + 1))) ((sibs1 (d + 1) l).map (fun p => V p.1 p.2) ++ e) := by
        simp only [stepF, stepC, List.map_cons, sibs1, if_pos hs]
        rfl
      rw [e1, ih, hu, List.map_cons, h]
      obtain ⟨h1, rfl⟩ := hs
      rw [show 2 * (i / 2) = i by omega]
    · have hu : up (i :: j :: l) = i / 2 :: up (j :: l) := by simp [up, hs]
      rw [hu] at hc
      have ih := stepF_cons V d (j :: l) e (fun k hk => hc k (List.mem_cons_of_mem _ hk))
      have h := hc (i / 2) List.mem_cons_self
      have e1 : stepF hN (i :: j :: l) ((i :: j :: l).map (V (d + 1)))
            ((sibs1 (d + 1) (i :: j :: l)).map (fun p => V p.1 p.2) ++ e) =
          loneF hN i (V (d + 1) i) (V (d + 1) (sibOf i)) ::
            stepF hN (j :: l) ((j :: l).map (V (d + 1)))
              ((sibs1 (d + 1) (j :: l)).map (fun p => V p.1 p.2) ++ e) := by
        simp only [stepF, stepC, List.map_cons, sibs1, if_neg hs]
        rfl
      rw [e1, ih, hu, List.map_cons, lone_cons hN V d i h]

/-- T1: the pruned walk on a consistent valuation ends in the valuation's root level. -/
theorem octF_of_cons (V : ℕ → ℕ → D) :
    ∀ (d : ℕ) (js : List ℕ), Cons hN V d js →
      octF hN d js (js.map (V d)) ((sibs d js).map fun p => V p.1 p.2) = (upN d js).map (V 0)
  | 0, _, _ => rfl
  | d + 1, js, ⟨hc, hrest⟩ => by
    show octF hN d (up js) (stepF hN js _ _) (List.drop (need1 js) _) = _
    simp only [sibs, List.map_append]
    rw [stepF_cons hN V d js _ hc,
      List.drop_left' (by rw [List.length_map, length_sibs1])]
    exact octF_of_cons V d (up js) hrest

end

/-! ### T2: the reader of an opening -/

/-- After a levels, a list below 2^(a + d) has its numbers below 2^d. -/
theorem upN_lt : ∀ (t d : ℕ) (xs : List ℕ), (∀ x ∈ xs, x < 2 ^ (t + d)) →
    ∀ y ∈ upN t xs, y < 2 ^ d
  | 0, d, xs, h, y, hy => by simpa using h y hy
  | t + 1, d, xs, h, y, hy => by
    refine upN_lt t d (up xs) (fun x hx => ?_) y hy
    obtain ⟨k, hk, rfl⟩ := mem_up xs x hx
    have := h k hk
    rw [show t + 1 + d = (t + d) + 1 by omega, pow_succ] at this
    omega

/-- A list that `Fmt.listOK` accepts climbs to the root, place 0. -/
theorem upN_listOK (a : ℕ) (xs : List ℕ) (h : Fmt.listOK a xs = true) : upN a xs = [0] := by
  have h1 := listOK_one a xs h
  have h2 := upN_lt a 0 xs (by simpa using (listOK_spec a xs h).2.2)
  match e : upN a xs, h1 with
  | [y], _ =>
    have : y < 1 := by simpa using h2 y (by rw [e]; exact List.mem_singleton_self y)
    rw [show y = 0 by omega]

/-- T2: if the valuation V is consistent on the walk of xs, the leaves' values are the reader's
own leaf hashes, and the bytes at i read as the columns and salts cs and the given digests that V
has at the places `sibs sh.a xs`, then the reader of the opening returns these columns, salts and
digests, the root V 0 0, the record of the walk (`metAll`, `noteAll`) and the byte behind. Generic
in the hash function h (in the verifier: `Fmt.HO Fmt.oracle`). -/
theorem readOpeningW_of_cons (h : ℕ → ℕ → ℕ → ByteArray → ByteArray → ByteArray)
    (cfg : ByteArray) (f : Fmt.Fld) (salt : ℕ) (sh : Fmt.Shape) (start : ByteArray)
    (xs : List ℕ) (cs : List (List UInt64 × ByteArray)) (V : ℕ → ℕ → ByteArray)
    (b : ByteArray) (i next : ℕ)
    (hok : Fmt.listOK sh.a xs = true) (hsl : Fmt.saltLenOK salt = true)
    (hlen : cs.length = xs.length)
    (hleaf : xs.map (V sh.a) = leafV h sh start xs cs)
    (hcons : Cons (fun l r => h 166 0 0 cfg (l ++ r)) V sh.a xs)
    (hrd : Fmt.rdOpening f salt sh xs b i =
      some ((cs, (sibs sh.a xs).map fun p => V p.1 p.2), next)) :
    Fmt.readOpeningW (m := Id) h cfg f salt sh start xs b i =
      some ⟨cs.map (·.1), cs.map (·.2), (sibs sh.a xs).map (fun p => V p.1 p.2), V 0 0,
        metAll (fun l r => h 166 0 0 cfg (l ++ r)) sh.a xs (xs.map (V sh.a))
            ((sibs sh.a xs).map fun p => V p.1 p.2) ++
          noteAll sh.a xs ((sibs sh.a xs).map fun p => V p.1 p.2), next⟩ := by
  have hu := listOK_one sh.a xs hok
  have hw := walk_full (fun l r => h 166 0 0 cfg (l ++ r)) sh.a xs (xs.map (V sh.a))
    ((sibs sh.a xs).map fun p => V p.1 p.2) [] [] (List.length_map _)
    (by rw [List.length_map, length_sibs]) hu
  rw [octF_of_cons _ V sh.a xs hcons, upN_listOK sh.a xs hok] at hw
  unfold Fmt.readOpeningW
  rw [if_pos (by rw [hok, hsl]; rfl), hrd]
  show (Fmt.walkW (m := Id) (fun _ _ l r => h 166 0 0 cfg (l ++ r)) Fmt.takeGiven sh.a
      (Fmt.leavesW (m := Id) h sh start xs cs) ((sibs sh.a xs).map fun p => V p.1 p.2, []) []).map
        (fun r => (⟨cs.map (·.1), cs.map (·.2), (sibs sh.a xs).map fun p => V p.1 p.2, r.1,
          r.2.2 ++ r.2.1.2, next⟩ : Fmt.OpenOut)) = _
  rw [leaves_id h sh start xs cs hlen, ← hleaf, hw]
  simp only [Option.map_some, List.map_cons, List.map_nil, List.headD_cons, List.append_nil]

/-! ### T3: list facts -/

theorem pairwise_lt_dedup {ys : List ℕ} (hs : ys.Pairwise (· ≤ ·)) :
    ys.dedup.Pairwise (· < ·) :=
  ((hs.sublist (List.dedup_sublist ys)).and (List.nodup_dedup ys)).imp
    fun h => lt_of_le_of_ne h.1 h.2

/-- T3a: the verifier's list of positions is the sorted slots without repeats. -/
theorem listOf_eq {ys l : List ℕ} (hs : ys.Pairwise (· ≤ ·)) (hp : ys.Perm l) :
    Fmt.listOf l = ys.destutter (· ≠ ·) := by
  rw [hs.destutter_eq_dedup]
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Fmt.listOf_incr l) (pairwise_lt_dedup hs)
    fun x => ?_
  rw [Fmt.listOf_mem, List.mem_dedup, hp.mem_iff]

/-- Every half of a member is in `up`. -/
theorem half_mem_up : ∀ (js : List ℕ), ∀ k ∈ js, k / 2 ∈ up js
  | [], _, hk => by cases hk
  | [i], k, hk => by rw [List.mem_singleton.1 hk]; simp [up]
  | i :: j :: l, k, hk => by
    by_cases hs : sib i j
    · have hu : up (i :: j :: l) = i / 2 :: up l := by simp [up, hs]
      rw [hu]
      rcases List.mem_cons.1 hk with rfl | hk
      · exact List.mem_cons_self
      rcases List.mem_cons.1 hk with rfl | hk
      · obtain ⟨h1, rfl⟩ := hs
        rw [show (i + 1) / 2 = i / 2 by omega]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (half_mem_up l k hk)
    · have hu : up (i :: j :: l) = i / 2 :: up (j :: l) := by simp [up, hs]
      rw [hu]
      rcases List.mem_cons.1 hk with rfl | hk
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (half_mem_up (j :: l) k hk)

/-- One level: the parents of the sorted slots without repeats are the halves without repeats. -/
theorem up_destutter {ys : List ℕ} (hs : ys.Pairwise (· ≤ ·)) :
    up (ys.destutter (· ≠ ·)) = (ys.map (· / 2)).destutter (· ≠ ·) := by
  have hm : (ys.map (· / 2)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (hs.imp fun h => Nat.div_le_div_right h)
  rw [hs.destutter_eq_dedup, hm.destutter_eq_dedup]
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (pairwise_up _ (pairwise_lt_dedup hs))
    (pairwise_lt_dedup hm) fun x => ?_
  rw [List.mem_dedup, List.mem_map]
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := mem_up _ x hx
    exact ⟨k, List.mem_dedup.1 hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact half_mem_up _ k (List.mem_dedup.2 hk)

/-- T3b: the walk's level t levels above the leaves is the slots' ancestors without repeats. -/
theorem upN_destutter : ∀ (t : ℕ) {ys : List ℕ}, ys.Pairwise (· ≤ ·) →
    upN t (ys.destutter (· ≠ ·)) = (ys.map (· / 2 ^ t)).destutter (· ≠ ·)
  | 0, ys, _ => by simp [upN]
  | t + 1, ys, hs => by
    have hm : (ys.map (· / 2)).Pairwise (· ≤ ·) :=
      List.pairwise_map.2 (hs.imp fun h => Nat.div_le_div_right h)
    show upN t (up (ys.destutter (· ≠ ·))) = _
    rw [up_destutter hs, upN_destutter t hm, List.map_map]
    congr 2
    funext k
    simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ']

/-- T3c: on a strictly increasing level, the given digests stand for the siblings that are not on
the level, in the level's order. -/
theorem sibs1_filter (d : ℕ) : ∀ {js : List ℕ}, js.Pairwise (· < ·) →
    sibs1 d js = (js.filter fun i => decide (sibOf i ∉ js)).map fun i => (d, sibOf i)
  | [], _ => rfl
  | [i], _ => by
    have : sibOf i ≠ i := sibOf_ne i
    simp [sibs1, this]
  | i :: j :: l, hp => by
    have hij : i < j := (List.pairwise_cons.1 hp).1 j List.mem_cons_self
    have hpj : (j :: l).Pairwise (· < ·) := (List.pairwise_cons.1 hp).2
    have hjl : ∀ k ∈ l, j < k := (List.pairwise_cons.1 hpj).1
    by_cases hs : sib i j
    · obtain ⟨he, rfl⟩ := hs
      have hpl : l.Pairwise (· < ·) := (List.pairwise_cons.1 hpj).2
      rw [sibs1, if_pos ⟨he, rfl⟩, sibs1_filter d hpl]
      have hi : sibOf i = i + 1 := by unfold sibOf; rw [if_pos he]
      have hj : sibOf (i + 1) = i := by unfold sibOf; rw [if_neg (by omega)]; rfl
      rw [List.filter_cons_of_neg (a := i) (by simp [hi]),
        List.filter_cons_of_neg (a := i + 1) (by simp [hj])]
      refine congrArg (List.map _) (List.filter_congr fun k hk => ?_)
      have hk1 := hjl k hk
      have : sibOf k ≠ i ∧ sibOf k ≠ i + 1 := by unfold sibOf; split <;> omega
      simp [this.1, this.2]
    · rw [sibs1, if_neg hs, sibs1_filter d hpj]
      have hi : sibOf i ∉ i :: j :: l := by
        intro hm
        rcases List.mem_cons.1 hm with h1 | hm
        · exact sibOf_ne i h1
        rcases List.mem_cons.1 hm with h1 | hm
        · unfold sibOf at h1; split at h1
          · exact hs ⟨by assumption, h1.symm⟩
          · omega
        · have := hjl _ hm; unfold sibOf at this; split at this <;> omega
      rw [List.filter_cons_of_pos (a := i) (by simpa using hi), List.map_cons]
      refine congrArg (List.cons _) (congrArg (List.map _) (List.filter_congr fun k hk => ?_))
      have hk1 : j ≤ k := by
        rcases List.mem_cons.1 hk with rfl | hk
        · exact le_refl _
        · exact le_of_lt (hjl k hk)
      have : sibOf k ≠ i := by
        unfold sibOf; split
        · omega
        · intro h1
          exact hs ⟨by omega, by omega⟩
      simp [this]

end FlashVerify.Merkle
