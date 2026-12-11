import FlashVerify.Tables.HeadDense
import FlashVerify.Tables.TokenRead
import OnBytes.Model.Calls

/-!
# The head layout is aligned

`place` (`OnBytes/Model/Calls.lean:100`) lays the segments of a call in power-of-two pieces:
`piecesBelow` takes the sizes 2^40 down to 1, and for each size `piecesOfSize` gives every segment
whose length has that bit one piece, at the next free column. So the offsets are aligned to the
piece size, and a segment's pieces come in decreasing size. `columnsOf` lists a segment's columns
piece by piece.

`blockAt_columnsOf`: the segment's column map satisfies `Dense.BlockAt` at every level, for every
V up to the segment's length; `aligned_columnsOf`: it is `Dense.Aligned`, so `Dense.dense_eq_rec`
applies (docs/tables-design.md B3).
-/

namespace FlashVerify.Tables.Align
open OnBytes.Model FlashVerify.Tables.Dense

/-! ## The pieces of one size -/

/-- The pieces of size 2^b that `piecesOfSize` gives segment s': one if its length has bit b, at an
offset that is the start plus a multiple of 2^b, and before the first free column after them. -/
theorem piecesOfSize_filter (b : ℕ) : ∀ (ns : List ℕ) (s off s' : ℕ),
    ∃ O j c, O = off + 2 ^ b * j ∧ (piecesOfSize b ns s off).2 = off + 2 ^ b * c ∧
      (s ≤ s' ∧ (ns.getD (s' - s) 0).testBit b → O + 2 ^ b ≤ (piecesOfSize b ns s off).2) ∧
      (piecesOfSize b ns s off).1.filter (fun p => p.1 == s') =
        if s ≤ s' ∧ (ns.getD (s' - s) 0).testBit b = true then [(s', b, O)] else []
  | [], s, off, s' => ⟨off, 0, 0, by simp, by simp [piecesOfSize], by simp, by simp [piecesOfSize]⟩
  | n :: ns, s, off, s' => by
    by_cases hb : n.testBit b = true
    · obtain ⟨O, j, c, hO, hc, hle, hf⟩ := piecesOfSize_filter b ns (s + 1) (off + 2 ^ b) s'
      have hP : piecesOfSize b (n :: ns) s off =
          ((s, b, off) :: (piecesOfSize b ns (s + 1) (off + 2 ^ b)).1,
            (piecesOfSize b ns (s + 1) (off + 2 ^ b)).2) := by
        simp [piecesOfSize, hb]
      by_cases hs : s' = s
      · subst hs
        refine ⟨off, 0, c + 1, by simp, by rw [hP, hc]; ring, ?_, ?_⟩
        · intro _; rw [hP, hc]; nlinarith [Nat.zero_le (2 ^ b * c)]
        · rw [hP, List.filter_cons_of_pos (by simp), hf, if_neg (by omega)]
          simp [hb]
      · refine ⟨O, j + 1, c + 1, by rw [hO]; ring, by rw [hP, hc]; ring, ?_, ?_⟩
        · intro h
          rw [hP]
          apply hle
          refine ⟨by omega, ?_⟩
          have e : s' - s = (s' - (s + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ] at h
          exact h.2
        · rw [hP, List.filter_cons_of_neg (by simp [Ne.symm hs]), hf]
          have e : s' - s = (s' - (s + 1)) + 1 ∨ s' < s := by omega
          rcases e with e | e
          · rw [e, List.getD_cons_succ]
            by_cases h1 : s + 1 ≤ s'
            · simp [h1, show s ≤ s' by omega]
            · omega
          · rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨O, j, c, hO, hc, hle, hf⟩ := piecesOfSize_filter b ns (s + 1) off s'
      have hP : piecesOfSize b (n :: ns) s off = piecesOfSize b ns (s + 1) off := by
        simp [piecesOfSize, hb]
      refine ⟨O, j, c, hO, by rw [hP, hc], ?_, ?_⟩
      · intro h
        rw [hP]
        apply hle
        by_cases hs : s' = s
        · subst hs; simp at h; exact absurd h hb
        · refine ⟨by omega, ?_⟩
          have e : s' - s = (s' - (s + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ] at h
          exact h.2
      · rw [hP, hf]
        by_cases hs : s' = s
        · subst hs; simp [hb]
        · have e : s' - s = (s' - (s + 1)) + 1 ∨ s' < s := by omega
          rcases e with e | e
          · rw [e, List.getD_cons_succ]
            by_cases h1 : s + 1 ≤ s'
            · simp [h1, show s ≤ s' by omega]
            · omega
          · rw [if_neg (by omega), if_neg (by omega)]

/-! ## All pieces of one segment -/

/-- The bits of n below k, the highest first. -/
def bitsBelow (n k : ℕ) : List ℕ := (List.range k).reverse.filter fun b => n.testBit b

theorem bitsBelow_succ (n k : ℕ) :
    bitsBelow n (k + 1) = if n.testBit k then k :: bitsBelow n k else bitsBelow n k := by
  unfold bitsBelow
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.filter_cons]

theorem mem_bitsBelow {n k b : ℕ} (h : b ∈ bitsBelow n k) : b < k ∧ n.testBit b = true := by
  unfold bitsBelow at h
  simp only [List.mem_filter, List.mem_reverse, List.mem_range] at h
  exact h

/-- **The pieces of segment s**: one for each bit b of its length below k, the highest first, at
an offset aligned to 2^b, ending before the first free column. -/
theorem piecesBelow_filter (L : List ℕ) (s : ℕ) : ∀ (k off : ℕ), off % 2 ^ k = 0 →
    ∃ O : ℕ → ℕ, (∀ b, b < k → O b % 2 ^ b = 0) ∧
      (∀ b ∈ bitsBelow (L.getD s 0) k, O b + 2 ^ b ≤ (piecesBelow L k off).2) ∧
      off ≤ (piecesBelow L k off).2 ∧
      (piecesBelow L k off).1.filter (fun p => p.1 == s) =
        (bitsBelow (L.getD s 0) k).map fun b => (s, b, O b)
  | 0, off, _ => ⟨fun _ => 0, fun b hb => by omega, by simp [bitsBelow], by simp [piecesBelow],
      by simp [piecesBelow, bitsBelow]⟩
  | k + 1, off, hoff => by
    obtain ⟨Ok, j, c, hO, hc, hle, hf⟩ := piecesOfSize_filter k L 0 off s
    have hoff' : off % 2 ^ k = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
        (Nat.dvd_of_mod_eq_zero hoff))
    have ha : (piecesOfSize k L 0 off).2 % 2 ^ k = 0 := by
      rw [hc, Nat.add_mul_mod_self_left, hoff']
    obtain ⟨O', hal, hle', hmono, hf'⟩ :=
      piecesBelow_filter L s k (piecesOfSize k L 0 off).2 ha
    have hP : piecesBelow L (k + 1) off =
        ((piecesOfSize k L 0 off).1 ++ (piecesBelow L k (piecesOfSize k L 0 off).2).1,
          (piecesBelow L k (piecesOfSize k L 0 off).2).2) := rfl
    have hsub : s - 0 = s := by omega
    rw [hsub] at hf hle
    refine ⟨fun b => if b = k then Ok else O' b, ?_, ?_, ?_, ?_⟩
    · intro b hb
      by_cases e : b = k
      · subst e; simp only [if_true]; rw [hO, Nat.add_mul_mod_self_left, hoff']
      · simp only [e, if_false]; exact hal b (by omega)
    · intro b hb
      rw [hP]
      rw [bitsBelow_succ] at hb
      by_cases e : b = k
      · subst e
        simp only [if_true]
        have ht : (L.getD s 0).testBit b = true := by
          by_cases h : (L.getD s 0).testBit b
          · exact h
          · rw [if_neg h] at hb; exact absurd (mem_bitsBelow hb).1 (by omega)
        have := hle ⟨by omega, ht⟩
        omega
      · simp only [e, if_false]
        have hb' : b ∈ bitsBelow (L.getD s 0) k := by
          by_cases h : (L.getD s 0).testBit k
          · rw [if_pos h] at hb
            rcases List.mem_cons.mp hb with h' | h'
            · exact absurd h' e
            · exact h'
          · rwa [if_neg h] at hb
        exact hle' b hb'
    · rw [hP]
      have : off ≤ (piecesOfSize k L 0 off).2 := by rw [hc]; omega
      exact le_trans this hmono
    · rw [hP, List.filter_append, hf, hf', bitsBelow_succ]
      have hmap : ((bitsBelow (L.getD s 0) k).map fun b => (s, b, O' b)) =
          (bitsBelow (L.getD s 0) k).map fun b => (s, b, if b = k then Ok else O' b) := by
        apply List.map_congr_left
        intro b hb
        rw [if_neg (by have := (mem_bitsBelow hb).1; omega)]
      by_cases h : (L.getD s 0).testBit k = true
      · rw [if_pos ⟨by omega, h⟩, if_pos h, hmap]; simp
      · rw [if_neg (fun hh => h hh.2), if_neg h, hmap]; simp

/-! ## The columns of a segment -/

/-- A segment's columns, piece by piece: for each bit b (the highest first), 2^b columns from O b. -/
def blocks (O : ℕ → ℕ) (bs : List ℕ) : List ℕ := bs.flatMap fun b => (List.range (2 ^ b)).map (· + O b)

theorem foldl_append_toList {α : Type} (f : α → Array ℕ) : ∀ (l : List α) (acc : Array ℕ),
    (l.foldl (fun a p => a ++ f p) acc).toList = acc.toList ++ l.flatMap fun p => (f p).toList
  | [], acc => by simp
  | p :: l, acc => by rw [List.foldl_cons, foldl_append_toList f l]; simp

theorem length_blocks (O : ℕ → ℕ) (bs : List ℕ) : (blocks O bs).length = (bs.map (2 ^ ·)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [blocks, List.flatMap_cons] at ih ⊢

/-- The sizes of a segment's pieces add up to its length (below 2^K). -/
theorem sum_bitsBelow (n : ℕ) : ∀ K : ℕ, ((bitsBelow n K).map (2 ^ ·)).sum = n % 2 ^ K
  | 0 => by simp [bitsBelow, Nat.mod_one]
  | K + 1 => by
    rw [bitsBelow_succ, Nat.mod_pow_succ]
    by_cases h : n.testBit K = true
    · rw [if_pos h, List.map_cons, List.sum_cons, sum_bitsBelow n K]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at h
      rw [h]; ring
    · rw [if_neg h, sum_bitsBelow n K]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at h
      have : n / 2 ^ K % 2 = 0 := by omega
      rw [this]; ring

theorem pairwise_bitsBelow (n K : ℕ) : (bitsBelow n K).Pairwise (· > ·) := by
  unfold bitsBelow
  refine List.Pairwise.sublist List.filter_sublist ?_
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range.imp id

/-- Strictly smaller powers of two add up to less than the next. -/
theorem sum_lt : ∀ (bs : List ℕ) (b : ℕ), bs.Pairwise (· > ·) → (∀ b' ∈ bs, b' < b) →
    (bs.map (2 ^ ·)).sum < 2 ^ b
  | [], b, _, _ => by simp
  | b' :: bs, b, hp, hb => by
    rw [List.pairwise_cons] at hp
    have h1 := sum_lt bs b' hp.2 hp.1
    have h2 : b' < b := hb b' (by simp)
    have h3 : 2 ^ (b' + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h2
    rw [pow_succ] at h3
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **Blocks of 2^(k+1) entries.** In pieces of decreasing size at aligned offsets, an aligned
block of 2^(k+1) entries lies inside one piece: its first column is a multiple of 2^(k+1) and its
second half starts 2^k columns later. -/
theorem block_entry (O : ℕ → ℕ) : ∀ (bs : List ℕ), bs.Pairwise (· > ·) →
    (∀ b ∈ bs, O b % 2 ^ b = 0) → ∀ (k x : ℕ), x % 2 ^ (k + 1) = 0 →
    x + 2 ^ (k + 1) ≤ (bs.map (2 ^ ·)).sum →
    (blocks O bs).getD x 0 % 2 ^ (k + 1) = 0 ∧
      (blocks O bs).getD (x + 2 ^ k) 0 = (blocks O bs).getD x 0 + 2 ^ k
  | [], _, _, k, x, _, hS => by simp at hS
  | b :: bs, hp, hO, k, x, hx, hS => by
    have hp' := List.pairwise_cons.mp hp
    have hS' := sum_lt bs b hp'.2 hp'.1
    simp only [List.map_cons, List.sum_cons] at hS
    have hk2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have hbk : k + 1 ≤ b := by
      by_contra hc
      have : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 hbk
    have hOb : 2 ^ (k + 1) ∣ O b :=
      Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero (hO b (by simp)))
    have hlen : ((List.range (2 ^ b)).map (· + O b)).length = 2 ^ b := by simp
    have hcons : blocks O (b :: bs) = (List.range (2 ^ b)).map (· + O b) ++ blocks O bs := by
      simp [blocks, List.flatMap_cons]
    rw [hcons]
    by_cases hlt : x < 2 ^ b
    · obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hx
      obtain ⟨d, hd⟩ := hdvd
      have hle : x + 2 ^ (k + 1) ≤ 2 ^ b := by
        rw [ha, hd] at hlt ⊢
        have : a < d := Nat.lt_of_mul_lt_mul_left hlt
        nlinarith
      rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      refine ⟨?_, by ring⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero hx) hOb)
    · have hx' : (x - 2 ^ b) % 2 ^ (k + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hx) hdvd)
      obtain ⟨h1, h2⟩ := block_entry O bs hp'.2 (fun b' hb' => hO b' (by simp [hb']))
        k (x - 2 ^ b) hx' (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hlen]
      rw [show x + 2 ^ k - 2 ^ b = x - 2 ^ b + 2 ^ k by omega]
      exact ⟨h1, h2⟩

/-- Every column of the pieces lies before the first free column. -/
theorem blocks_lt (O : ℕ → ℕ) (bs : List ℕ) (M : ℕ) (hM : ∀ b ∈ bs, O b + 2 ^ b ≤ M) (x : ℕ)
    (hx : x < (blocks O bs).length) : (blocks O bs).getD x 0 < M := by
  rw [List.getD_eq_getElem _ _ hx]
  have hm := List.getElem_mem hx
  unfold blocks at hm
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hm
  obtain ⟨b, hb, i, hi, he⟩ := hm
  have e : (blocks O bs)[x] = i + O b := by rw [he]; rfl
  rw [e]
  have := hM b hb
  omega

theorem array_getD (a : Array ℕ) (v : ℕ) : a.getD v 0 = a.toList.getD v 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- **The columns of segment s** (of the lengths L, its length below 2^41) are the pieces' blocks. -/
theorem columnsOf_toList (L : List ℕ) (s : ℕ) (hn : L.getD s 0 < 2 ^ (topBit + 1)) :
    ∃ O : ℕ → ℕ, (∀ b, b < topBit + 1 → O b % 2 ^ b = 0) ∧
      (∀ b ∈ bitsBelow (L.getD s 0) (topBit + 1), O b + 2 ^ b ≤ (piecesBelow L (topBit + 1) 0).2) ∧
      (columnsOf (piecesBelow L (topBit + 1) 0).1 s (L.getD s 0)).toList =
        blocks O (bitsBelow (L.getD s 0) (topBit + 1)) := by
  obtain ⟨O, hal, hle, -, hf⟩ := piecesBelow_filter L s (topBit + 1) 0 (by simp)
  refine ⟨O, hal, hle, ?_⟩
  have hlaid : ((((piecesBelow L (topBit + 1) 0).1.filter fun p => p.1 == s).foldl
      (fun a p => a ++ (Array.range (2 ^ p.2.1)).map (· + p.2.2)) (#[] : Array ℕ)).toList) =
      blocks O (bitsBelow (L.getD s 0) (topBit + 1)) := by
    rw [hf, foldl_append_toList, List.flatMap_map]
    simp [blocks]
  have hsize : (blocks O (bitsBelow (L.getD s 0) (topBit + 1))).length = L.getD s 0 := by
    rw [length_blocks, sum_bitsBelow, Nat.mod_eq_of_lt hn]
  unfold columnsOf
  simp only [Array.toList_append, hlaid, Array.toList_replicate]
  rw [← Array.length_toList, hlaid, hsize, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- **The layout is aligned at every level**: the column map of a segment of length n < 2^41
satisfies `BlockAt` for every V ≤ n and every level k. -/
theorem blockAt_columnsOf (L : List ℕ) (s : ℕ) (hn : L.getD s 0 < 2 ^ (topBit + 1)) (V : ℕ)
    (hV : V ≤ L.getD s 0) (k : ℕ) :
    BlockAt (fun v => (columnsOf (piecesBelow L (topBit + 1) 0).1 s (L.getD s 0)).getD v 0) V k := by
  obtain ⟨O, hal, -, ht⟩ := columnsOf_toList L s hn
  intro w hw
  simp only [array_getD, ht]
  have hS : ((bitsBelow (L.getD s 0) (topBit + 1)).map (2 ^ ·)).sum = L.getD s 0 := by
    rw [sum_bitsBelow, Nat.mod_eq_of_lt hn]
  have hle : 2 ^ (k + 1) * w + 2 ^ (k + 1) ≤ V := by
    have := Nat.mul_div_le V (2 ^ (k + 1))
    have h2 : 2 ^ (k + 1) * (w + 1) ≤ 2 ^ (k + 1) * (V / 2 ^ (k + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_comm] at this
    nlinarith
  exact block_entry O _ (pairwise_bitsBelow _ _)
    (fun b hb => hal b (mem_bitsBelow hb).1) k _ (by simp) (by rw [hS]; omega)

theorem aligned_columnsOf (L : List ℕ) (s : ℕ) (hn : L.getD s 0 < 2 ^ (topBit + 1)) (V : ℕ)
    (hV : V ≤ L.getD s 0) (Lv : ℕ) :
    Aligned Lv (fun v => (columnsOf (piecesBelow L (topBit + 1) 0).1 s (L.getD s 0)).getD v 0) V :=
  aligned_of_blocks Lv _ V fun k _ => blockAt_columnsOf L s hn V hV k

/-- The columns lie before the first free column. -/
theorem columnsOf_lt (L : List ℕ) (s : ℕ) (hn : L.getD s 0 < 2 ^ (topBit + 1)) (v : ℕ)
    (hv : v < L.getD s 0) :
    (columnsOf (piecesBelow L (topBit + 1) 0).1 s (L.getD s 0)).getD v 0 <
      (piecesBelow L (topBit + 1) 0).2 := by
  obtain ⟨O, -, hle, ht⟩ := columnsOf_toList L s hn
  rw [array_getD, ht]
  refine blocks_lt O _ _ hle v ?_
  rw [length_blocks, sum_bitsBelow, Nat.mod_eq_of_lt hn]
  exact hv

/-! ## The segments of a call that `place` lays -/

/-- A segment of a placed call: its length and its columns, by its number s. -/
theorem place_seg {name kind : String} {asks : List SegAsk} {fl : ℕ} {g : Seg}
    (hg : g ∈ (place name kind asks fl).segs) : ∃ s,
      g.n = (asks.map (·.2.1)).getD s 0 ∧
      g.pos = columnsOf (piecesBelow (asks.map (·.2.1)) (topBit + 1) 0).1 s
        ((asks.map (·.2.1)).getD s 0) := by
  simp only [place, List.mem_map] at hg
  obtain ⟨⟨a, s⟩, hx, rfl⟩ := hg
  rw [List.mem_zipIdx_iff_getElem?] at hx
  have e : (asks.map (·.2.1)).getD s 0 = a.2.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hx]; rfl
  exact ⟨s, e.symm, by rw [e]⟩

/-- `ceilLog2` bounds (copied from upstream `OnBytes.Slice.le_two_pow_ceilLog2'`,
SwitchPlacesLaws.lean:321, unbuilt). -/
theorem le_two_pow_ceilLog2 (n : ℕ) : n ≤ 2 ^ OnBytes.ceilLog2 n := by
  unfold OnBytes.ceilLog2
  split
  · simpa using ‹_›
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- The call's 2^lJ columns hold all its pieces. -/
theorem place_cols (name kind : String) (asks : List SegAsk) (fl : ℕ) :
    (piecesBelow (asks.map (·.2.1)) (topBit + 1) 0).2 ≤ 2 ^ (place name kind asks fl).lJ := by
  simp only [place]
  exact le_trans (le_two_pow_ceilLog2 _) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))

/-- **The head's dense term, level by level.** For a segment g of a placed call (length below
2^41), V ≤ its length, and z the call's column point (lJ coordinates): the dense sum of the public
weights `ew[v] = eqTab(z)[pos v]` (the body of `ewOf`, `OnBytes/Model/HeadForms.lean:56`) against
eqW mx X is `denseRec`, for every number of levels Lv ≤ lJ, mx. -/
theorem head_dense {name kind : String} {asks : List SegAsk} {fl : ℕ} {g : Seg}
    (hg : g ∈ (place name kind asks fl).segs) (hn : g.n < 2 ^ (topBit + 1)) (V : ℕ) (hV : V ≤ g.n)
    (z : Array OnBytes.E) (hz : z.size = (place name kind asks fl).lJ) (mx : ℕ)
    (X : ℕ → Cb.Gl.E) (Lv : ℕ) (hL : Lv ≤ z.size) (hLx : Lv ≤ mx) :
    ∑ v ∈ Finset.range V,
        OnBytes.Slice.readV (g.pos.map fun p => (OnBytes.Model.eqTab z).getD p OnBytes.zeroE) v *
          OnBytes.Slice.eqW mx X v =
      denseRec Lv z.size mx (fun j => OnBytes.Slice.readL z.toList.reverse j)
        X (fun v => g.pos.getD v 0) V := by
  obtain ⟨s, hgn, hpos⟩ := place_seg hg
  rw [hgn] at hn hV
  have hal := aligned_columnsOf _ s hn V hV Lv
  rw [← hpos] at hal
  rw [← dense_eq_rec Lv z.size mx _ X _ V hL hLx hal]
  unfold dense
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvV : v < (asks.map (·.2.1)).getD s 0 := by have := Finset.mem_range.mp hv; omega
  obtain ⟨O, -, -, ht⟩ := columnsOf_toList _ s hn
  have hsize : g.pos.size = (asks.map (·.2.1)).getD s 0 := by
    rw [hpos, ← Array.length_toList, ht, length_blocks, sum_bitsBelow, Nat.mod_eq_of_lt hn]
  have hlt : g.pos.getD v 0 < 2 ^ z.size := by
    rw [hz, hpos]
    exact lt_of_lt_of_le (columnsOf_lt _ s hn v hvV) (place_cols name kind asks fl)
  congr 1
  rw [← TokenRead.readV_eqTab z _ hlt]
  unfold OnBytes.Slice.readV
  congr 1
  have hvs : v < g.pos.size := by omega
  have e1 : g.pos.getD v 0 = g.pos[v] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hvs, Option.getD_some]
  have e2 : (g.pos.map fun p => (OnBytes.Model.eqTab z).getD p OnBytes.zeroE).getD v OnBytes.zeroE =
      (OnBytes.Model.eqTab z).getD g.pos[v] OnBytes.zeroE := by
    rw [Array.getD_eq_getD_getElem? (xs := g.pos.map _), Array.getElem?_map,
      Array.getElem?_eq_getElem hvs, Option.map_some, Option.getD_some]
  rw [e2, e1]

end FlashVerify.Tables.Align
