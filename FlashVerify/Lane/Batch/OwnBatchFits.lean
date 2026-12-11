-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Johnson.Desc.Means.Says
import Johnson.Desc.Means.Blocks
import Johnson.Desc.Means.Sum
import Johnson.Desc.Own.BatchAgree

/-!
# Batching totality without an upstream `Honest` import

Adapted from upstream's `Means/Layout.lean`, `Means/Lays.lean`,
`Means/Combine.lean`, and `K10/Honest/RowFits.lean:465-469`.
Only the shape and totality chain is copied. In particular, importing
`Means.Combine` would import `Ior.Honest` through `Slice.ProgCodes`.
The small logarithm bound below replaces the only use of `ProgCodes`.

`fits_of_rowIn'` has the statement of `OwnBatch.fits_of_rowIn`, with
`OwnBatch.Fits` unfolded. Importing `OwnBatch` here would reintroduce the
dependency this file removes and make the caller's replacement import cyclic.
The caller can use this theorem directly at the original `Fits` type.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.OwnBatchFits

open OnBytes OnBytes.Means VerifiableInference.Desc

/-- Upstream `Slice.ProgCodes.lean:120`, without that module's imports. -/
theorem ceilLog2_eq (n : Nat) : ceilLog2 n = if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1 := rfl

/-- Upstream `Slice.ProgCodes.lean:123`. -/
theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  rw [ceilLog2_eq]
  by_cases h : n ≤ 1
  · rw [if_pos h, pow_zero]
    exact h
  · rw [if_neg h]
    have hlt : n - 1 < 2 ^ ((n - 1).log2 + 1) := Nat.lt_log2_self
    omega

/-! ## Layout facts (upstream `Means/Layout.lean:28-291`) -/

/-- The sizes that the layout hands to layBlocks: for each member its number of row bits, if it has
the table and the table is folded with the group's. -/
def sizesOf (S : Statement) (G : Group) (part : Part) : Array (Option Nat) :=
  (Array.range G.members.size).map fun i =>
    let o := G.members.getD i noId
    if S.has o part && !(part == .main && G.kept.getD i false) then some (S.rowBits o part)
    else none

/-- The layout of a group. -/
def layoutOf (S : Statement) (G : Group) : GroupLayout :=
  { k := max (max (ceilLog2 (layBlocks (sizesOf S G .main)).2)
      (ceilLog2 (layBlocks (sizesOf S G .mask)).2)) 1
    h := ceilLog2 (layBlocks (sizesOf S G .mask)).2
    logEll := (S.codes.base.getD G.code default).logEll
    logEllZk := (S.codes.mask.getD G.maskCode default).logEll
    members := G.members
    kept := G.kept
    mainFirst := (layBlocks (sizesOf S G .main)).1
    maskFirst := (layBlocks (sizesOf S G .mask)).1 }

/-- Statement.layout gives layoutOf. -/
theorem layout_eq (S : Statement) (g : Nat) (G : Group) (hG : S.groups[g]? = some G) :
    S.layout g = some (layoutOf S G) := by
  unfold Statement.layout
  rw [hG]
  rfl

theorem getD_map_range (f : Nat → Option Nat) (n i : Nat) :
    ((Array.range n).map f).getD i none = if i < n then f i else none := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split <;> rfl

/-- A member has a size just if it has the table and the table is folded. -/
theorem sizesOf_some {S : Statement} {G : Group} {part : Part} {i a : Nat}
    (h : (sizesOf S G part).getD i none = some a) :
    i < G.members.size ∧ S.has (G.members.getD i noId) part = true ∧
      (part = .main → G.kept.getD i false = false) ∧
      a = S.rowBits (G.members.getD i noId) part := by
  unfold sizesOf at h
  rw [getD_map_range] at h
  by_cases hi : i < G.members.size
  · rw [if_pos hi] at h
    change (if (S.has (G.members.getD i noId) part &&
      !(part == .main && G.kept.getD i false)) = true then
        some (S.rowBits (G.members.getD i noId) part) else none) = some a at h
    by_cases hc : (S.has (G.members.getD i noId) part &&
        !(part == .main && G.kept.getD i false)) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        ne_eq] at hc
      refine ⟨hi, hc.1, ?_, (Option.some.inj h).symm⟩
      intro hp
      rcases hc.2 with c | c
      · exact absurd hp c
      · exact c
    · rw [if_neg hc] at h
      cases h
  · rw [if_neg hi] at h
    cases h

@[inherit_doc sizesOf_some]
theorem sizesOf_of {S : Statement} {G : Group} {part : Part} {i : Nat} (hi : i < G.members.size)
    (hh : S.has (G.members.getD i noId) part = true)
    (hk : part = .main → G.kept.getD i false = false) :
    (sizesOf S G part).getD i none = some (S.rowBits (G.members.getD i noId) part) := by
  unfold sizesOf
  rw [getD_map_range, if_pos hi]
  dsimp only
  rw [if_pos]
  rw [hh, Bool.true_and]
  cases part with
  | main => rw [hk rfl]; rfl
  | mask => rfl

/-- The place of a member. -/
theorem find_some {L : GroupLayout} {o i : Nat} (h : L.find o = some i) :
    i < L.members.size ∧ L.members.getD i noId = o := by
  unfold GroupLayout.find at h
  rcases hm : L.members with ⟨l⟩
  rw [hm, List.idxOf?_toArray, List.idxOf?_eq_some_iff] at h
  obtain ⟨hi, e, _⟩ := h
  refine ⟨by simpa using hi, ?_⟩
  simp [hi, e]

/-- Every member has a place. -/
theorem find_of_mem {L : GroupLayout} {o : Nat} (h : o ∈ L.members.toList) :
    ∃ i, L.find o = some i := by
  unfold GroupLayout.find
  apply Option.isSome_iff_exists.1
  rw [Array.isSome_idxOf?]
  exact Array.mem_toList_iff.1 h

/-- What has a place is a member. -/
theorem mem_of_find {L : GroupLayout} {o i : Nat} (h : L.find o = some i) :
    o ∈ L.members.toList := by
  unfold GroupLayout.find at h
  apply Array.mem_toList_iff.2
  rw [← Array.isSome_idxOf?, h]
  rfl

variable (S : Statement) (G : Group)

/-- A block in the main table: the member has main rows, is not kept, and the block is aligned and
inside. -/
theorem main_block {o i first : Nat} (hf : (layoutOf S G).find o = some i)
    (hm : (layoutOf S G).mainFirst.getD i none = some first) :
    S.has o .main = true ∧ (layoutOf S G).kept.getD i false = false ∧
      BlockOk (S.rowBits o .main) first (layoutOf S G).k := by
  obtain ⟨_, ho⟩ := find_some hf
  obtain ⟨a, ha, hd, hle⟩ := (layBlocks_right (sizesOf S G .main)).1 i first hm
  obtain ⟨_, h1, h2, rfl⟩ := sizesOf_some ha
  have ho' : G.members.getD i noId = o := ho
  rw [ho'] at h1 hd hle
  refine ⟨h1, h2 rfl, Nat.mod_eq_zero_of_dvd hd, Nat.le_trans hle ?_⟩
  refine Nat.le_trans (le_two_pow_ceilLog2 _) (Nat.pow_le_pow_right (by decide) ?_)
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

/-- A member with main rows that is not kept has a block in the main table. -/
theorem main_block_of {o i : Nat} (hf : (layoutOf S G).find o = some i)
    (hh : S.has o .main = true) (hk : (layoutOf S G).kept.getD i false = false) :
    ∃ first, (layoutOf S G).mainFirst.getD i none = some first := by
  obtain ⟨hi, ho⟩ := find_some hf
  have ho' : G.members.getD i noId = o := ho
  exact (layBlocks_right (sizesOf S G .main)).2.2 i _
    (sizesOf_of hi (by rw [ho']; exact hh) (fun _ => hk))

/-- A block in the mask table: the member has mask rows, and the block is aligned and inside. -/
theorem mask_block {o i first : Nat} (hf : (layoutOf S G).find o = some i)
    (hm : (layoutOf S G).maskFirst.getD i none = some first) :
    S.has o .mask = true ∧ BlockOk (S.rowBits o .mask) first (layoutOf S G).h := by
  obtain ⟨_, ho⟩ := find_some hf
  obtain ⟨a, ha, hd, hle⟩ := (layBlocks_right (sizesOf S G .mask)).1 i first hm
  obtain ⟨_, h1, _, rfl⟩ := sizesOf_some ha
  have ho' : G.members.getD i noId = o := ho
  rw [ho'] at h1 hd hle
  exact ⟨h1, Nat.mod_eq_zero_of_dvd hd, Nat.le_trans hle (le_two_pow_ceilLog2 _)⟩

/-- A member with mask rows has a block in the mask table. -/
theorem mask_block_of {o i : Nat} (hf : (layoutOf S G).find o = some i)
    (hh : S.has o .mask = true) :
    ∃ first, (layoutOf S G).maskFirst.getD i none = some first := by
  obtain ⟨hi, ho⟩ := find_some hf
  have ho' : G.members.getD i noId = o := ho
  exact (layBlocks_right (sizesOf S G .mask)).2.2 i _
    (sizesOf_of hi (by rw [ho']; exact hh) (fun c => by cases c))

/-- Two members' blocks in the main table have no row in common. -/
theorem main_apart {o o' i i' a a' : Nat} (hne : o ≠ o') (hf : (layoutOf S G).find o = some i)
    (hf' : (layoutOf S G).find o' = some i')
    (hm : (layoutOf S G).mainFirst.getD i none = some a)
    (hm' : (layoutOf S G).mainFirst.getD i' none = some a') :
    a + 2 ^ S.rowBits o .main ≤ a' ∨ a' + 2 ^ S.rowBits o' .main ≤ a := by
  obtain ⟨_, ho⟩ := find_some hf
  obtain ⟨_, ho'⟩ := find_some hf'
  have e : G.members.getD i noId = o := ho
  have e' : G.members.getD i' noId = o' := ho'
  obtain ⟨b, hb, _⟩ := (layBlocks_right (sizesOf S G .main)).1 i a hm
  obtain ⟨b', hb', _⟩ := (layBlocks_right (sizesOf S G .main)).1 i' a' hm'
  have r := (layBlocks_right (sizesOf S G .main)).2.1 i i' a a' b b'
    (fun c => hne (by rw [← e, ← e', c])) hm hm' hb hb'
  obtain ⟨_, _, _, rfl⟩ := sizesOf_some hb
  obtain ⟨_, _, _, rfl⟩ := sizesOf_some hb'
  rw [e, e'] at r
  exact r

/-- Two members' blocks in the mask table have no row in common. -/
theorem mask_apart {o o' i i' a a' : Nat} (hne : o ≠ o') (hf : (layoutOf S G).find o = some i)
    (hf' : (layoutOf S G).find o' = some i')
    (hm : (layoutOf S G).maskFirst.getD i none = some a)
    (hm' : (layoutOf S G).maskFirst.getD i' none = some a') :
    a + 2 ^ S.rowBits o .mask ≤ a' ∨ a' + 2 ^ S.rowBits o' .mask ≤ a := by
  obtain ⟨_, ho⟩ := find_some hf
  obtain ⟨_, ho'⟩ := find_some hf'
  have e : G.members.getD i noId = o := ho
  have e' : G.members.getD i' noId = o' := ho'
  obtain ⟨b, hb, _⟩ := (layBlocks_right (sizesOf S G .mask)).1 i a hm
  obtain ⟨b', hb', _⟩ := (layBlocks_right (sizesOf S G .mask)).1 i' a' hm'
  have r := (layBlocks_right (sizesOf S G .mask)).2.1 i i' a a' b b'
    (fun c => hne (by rw [← e, ← e', c])) hm hm' hb hb'
  obtain ⟨_, _, _, rfl⟩ := sizesOf_some hb
  obtain ⟨_, _, _, rfl⟩ := sizesOf_some hb'
  rw [e, e'] at r
  exact r

variable {S G}

/-- A member's main table has as many places in a row as the group's. -/
theorem placeBits_main (hOk : GroupOk S G) {o : Nat} (hm : o ∈ G.members.toList)
    (hh : S.has o .main = true) : S.placeBits o .main = (layoutOf S G).logEll := by
  unfold Statement.has at hh
  unfold Statement.placeBits
  cases hx : S.oracles[o]? with
  | none =>
    rw [hx] at hh
    cases hh
  | some x =>
    rw [hx] at hh
    have h0 : 0 < x.shape.mainRows := by simpa [OracleShape.rows] using hh
    rcases hOk.mainCode o hm x hx with c | c
    · omega
    · have h1 : (x.shape.rows .main == 0) = false := by
        simp [OracleShape.rows]
        omega
      simp only [h1, c, Bool.false_eq_true, if_false]
      rfl

/-- A member's mask table has as many places in a row as the group's. -/
theorem placeBits_mask (hOk : GroupOk S G) {o : Nat} (hm : o ∈ G.members.toList)
    (hh : S.has o .mask = true) : S.placeBits o .mask = (layoutOf S G).logEllZk := by
  unfold Statement.has at hh
  unfold Statement.placeBits
  cases hx : S.oracles[o]? with
  | none =>
    rw [hx] at hh
    cases hh
  | some x =>
    rw [hx] at hh
    have h0 : 0 < x.shape.maskRows := by simpa [OracleShape.rows] using hh
    rcases hOk.maskCode o hm x hx with c | c
    · omega
    · have h1 : (x.shape.rows .mask == 0) = false := by
        simp [OracleShape.rows]
        omega
      simp only [h1, c, Bool.false_eq_true, if_false]
      rfl

/-- What the laws on rows use of a layout. -/
structure LayFacts (S : Statement) (G : Group) (L : GroupLayout) : Prop where
  find_of_mem : ∀ o, o ∈ G.members.toList → ∃ i, L.find o = some i
  mem_of_find : ∀ o i, L.find o = some i → o ∈ G.members.toList
  main_block : ∀ o i first, L.find o = some i → L.mainFirst.getD i none = some first →
    S.has o .main = true ∧ L.kept.getD i false = false ∧ BlockOk (S.rowBits o .main) first L.k
  main_block_of : ∀ o i, L.find o = some i → S.has o .main = true →
    L.kept.getD i false = false → ∃ first, L.mainFirst.getD i none = some first
  mask_block : ∀ o i first, L.find o = some i → L.maskFirst.getD i none = some first →
    S.has o .mask = true ∧ BlockOk (S.rowBits o .mask) first L.h
  mask_block_of : ∀ o i, L.find o = some i → S.has o .mask = true →
    ∃ first, L.maskFirst.getD i none = some first
  main_apart : ∀ o o' i i' a a', o ≠ o' → L.find o = some i → L.find o' = some i' →
    L.mainFirst.getD i none = some a → L.mainFirst.getD i' none = some a' →
    a + 2 ^ S.rowBits o .main ≤ a' ∨ a' + 2 ^ S.rowBits o' .main ≤ a
  mask_apart : ∀ o o' i i' a a', o ≠ o' → L.find o = some i → L.find o' = some i' →
    L.maskFirst.getD i none = some a → L.maskFirst.getD i' none = some a' →
    a + 2 ^ S.rowBits o .mask ≤ a' ∨ a' + 2 ^ S.rowBits o' .mask ≤ a
  main_places : ∀ o, o ∈ G.members.toList → S.has o .main = true → S.placeBits o .main = L.logEll
  mask_places : ∀ o, o ∈ G.members.toList → S.has o .mask = true →
    S.placeBits o .mask = L.logEllZk

/-- The layout that a statement gives a group has them all. -/
theorem layFacts {g : Nat} {L : GroupLayout} (hG : S.groups[g]? = some G)
    (hL : S.layout g = some L) (hOk : GroupOk S G) : LayFacts S G L := by
  rw [layout_eq S g G hG] at hL
  obtain rfl := Option.some.inj hL
  exact ⟨fun o h => find_of_mem (L := layoutOf S G) h,
    fun o i h => mem_of_find (L := layoutOf S G) h,
    fun o i first hf hm => main_block S G hf hm,
    fun o i hf hh hk => main_block_of S G hf hh hk,
    fun o i first hf hm => mask_block S G hf hm,
    fun o i hf hh => mask_block_of S G hf hh,
    fun o o' i i' a a' hne hf hf' hm hm' => main_apart S G hne hf hf' hm hm',
    fun o o' i i' a a' hne hf hf' hm hm' => mask_apart S G hne hf hf' hm hm',
    fun o hm hh => placeBits_main hOk hm hh,
    fun o hm hh => placeBits_mask hOk hm hh⟩


variable {K : Type} [CommRing K] (ρ : Model.Reading K)
variable {S : Statement} {G : Group} {L : GroupLayout} {row : Row}

/-! ## Row totality (upstream `Means/Lays.lean:40-203`) -/

/-- What the test of a place says. -/
theorem placeOk_iff (S : Statement) (G : Group) (o : Nat) (part : Part) (vars index : Nat) :
    Blk.placeOk S G o part vars index = true ↔
      o ∈ G.members.toList ∧ S.has o part = true ∧ vars = S.tableBits o part ∧
        index < 2 ^ S.tableBits o part := by
  unfold Blk.placeOk
  simp [and_assoc]

/-- A row that has passed the tests meets the condition of the laws on batching. -/
theorem rowIn_fits (h : RowIn S G row) : RowFits S row := by
  refine ⟨fun t ht => ?_, fun w hw => (h.runs w hw).2.1, fun f hf v hv => ?_⟩
  · rw [((placeOk_iff _ _ _ _ _ _).1 (h.terms t ht)).2.2.1]
    exact Nat.le_add_right _ _
  · have h1 := (h.forms f hf).2
    unfold Form.fits at h1
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h1
    rw [(h1.1 v hv).1]
    exact Nat.le_add_right _ _

/-- Its structured vectors on mask tables reach over all places of the group. -/
theorem rowIn_maskFits (F : LayFacts S G L) (h : RowIn S G row) : MaskFits S L row := by
  intro t ht hp
  obtain ⟨hm, hh, hv, _⟩ := (placeOk_iff _ _ _ _ _ _).1 (h.terms t ht)
  rw [hp] at hh hv
  rw [hv, ← F.mask_places _ hm hh]
  exact Nat.le_refl _

/-! ## A row is returned -/

/-- A fold that may fail does not fail if no step fails under a condition that the steps keep. -/
theorem foldlM_total {α β : Type} (P : β → Prop) (step : β → α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, P b → ∃ b', step b a = some b' ∧ P b') →
    ∀ b, P b → ∃ b', l.foldlM step b = some b' ∧ P b'
  | [], _, b, hp => ⟨b, rfl, hp⟩
  | a :: l, hs, b, hp => by
    obtain ⟨b1, h1, p1⟩ := hs a List.mem_cons_self b hp
    obtain ⟨b2, h2, p2⟩ := foldlM_total P step l
      (fun a' ha' => hs a' (List.mem_cons_of_mem _ ha')) b1 p1
    refine ⟨b2, ?_, p2⟩
    rw [List.foldlM_cons, h1]
    exact h2

/-- A structured vector on a member's table is carried. -/
theorem addTermTo_total (F : LayFacts S G L) (x : E) (acc : GroupRow) (t : Term)
    (ht : Blk.placeOk S G t.oracle t.part t.v.vars 0 = true) :
    ∃ acc', addTermTo S L x acc t = some acc' := by
  obtain ⟨hm, hh, _, _⟩ := (placeOk_iff _ _ _ _ _ _).1 ht
  obtain ⟨i, hf⟩ := F.find_of_mem _ hm
  unfold addTermTo
  cases hp : t.part with
  | main =>
    rw [hp] at hh
    by_cases hk : L.kept.getD i false = true
    · simp only [hf, hk, if_true]
      exact ⟨_, rfl⟩
    · have hk' : L.kept.getD i false = false := Bool.eq_false_iff.2 hk
      obtain ⟨first, hmf⟩ := F.main_block_of _ i hf hh hk'
      have hlt : ¬ L.k < S.rowBits t.oracle .main :=
        Nat.not_lt.2 (F.main_block _ i first hf hmf).2.2.le
      simp only [hf, hk', hmf, hlt, Bool.false_eq_true, if_false]
      exact ⟨_, rfl⟩
  | mask =>
    rw [hp] at hh
    obtain ⟨first, hmf⟩ := F.mask_block_of _ i hf hh
    have hlt : ¬ L.h < S.rowBits t.oracle .mask :=
      Nat.not_lt.2 (F.mask_block _ i first hf hmf).2.le
    simp only [hf, hmf, hlt, if_false]
    exact ⟨_, rfl⟩

/-- A coefficient on an entry of a member's table is carried. -/
theorem addEntryTo_total (F : LayFacts S G L) (x : E) (acc : GroupRow) (o : Nat) (part : Part)
    (index : Nat) (coeff : E) (hm : o ∈ G.members.toList) (hh : S.has o part = true)
    (hi : index < 2 ^ S.tableBits o part) (hs : acc.d.size = 2 ^ (L.h + L.logEllZk)) :
    ∃ acc', addEntryTo S L x acc o part index coeff = some acc' := by
  obtain ⟨i, hf⟩ := F.find_of_mem _ hm
  unfold addEntryTo
  cases part with
  | main =>
    by_cases hk : L.kept.getD i false = true
    · simp only [hf, hk, if_true]
      exact ⟨_, rfl⟩
    · have hk' : L.kept.getD i false = false := Bool.eq_false_iff.2 hk
      obtain ⟨first, hmf⟩ := F.main_block_of _ i hf hh hk'
      simp only [hf, hk', hmf, Bool.false_eq_true, if_false]
      exact ⟨_, rfl⟩
  | mask =>
    obtain ⟨first, hmf⟩ := F.mask_block_of _ i hf hh
    have hlt : groupIndex index (S.rowBits o .mask) first L.h < acc.d.size := by
      rw [hs]
      apply groupIndex_lt _ _ _ _ _ (F.mask_block _ i first hf hmf).2
      rw [← F.mask_places _ hm hh]
      exact hi
    simp only [hf, hmf, hlt, if_true]
    exact ⟨_, rfl⟩

/-- A whole coefficient vector on a member's main table is carried. -/
theorem addFormTo_total (F : LayFacts S G L) (x : E) (acc : GroupRow) (f : MainForm)
    (hm : f.oracle ∈ G.members.toList) (hh : S.has f.oracle .main = true) :
    ∃ acc', addFormTo S L x acc f = some acc' := by
  obtain ⟨i, hf⟩ := F.find_of_mem _ hm
  unfold addFormTo
  by_cases hk : L.kept.getD i false = true
  · simp only [hf, hk, if_true]
    exact ⟨_, rfl⟩
  · have hk' : L.kept.getD i false = false := Bool.eq_false_iff.2 hk
    obtain ⟨first, hmf⟩ := F.main_block_of _ i hf hh hk'
    have hlt : ¬ L.k < S.rowBits f.oracle .main :=
      Nat.not_lt.2 (F.main_block _ i first hf hmf).2.2.le
    simp only [hf, hk', hmf, hlt, Bool.false_eq_true, if_false]
    exact ⟨_, rfl⟩

/-- The blocks of the mask rows, in the form of the laws on batching. -/
theorem LayFacts.maskOk (F : LayFacts S G L) : MaskBlocksOk S L :=
  fun o i first hf hm => (F.mask_block o i first hf hm).2

/-- The blocks of the main rows, in the form of the laws on batching. -/
theorem LayFacts.mainOk (F : LayFacts S G L) : MainBlocksOk S L :=
  fun o i first hf hm => (F.main_block o i first hf hm).2.2

include ρ in
/-- **A row that has passed the tests is carried.** (The reading serves the proof alone.) -/
theorem addToGroupRow_total (F : LayFacts S G L) (hr : RowIn S G row) (x : E) (acc : GroupRow)
    (hp : MaskReady L acc) : ∃ acc', addToGroupRow S L row x acc = some acc' ∧
      acc'.d.size = 2 ^ (L.h + L.logEllZk) := by
  have p0 := (GroupRow.ready_d ρ acc L hp 0).1
  have pos : 0 < 2 ^ (L.h + L.logEllZk) := Nat.two_pow_pos _
  obtain ⟨a1, h1, p1⟩ := foldlM_total (fun g : GroupRow => g.d.size = 2 ^ (L.h + L.logEllZk))
    (addTermTo S L x) row.terms.toList (fun t ht b hb => by
      obtain ⟨b', hb'⟩ := addTermTo_total F x b t (hr.terms t ht)
      exact ⟨b', hb', (addTermTo_mask ρ S L x b b' t ((rowIn_fits hr).terms t ht) (rowIn_maskFits F hr t ht) hb'
        0 pos hb).1⟩) _ p0
  obtain ⟨a2, h2, p2⟩ := foldlM_total (fun g : GroupRow => g.d.size = 2 ^ (L.h + L.logEllZk))
    (fun acc (u : Single) => addEntryTo S L x acc u.oracle u.part u.index u.coeff)
    row.units.toList (fun u hu b hb => by
      obtain ⟨hm, hh, _, hi⟩ := (placeOk_iff _ _ _ _ _ _).1 (hr.units u hu)
      obtain ⟨b', hb'⟩ := addEntryTo_total F x b u.oracle u.part u.index u.coeff hm hh hi hb
      exact ⟨b', hb', (addEntryTo_mask ρ S L F.maskOk x b b' _ _ _ _ hb' 0 pos hb).1⟩) _ p1
  obtain ⟨a3, h3, p3⟩ := foldlM_total (fun g : GroupRow => g.d.size = 2 ^ (L.h + L.logEllZk))
    (addRunTo S L x) row.runs.toList (fun w hw b hb => by
      obtain ⟨h0, h1, hpl⟩ := hr.runs w hw
      obtain ⟨hm, hh, _, hi⟩ := (placeOk_iff _ _ _ _ _ _).1 hpl
      obtain ⟨b', hb', _⟩ := foldlM_total
        (fun g : GroupRow => g.d.size = 2 ^ (L.h + L.logEllZk))
        (fun acc j => addEntryTo S L x acc w.oracle w.part (w.first + w.step * j) (w.coeffs.get j))
        (List.range w.coeffs.size) (fun j hj c hc => by
          have hj' : j ≤ w.coeffs.size - 1 := by
            have := List.mem_range.1 hj
            omega
          have hlt : w.first + w.step * j < 2 ^ S.tableBits w.oracle w.part :=
            Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hj') _) hi
          obtain ⟨c', hc'⟩ := addEntryTo_total F x c w.oracle w.part (w.first + w.step * j)
            (w.coeffs.get j) hm hh hlt hc
          exact ⟨c', hc', (addEntryTo_mask ρ S L F.maskOk x c c' _ _ _ _ hc' 0 pos hc).1⟩) b hb
      exact ⟨b', hb', (addRunTo_mask ρ S L F.maskOk x b b' w h1 hb' 0 pos hb).1⟩) _ p2
  obtain ⟨a4, h4, p4⟩ := foldlM_total (fun g : GroupRow => g.d.size = 2 ^ (L.h + L.logEllZk))
    (addFormTo S L x) row.forms.toList (fun f hf b hb => by
      obtain ⟨hm, hh, _, _⟩ := (placeOk_iff _ _ _ _ _ _).1 (hr.forms f hf).1
      obtain ⟨b', hb'⟩ := addFormTo_total F x b f hm hh
      have e : b'.d.size = 2 ^ (L.h + L.logEllZk) := by
        rw [addFormTo_mask S L x b b' f hb']
        exact hb
      exact ⟨b', hb', e⟩) _ p3
  unfold addToGroupRow
  simp only [← Array.foldlM_toList, h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  exact ⟨_, rfl, p4⟩

/-! ## Written-summand invariant (upstream `Means/Combine.lean:128-201`) -/

/-- What the adding has tested of a run. -/
def RunIn (S : Statement) (G : Group) (w : Run) : Prop :=
  0 < w.coeffs.size ∧ 1 ≤ w.step ∧
    Blk.placeOk S G w.oracle w.part (S.tableBits w.oracle w.part)
      (w.first + w.step * (w.coeffs.size - 1)) = true

theorem RunIn.addScaled {r : Run} (h : RunIn S G r) (w : Run) (x : E) :
    RunIn S G (r.addScaled w x) := by
  unfold RunIn
  rw [Run.size_addScaled]
  exact h

theorem RunIn.scaled {w : Run} (h : RunIn S G w) (x : E) : RunIn S G (w.scaled x) := by
  unfold RunIn
  rw [Run.size_scaled]
  exact h

theorem mergeRun_in (x : E) (runs : Array Run) (w : Run) (hw : RunIn S G w)
    (h : ∀ r ∈ runs.toList, RunIn S G r) : ∀ r ∈ (mergeRun x runs w).toList, RunIn S G r := by
  unfold mergeRun
  split
  · rw [Array.toList_modify]
    exact all_modify (RunIn S G) (fun r : Run => r.addScaled w x)
      (fun a ha => ha.addScaled w x) _ _ h
  · intro r hr
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h r hr
    · exact hw.scaled x

theorem foldl_mergeRun_in (x : E) : ∀ (others : List Run) (runs : Array Run),
    (∀ w ∈ others, RunIn S G w) → (∀ r ∈ runs.toList, RunIn S G r) →
    ∀ r ∈ (others.foldl (mergeRun x) runs).toList, RunIn S G r
  | [], _, _, h => h
  | w :: others, runs, ho, h => by
    rw [List.foldl_cons]
    exact foldl_mergeRun_in x others _ (fun a ha => ho a (by simp [ha]))
      (mergeRun_in x runs w (ho w (by simp)) h)

/-- The structured summands of a row that has passed the tests pass them. -/
theorem rowIn_structured {r : Row} (h : RowIn S G r) :
    RowIn S G { r with units := #[], runs := #[] } :=
  ⟨h.terms, by simp, by simp, h.forms⟩

/-- The row in which Bat.combine gathers the written-out summands: it has no structured summand and
passes the tests. -/
structure AsideIn (S : Statement) (G : Group) (a : Row) : Prop where
  terms : a.terms = #[]
  forms : a.forms = #[]
  isIn : RowIn S G a

theorem AsideIn.addScaled {a r : Row} (ha : AsideIn S G a) (hr : RowIn S G r) (x : E) :
    AsideIn S G (a.addScaled { units := r.units, runs := r.runs } x) := by
  have ht : (a.addScaled { units := r.units, runs := r.runs } x).terms = #[] := by
    show a.terms ++ (#[] : Array Term).map _ = #[]
    simp [ha.terms]
  have hf : (a.addScaled { units := r.units, runs := r.runs } x).forms = #[] := by
    show a.forms ++ (#[] : Array MainForm).map _ = #[]
    simp [ha.forms]
  have hm : (a.addScaled { units := r.units, runs := r.runs } x).runs =
      r.runs.foldl (mergeRun x) a.runs := rfl
  have hu : (a.addScaled { units := r.units, runs := r.runs } x).units =
      a.units ++ r.units.map fun u => { u with coeff := mulE u.coeff x } := rfl
  refine ⟨ht, hf, ?_, ?_, ?_, ?_⟩
  · rw [ht]
    simp
  · rw [hu]
    intro u hu'
    simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map] at hu'
    rcases hu' with c | ⟨v, hv, rfl⟩
    · exact ha.isIn.units u c
    · exact hr.units v hv
  · rw [hm, ← Array.foldl_toList]
    exact foldl_mergeRun_in x _ _ hr.runs ha.isIn.runs
  · rw [hf]
    simp


/-! ## Totality of the batching loop

This is the existence part of upstream `Means/Combine.lean:208-269`.
The invariant retains the mask length and validity of the gathered written
summands. No facts about a prover or about values of words are needed.
-/

/-- The shape and row tests suffice for `Bat.combine` to return a row. -/
theorem combine_returns {g : Nat} {rows : Array Row} (x : E)
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L) (hOk : GroupOk S G)
    (hr : ∀ r ∈ rows.toList, RowIn S G r) :
    ∃ out, Bat.combine S g ⟨L, rows⟩ x = some out := by
  have F := layFacts hG hL hOk
  have a0 : AsideIn S G {} := ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩
  obtain ⟨s, h1, p1, a1⟩ := foldlM_total
    (fun s : GroupRow × Row × E => MaskReady L s.1 ∧ AsideIn S G s.2.1)
    (fun (s : GroupRow × Row × E) r => do
      let acc ← addToGroupRow S L { r with units := #[], runs := #[] } s.2.2 s.1
      pure (acc, s.2.1.addScaled { units := r.units, runs := r.runs } s.2.2, mulE s.2.2 x))
    rows.toList (fun r hr' b hb => by
      have fr := hr r hr'
      obtain ⟨acc, ha, hs⟩ := addToGroupRow_total Model.Reading.gl F
        (rowIn_structured fr) b.2.2 b.1 hb.1
      refine ⟨(acc, b.2.1.addScaled { units := r.units, runs := r.runs } b.2.2,
        mulE b.2.2 x), ?_, Or.inr hs, hb.2.addScaled fr b.2.2⟩
      simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
    ({ group := g }, {}, oneE) ⟨Or.inl rfl, a0⟩
  obtain ⟨out, h2, _⟩ := addToGroupRow_total Model.Reading.gl F a1.isIn oneE s.1 p1
  refine ⟨out, ?_⟩
  unfold Bat.combine
  simp only [← Array.foldlM_toList, Option.bind_eq_bind]
  exact Option.bind_eq_some_iff.2 ⟨s, h1, h2⟩

/-- Upstream `K10/Honest/RowFits.lean:465`, using only the totality chain. -/
theorem batch_returns (g : Nat) (rows : Array Row) (x : E) (hG : S.groups[g]? = some G)
    (hL : S.layout g = some L) (hOk : GroupOk S G) (hr : ∀ r ∈ rows.toList, RowIn S G r) :
    ∃ out, Own.batch S g ⟨L, rows⟩ x = some out := by
  obtain ⟨out, h⟩ := combine_returns x hG hL hOk hr
  exact ⟨out, (Own.batch_agrees S g ⟨L, rows⟩ x).symm.trans h⟩

/-- `OwnBatch.fits_of_rowIn` with its result definition unfolded. -/
theorem fits_of_rowIn' {S : Statement} {G : Group} {L : GroupLayout} {g : Nat} {rows : Array Row}
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L) (hOk : GroupOk S G)
    (hr : ∀ r ∈ rows.toList, RowIn S G r) :
    ∀ y : E, ∃ row, Own.batch S g ⟨L, rows⟩ y = some row :=
  fun y => batch_returns g rows y hG hL hOk hr

end FlashVerify.Lane.Batch.OwnBatchFits

