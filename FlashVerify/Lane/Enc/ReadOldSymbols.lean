import FlashVerify.Lane.Enc.ReadOld
import Johnson.Desc.K2.Honest.Returns.ReadLay
import OnBytes.Iop.SymbolLaws
import OnBytes.Slice.BlkFoldVec
import Johnson.Desc.Own.SymbolsAgree
import Johnson.G.DryProofLit
import FlashVerify.Field.EqTable

/-!
# SW-3b: G16 of `readOld`, the rows' symbols (`rowsSymbols`), and the trees' range at the plan

Upstream `Johnson/Top/H0/Tw/K2/Switch.lean readOld` ends with G16: `rowsSymbols i.old opened c`
(`Johnson/Desc/Own/Symbols.lean`), the only arithmetic of the reading. `ReadOld.readOld_eq` takes its
result as the hypothesis `hy`; here a gadget gives it.

**What G16 computes** (upstream `singleRowsSymbols_inv`, `tablesAt_all`, `readV_foldLowB_of`): at each
used slot, `1 + keptRows + 2` rows: the main table (`mainTable`, `2^k` entries) folded at `gamma`,
which is `Σ_b eqW_k(gamma)_b · main_b`; the kept members' main symbols as they are; the mask table
(`maskTable`, `2^h` entries) and the fresh mask's column, each folded at the first `h` coordinates.
Every table entry is 0 or one opened symbol, and which symbol is public (the layout's): so each
entry is a **static selection** of word cells (`Src`, `mainSrc`, `maskSrc`, `keptSrc`; `mainTable_val`
etc.). Whether the answer is a yes at all depends on sizes in the switch input (`g16Ok`, a Bool). These
are read from the **live** record (`i.old`, `i.book`, `i.st`), which no stored file holds, so
`g16Ok` (like `staticOk`) can **not** be decided at the stored files (soundness audit, 9 Nov). It
comes from the circuit check on the live record (SW-3d, `ReadOldLive.lean`) or from upstream's
`ReadFits` via SW-3t (`BookTie.StaticFits.g16_ok`).

**The gadget** (`SymC.circuit`): `EqTable k` and `EqTable h` once per switch (FlashVerify/Field), then
per slot three degree-2 sums `Σ_b eqW_b · src_b` (`DotSel`, 3 cells each) and the kept rows as
expressions (no cells). Cost: `≈ 3 · 2^k + 3 · 2^h + 9 m` cells; at the plan's link groups
(k = 7 or 8, h = 0, m = 219) about 2.7k cells a switch.

**At `h = 0`** (every link group of the plan) `SymC.circuitH0` (SW-3c): the two mask rows are a
single product with weight `eqW 0 _ 0 = 1`, so they are plain expressions of the word cells, and
there is no `EqTable h`. Cost `≈ 3 · 2^k + 3 m` cells (about 1.4k a switch; 6 · 219 = 1314 cells
saved). `Glue.rows_of_spec0` gives `RowsSpec` from its spec, so `Glue.rowsSymbols_cells` and
`Glue.readOld_eq'` apply unchanged. The general `SymC.circuit` stays for `h > 0`.

Theorems:
* `Sym.rows_read` (upstream math): a yes of `rowsSymbols`, read in the field; `Sym.rows_some`: from
  `g16Ok`, a yes exists (upstream `rowsSymbols_returns`); `Sym.colB_openedOf`, `mainTable_val`,
  `maskTable_val`, `keptSymbols_val`: the tables are the sources' symbols.
* `Sym.g16Ok_of_rows` (the converse, SW-3c): at two masks and at least one slot, a yes of
  `rowsSymbols` needs `g16Ok`; so `Sym.g16Ok_iff`. (Both conditions are needed: at `c = 0`
  `rowsSymbols` says yes whenever `shapeFits` holds; at `masks ≠ 2` it asks nothing of the fresh
  mask.)
* `SymC.circuit` (`g16_soundness`, `g16_completeness`; parts `DotSel`, `Slot`); at `h = 0`
  `SymC.circuitH0` (`g16H0_soundness`, `g16H0_completeness`; part `SlotH0`), with
  `Glue.rowsSpec_of0`, `Glue.rows_of_spec0`.
* `Glue.rowsSymbols_cells`: from `g16Ok`, the slots' word cells (layout `idx`) and the rows' cell
  spec at `gamma`, `rowsSymbols … = some y` with `y` read off the out cells (this is `hy`; and since
  `y` is unique, any cells meeting the spec give upstream's `y`). `Glue.rows_of_spec`: the circuit's
  spec gives the rows' cell spec once the cells `gk`, `gh` hold `gamma`'s coordinates (`readL_take`
  for `gh`).
* `Glue.readOld_eq'`: `readOld_of_slots` without `hy`.
* Part 2, `Plan.loc_trees_full`: at the written dry lists of the full-size proof file (upstream
  `Johnson.G.dryProofFull`), every round "LOC" (the first chain's 25 code switches, range 23) opens
  only trees of depth = the round's range. So `staticOk`'s "every opened tree at the positions'
  range" is the plan's case (a fact on the written lists; that a switch's book holds these trees is
  the caller's).

Left to the caller (K2-2): `g16Ok` (with `staticOk`) on the live record, from SW-3d's circuit check
or SW-3t's `StaticFits` (never assumed, never decided at the stored files); the cell layout
`idx` of the slots' words; `gk` (and for `circuit` `gh`) wired to `gamma`'s cells; `masks = 2` and
`h = 0` at the link groups (plan facts, decided).
-/

namespace FlashVerify.Lane.Enc.ReadOld.Sym
open OnBytes
open _root_.Tw.K2 (SwIn)
open VerifiableInference.Desc.Own (rowsSymbols shapeFits)
open VerifiableInference.Desc.LinkJoin (ColFits keptCount colAt)
open VerifiableInference.Desc.K2.Honest.Returns (ColsFit rowsSymbols_returns)

/-! ## 1. A yes of `rowsSymbols`, read in the field -/

theorem arr_getD_toList (a : Array E) (j : ℕ) (d : E) : a.getD j d = a.toList.getD j d := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

/-- **The rows' symbols of a yes, read in the field** (upstream `singleRowsSymbols_inv`,
`tablesAt_all`, `readV_foldLowB_of`): at position number `i`, the main table folded at `gamma`, the
kept symbols, the mask table and the fresh mask folded at its first `h` coordinates. -/
theorem rows_read {s : SingleRows} {opened : Array (Array Column)} {n : ℕ} {y : Array E}
    (hm : s.masks = 2) (h : rowsSymbols s opened n = some y) :
    y.size = n * s.rows ∧ ∀ i, i < n →
      Slice.readV y (i * s.rows) = ∑ b ∈ Finset.range (2 ^ s.layout.k),
          Slice.eqW s.layout.k (Slice.readL s.gamma) b *
            Slice.readE (mainTable s.layout opened i b) ∧
      (∀ j, j < s.keptRows → y.getD (i * s.rows + 1 + j) zeroE =
          (keptSymbols s.layout opened i).getD j zeroE) ∧
      Slice.readV y (i * s.rows + s.maskRow 0) = ∑ b ∈ Finset.range (2 ^ s.layout.h),
          Slice.eqW s.layout.h (Slice.readL (s.gamma.take s.layout.h)) b *
            Slice.readE (maskTable s.layout opened i b) ∧
      Slice.readV y (i * s.rows + s.maskRow 1) = ∑ b ∈ Finset.range (2 ^ s.layout.h),
          Slice.eqW s.layout.h (Slice.readL (s.gamma.take s.layout.h)) b *
            Slice.readE ((colB opened s.layout.members.size i).mask.getD b zeroE) := by
  rw [VerifiableInference.Desc.Own.rowsSymbols_eq] at h
  obtain ⟨hg, hhk, hsz, hall⟩ := singleRowsSymbols_inv s opened n y (by omega) h
  refine ⟨hsz, fun i hi => ?_⟩
  obtain ⟨t, ht, -, h0, hK, hM0, hM1⟩ := hall i hi
  obtain ⟨z1, z2, z3, z4, z5⟩ := tablesAt_all s.layout opened i t ht
  have hlh : (s.gamma.take s.layout.h).length = s.layout.h := by
    rw [List.length_take]; omega
  obtain ⟨hf1, hf2⟩ := hM1 hm
  refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
  · have e := Slice.readV_foldLowB_of s.gamma t.1 1 (by rw [z1, hg, one_mul]) 0
    unfold Slice.readV at e ⊢
    rw [h0, e, hg]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mul_zero, Nat.add_zero, z4]
  · rw [hK j hj, arr_getD_toList, z3]
  · have e := Slice.readV_foldLowB_of (s.gamma.take s.layout.h) t.2.1 1
      (by rw [z2, hlh, one_mul]) 0
    unfold Slice.readV at e ⊢
    rw [hM0 (by omega), e, hlh]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mul_zero, Nat.add_zero, z5]
  · have e := Slice.readV_foldLowB_of (s.gamma.take s.layout.h)
      (colB opened s.layout.members.size i).mask 1 (by rw [hf1, hlh, one_mul]) 0
    unfold Slice.readV at e ⊢
    rw [hf2, e, hlh]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mul_zero, Nat.add_zero]

/-! ## 2. The static selection: every table entry is 0 or one opened symbol -/

/-- Where a symbol's three words are: per coordinate, word `q` of tree `t`'s column (`some (t, q)`),
or 0 (`none`). -/
abbrev Src : Type := Option (ℕ × ℕ) × Option (ℕ × ℕ) × Option (ℕ × ℕ)

/-- A word of the slot's columns: `W t q` is word `q` of tree `t`'s column. -/
def wordOf (W : ℕ → ℕ → UInt64) : Option (ℕ × ℕ) → UInt64
  | some p => W p.1 p.2
  | none => 0

/-- The symbol at a source. -/
def Src.val (W : ℕ → ℕ → UInt64) (s : Src) : E :=
  E.mk3 (wordOf W s.1) (wordOf W s.2.1) (wordOf W s.2.2)

def zeroS : Src := (none, none, none)

theorem val_zeroS (W : ℕ → ℕ → UInt64) : zeroS.val W = zeroE := rfl

/-- A base-field symbol: one word. -/
def baseS (t q : ℕ) : Src := (some (t, q), none, none)

/-- An extension-field symbol: three words. -/
def extS (t q : ℕ) : Src := (some (t, q), some (t, q + 1), some (t, q + 2))

/-- The sources of one message's column (upstream `Blk.columnOf`), at tree `t`, main symbols from
word `ms` on, mask symbols from word `mk` on. -/
def colSrc (x : Oracle) (t ms mk : ℕ) : Array Src × Array Src :=
  ((Array.range x.shape.mainRows).map fun b =>
      if x.shape.mainDeg == 1 then baseS t (ms + b) else extS t (ms + 3 * b),
    (Array.range x.shape.maskRows).map fun b => extS t (mk + 3 * b))

/-- The column at sources. -/
def colVal (W : ℕ → ℕ → UInt64) (c : Array Src × Array Src) : Column :=
  ⟨c.1.map (Src.val W), c.2.map (Src.val W)⟩

theorem toArray_getD (v : List UInt64) (q : ℕ) : v.toArray.getD q 0 = v.getD q 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_toArray]

theorem columnOf_eq (x : Oracle) (t ms mk : ℕ) (v : List UInt64) (W : ℕ → ℕ → UInt64)
    (hW : ∀ q, W t q = v.getD q 0) :
    Blk.columnOf x ms mk v.toArray = colVal W (colSrc x t ms mk) := by
  unfold Blk.columnOf colVal colSrc
  simp only [Array.map_map]
  congr 1
  · apply Array.map_congr_left
    intro b _
    by_cases hd : x.shape.mainDeg == 1
    · simp only [hd, if_true, Function.comp, Src.val, baseS, wordOf, hW, toArray_getD]; rfl
    · simp only [hd, Bool.false_eq_true, if_false, Function.comp, Src.val, extS, wordOf, hW,
        toArray_getD]
  · apply Array.map_congr_left
    intro b _
    simp only [Function.comp, Src.val, extS, wordOf, hW, toArray_getD]

/-- The sources of the read messages' columns (as `ReadOld.openedOf` lays them). -/
def srcCols (i : SwIn) (pl : Array (Nat × Nat)) : Array (Array Src × Array Src) :=
  ((idsOf i).zip pl).map fun y =>
    match i.book.trees[y.2.1]?, i.st.oracles[y.1]? with
    | some tree, some x => colSrc x y.2.1 (mainSkip tree y.2.2) (maskSkip tree y.2.2)
    | _, _ => (#[], #[])

/-- Member `w`'s sources (none past the end). -/
def srcB (i : SwIn) (pl : Array (Nat × Nat)) (w : ℕ) : Array Src × Array Src :=
  (srcCols i pl).getD w (#[], #[])

/-- The word `q` of tree `t`'s column at slot `slot` (0 outside the opened trees). -/
def wAt (pl : Array (Nat × Nat)) (ws : ℕ → List (List UInt64)) (slot t q : ℕ) : UInt64 :=
  if t ∈ treesOf pl then ((ws t).getD slot []).getD q 0 else 0

/-- **The opened columns are the sources' symbols**: at a slot below each tree's count of columns,
member `w`'s column is `colVal` of its sources. -/
theorem colB_openedOf {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)}
    {c slot : ℕ} (hw : ∀ t ∈ treesOf pl, (ws t).length = c) (hs : slot < c) (w : ℕ) :
    colB (openedOf i pl ws) w slot = colVal (wAt pl ws slot) (srcB i pl w) := by
  unfold colB srcB openedOf srcCols
  simp only [Array.getD_eq_getD_getElem? (xs := Array.map _ _), Array.getElem?_map]
  cases hy : ((idsOf i).zip pl)[w]? with
  | none => simp [colVal]
  | some y =>
    simp only [Option.map_some, Option.getD_some]
    have hmem : y ∈ ((idsOf i).zip pl).toList :=
      Array.mem_toList_iff.2 (Array.mem_of_getElem? hy)
    have hT := mem_treesOf (mem_zip_right hmem)
    cases hb : i.book.trees[y.2.1]? with
    | none => simp [colVal]
    | some tree =>
      cases ho : i.st.oracles[y.1]? with
      | none => simp [colVal]
      | some x =>
        simp only
        have hl : slot < (ws y.2.1).length := by rw [hw _ hT]; exact hs
        unfold symsOf
        rw [Array.getD_eq_getD_getElem?]
        simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hl,
          Option.map_some, Option.getD_some]
        apply columnOf_eq
        intro q
        simp only [wAt, hT, if_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
          Option.getD_some]

/-! ### The tables at sources -/

/-- `putAt` on sources. -/
def putAtS (first : Option ℕ) (col : Array Src) (base : ℕ → Src) (j : ℕ) : Src :=
  match first with
  | some f => if f ≤ j ∧ j < f + col.size then col.getD (j - f) zeroS else base j
  | none => base j

theorem getD_map_val (W : ℕ → ℕ → UInt64) (col : Array Src) (k : ℕ) :
    (col.map (Src.val W)).getD k zeroE = (col.getD k zeroS).val W := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases col[k]? <;> rfl

theorem putAt_val (W : ℕ → ℕ → UInt64) (first : Option ℕ) (col : Array Src) (base : ℕ → Src) :
    putAt first (col.map (Src.val W)) (fun j => (base j).val W) =
      fun j => (putAtS first col base j).val W := by
  funext j
  cases first with
  | none => rfl
  | some f =>
    simp only [putAt, putAtS, Array.size_map]
    split_ifs
    · exact getD_map_val W col (j - f)
    · rfl

/-- The main table at sources (upstream `mainTable`). -/
def mainSrc (L : GroupLayout) (cs : ℕ → Array Src × Array Src) : ℕ → Src :=
  (List.range L.members.size).foldl
    (fun base w => if L.kept.getD w false then base else putAtS (L.mainFirst.getD w none) (cs w).1 base)
    (fun _ => zeroS)

/-- The mask table at sources (upstream `maskTable`). -/
def maskSrc (L : GroupLayout) (cs : ℕ → Array Src × Array Src) : ℕ → Src :=
  (List.range L.members.size).foldl
    (fun base w => putAtS (L.maskFirst.getD w none) (cs w).2 base) (fun _ => zeroS)

/-- The kept symbols at sources (upstream `keptSymbols`). -/
def keptSrc (L : GroupLayout) (cs : ℕ → Array Src × Array Src) : List Src :=
  (List.range L.members.size).flatMap fun w => if L.kept.getD w false then (cs w).1.toList else []

section tables
variable {L : GroupLayout} {opened : Array (Array Column)} {i : ℕ} {W : ℕ → ℕ → UInt64}
  {cs : ℕ → Array Src × Array Src}

theorem mainTable_val (hc : ∀ w, colB opened w i = colVal W (cs w)) (j : ℕ) :
    mainTable L opened i j = (mainSrc L cs j).val W := by
  have key : ∀ (l : List ℕ) (b : ℕ → E) (b' : ℕ → Src), b = (fun j => (b' j).val W) →
      l.foldl (fun base w => if L.kept.getD w false then base
          else putAt (L.mainFirst.getD w none) (colB opened w i).main base) b =
        fun j => (l.foldl (fun base w => if L.kept.getD w false then base
          else putAtS (L.mainFirst.getD w none) (cs w).1 base) b' j).val W := by
    intro l
    induction l with
    | nil => intro b b' h; exact h
    | cons w l ih =>
      intro b b' h
      simp only [List.foldl_cons]
      apply ih
      by_cases hk : L.kept.getD w false = true
      · simp only [hk, if_true]; exact h
      · simp only [hk, Bool.false_eq_true, if_false]
        rw [hc w, h]
        exact putAt_val W _ _ _
  unfold mainTable mainSrc
  exact congrFun (key _ (fun _ => zeroE) (fun _ => zeroS) rfl) j

theorem maskTable_val (hc : ∀ w, colB opened w i = colVal W (cs w)) (j : ℕ) :
    maskTable L opened i j = (maskSrc L cs j).val W := by
  have key : ∀ (l : List ℕ) (b : ℕ → E) (b' : ℕ → Src), b = (fun j => (b' j).val W) →
      l.foldl (fun base w => putAt (L.maskFirst.getD w none) (colB opened w i).mask base) b =
        fun j => (l.foldl (fun base w => putAtS (L.maskFirst.getD w none) (cs w).2 base) b' j).val W := by
    intro l
    induction l with
    | nil => intro b b' h; exact h
    | cons w l ih =>
      intro b b' h
      simp only [List.foldl_cons]
      apply ih
      rw [hc w, h]
      exact putAt_val W _ _ _
  unfold maskTable maskSrc
  exact congrFun (key _ (fun _ => zeroE) (fun _ => zeroS) rfl) j

theorem keptSymbols_val (hc : ∀ w, colB opened w i = colVal W (cs w)) :
    keptSymbols L opened i = (keptSrc L cs).map (Src.val W) := by
  unfold keptSymbols keptSrc
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro w _
  by_cases hk : L.kept.getD w false = true
  · simp only [hk, if_true, hc w, colVal, Array.toList_map]
  · simp only [hk, Bool.false_eq_true, if_false, List.map_nil]

end tables

/-! ## 3. When the answer is a yes: public sizes only -/

/-- Member `w` has a column in `openedOf` (its tree and its oracle are there). -/
def hasCol (i : SwIn) (pl : Array (Nat × Nat)) (w : ℕ) : Bool :=
  match ((idsOf i).zip pl)[w]? with
  | some y =>
    match i.book.trees[y.2.1]?, i.st.oracles[y.1]? with
    | some _, some _ => true
    | _, _ => false
  | none => false

/-- `ColFits` as a Bool. -/
def colFitsB (L : GroupLayout) (w nM nZ K H : ℕ) : Bool :=
  (nZ == 0 || match L.maskFirst.getD w none with
    | some f => decide (f + nZ ≤ H)
    | none => false) &&
  (L.kept.getD w false || nM == 0 || match L.mainFirst.getD w none with
    | some f => decide (f + nM ≤ K)
    | none => false)

theorem colFits_of {L : GroupLayout} {w nM nZ K H : ℕ} (h : colFitsB L w nM nZ K H = true) :
    ColFits L w nM nZ K H := by
  unfold colFitsB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · right
      revert h1
      cases L.maskFirst.getD w none with
      | none => intro h; cases h
      | some f => intro h; exact ⟨f, rfl, of_decide_eq_true h⟩
  · rcases h2 with (h2 | h2) | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · right; right
      revert h2
      cases L.mainFirst.getD w none with
      | none => intro h; cases h
      | some f => intro h; exact ⟨f, rfl, of_decide_eq_true h⟩

/-- **G16's static part** (sizes read from the live record; checked by SW-3d's circuit or derived via
SW-3t, not decided at the stored files): two masks, the
layout's own shape (`shapeFits`), the kept count, and at every member (and the fresh mask) a column
that fits the tables. -/
def g16Ok (i : SwIn) (pl : Array (Nat × Nat)) : Bool :=
  i.old.masks == 2 && shapeFits i.old &&
    keptCount i.old.layout (fun w => (srcB i pl w).1.size) (List.range i.old.layout.members.size)
      == i.old.keptRows &&
    ((List.range i.old.layout.members.size).all fun w => hasCol i pl w &&
      colFitsB i.old.layout w (srcB i pl w).1.size (srcB i pl w).2.size (2 ^ i.old.layout.k)
        (2 ^ i.old.layout.h)) &&
    hasCol i pl i.old.layout.members.size &&
    (srcB i pl i.old.layout.members.size).2.size == 2 ^ i.old.layout.h

theorem colAt_openedOf {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)}
    {c slot : ℕ} (hw : ∀ t ∈ treesOf pl, (ws t).length = c) (hs : slot < c) {w : ℕ}
    (hh : hasCol i pl w = true) :
    colAt (openedOf i pl ws) slot w = some (colVal (wAt pl ws slot) (srcB i pl w)) := by
  rw [← colB_openedOf hw hs w]
  unfold colAt colB openedOf
  unfold hasCol at hh
  simp only [Array.getD_eq_getD_getElem? (xs := Array.map _ _), Array.getElem?_map]
  cases hy : ((idsOf i).zip pl)[w]? with
  | none => rw [hy] at hh; cases hh
  | some y =>
    rw [hy] at hh
    simp only at hh
    have hmem : y ∈ ((idsOf i).zip pl).toList :=
      Array.mem_toList_iff.2 (Array.mem_of_getElem? hy)
    have hT := mem_treesOf (mem_zip_right hmem)
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    cases hb : i.book.trees[y.2.1]? with
    | none => rw [hb] at hh; cases hh
    | some tree =>
      cases ho : i.st.oracles[y.1]? with
      | none => rw [hb, ho] at hh; cases hh
      | some x =>
        simp only
        have hl : slot < (ws y.2.1).length := by rw [hw _ hT]; exact hs
        unfold symsOf
        rw [Array.getD_eq_getD_getElem?]
        simp [List.getElem?_eq_getElem hl]

/-- **A yes, from the static part**: `rowsSymbols` of what the reading hands on says yes, with as
many symbols as slots times rows. -/
theorem rows_some {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)} {c : ℕ}
    (hG : g16Ok i pl = true) (hw : ∀ t ∈ treesOf pl, (ws t).length = c) :
    ∃ y, rowsSymbols i.old (openedOf i pl ws) c = some y ∧ y.size = c * i.old.rows := by
  unfold g16Ok at hG
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hG
  obtain ⟨⟨⟨⟨⟨hm, hs⟩, hk⟩, hall⟩, hf⟩, hfz⟩ := hG
  refine rowsSymbols_returns hm hs (fun w => (srcB i pl w).1.size) hk c fun slot hslot => ?_
  refine ⟨fun w hw' => ?_, ?_⟩
  · obtain ⟨hh, hfit⟩ := hall w hw'
    exact ⟨_, colAt_openedOf hw hslot hh, by simp [colVal], by
      simpa [colVal] using colFits_of hfit⟩
  · exact ⟨_, colAt_openedOf hw hslot hf, by simpa [colVal] using hfz⟩


/-! ### The converse: a yes of `rowsSymbols` needs `g16Ok` (two masks, at least one slot)

It holds only under `masks = 2` and `0 < c`: with `c = 0` `rowsSymbols` says yes (`#[]`) whenever
`shapeFits` holds, and with `masks ≠ 2` it asks nothing of the fresh mask, while `g16Ok` asks both. -/

section converse
open VerifiableInference.Desc.Own (layRows layMember layMembers Tables)
open VerifiableInference.Desc.LinkJoin (layMember_sizes rowsAt_inv kept_laid keptOf_size blankTables)

theorem layRows_fit {table : Array E} {first : Option ℕ} {col t' : Array E}
    (h : layRows table first col = some t') :
    col.size = 0 ∨ ∃ f, first = some f ∧ f + col.size ≤ table.size := by
  have hs : col.size = col.toList.length := (Array.length_toList).symm
  unfold layRows at h
  revert h hs
  cases col.toList with
  | nil => intro _ hs; exact Or.inl hs
  | cons x xs =>
    cases first with
    | none => intro h; simp at h
    | some f =>
      intro h hs
      refine Or.inr ⟨f, rfl, ?_⟩
      dsimp only at h
      split at h
      · rename_i hf; rw [hs]; exact hf
      · simp at h

theorem layMember_fit {L : GroupLayout} {w : ℕ} {col : Column} {t t' : Tables}
    (h : layMember L w col t = some t') :
    ColFits L w col.main.size col.mask.size t.main.size t.mask.size := by
  unfold layMember at h
  obtain ⟨mask, hm, h⟩ := Option.bind_eq_some_iff.1 h
  try dsimp only at h
  refine ⟨layRows_fit hm, ?_⟩
  by_cases hk : L.kept.getD w false = true
  · exact Or.inl hk
  · rw [if_neg hk] at h
    obtain ⟨main, hn, -⟩ := Option.map_eq_some_iff.1 h
    exact Or.inr (layRows_fit hn)

theorem layMembers_fit (L : GroupLayout) (opened : Array (Array Column)) (i : ℕ) :
    ∀ (ws : List ℕ) (t t' : Tables), layMembers L opened i ws t = some t' →
      ∀ w ∈ ws, ∃ c, colAt opened i w = some c ∧
        ColFits L w c.main.size c.mask.size t.main.size t.mask.size
  | [], _, _, _ => fun _ hw => by cases hw
  | w :: ws, t, t', h => by
    unfold layMembers at h
    obtain ⟨col, hc, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t₁, h1, h3⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨z1, z2⟩ := layMember_sizes h1
    intro w' hw'
    rcases List.mem_cons.1 hw' with rfl | hw'
    · exact ⟨col, hc, layMember_fit h1⟩
    · obtain ⟨c, hc', hf⟩ := layMembers_fit L opened i ws t₁ t' h3 w' hw'
      rw [z1, z2] at hf
      exact ⟨c, hc', hf⟩

theorem colFitsB_of {L : GroupLayout} {w nM nZ K H : ℕ} (h : ColFits L w nM nZ K H) :
    colFitsB L w nM nZ K H = true := by
  obtain ⟨h1, h2⟩ := h
  unfold colFitsB
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | ⟨f, hf, hle⟩
    · exact Or.inl h1
    · right; rw [hf]; exact decide_eq_true hle
  · rcases h2 with h2 | h2 | ⟨f, hf, hle⟩
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr h2)
    · right; rw [hf]; exact decide_eq_true hle

/-- A column at some slot means the member has one (`hasCol`). -/
theorem hasCol_of {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)} {slot w : ℕ}
    {col : Column} (h : colAt (openedOf i pl ws) slot w = some col) : hasCol i pl w = true := by
  unfold colAt openedOf at h
  unfold hasCol
  simp only [Array.getElem?_map] at h
  cases hy : ((idsOf i).zip pl)[w]? with
  | none => rw [hy] at h; simp at h
  | some y =>
    rw [hy] at h
    simp only [Option.map_some, Option.bind_some] at h
    cases hb : i.book.trees[y.2.1]? with
    | none => rw [hb] at h; simp at h
    | some tree =>
      cases ho : i.st.oracles[y.1]? with
      | none => rw [hb, ho] at h; simp at h
      | some x => simp [hb, ho]

theorem keptCount_congr (L : GroupLayout) {f g : ℕ → ℕ} :
    ∀ ws : List ℕ, (∀ w ∈ ws, f w = g w) → keptCount L f ws = keptCount L g ws
  | [], _ => rfl
  | w :: ws, h => by
    show (if L.kept.getD w false then f w else 0) + keptCount L f ws =
      (if L.kept.getD w false then g w else 0) + keptCount L g ws
    rw [h w List.mem_cons_self, keptCount_congr L ws fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]

/-- **The converse of `rows_some`**: at two masks and at least one slot, a yes of `rowsSymbols` of
what the reading hands on needs `g16Ok`. -/
theorem g16Ok_of_rows {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)} {c : ℕ}
    (hm : i.old.masks = 2) (hc : 0 < c) (hw : ∀ t ∈ treesOf pl, (ws t).length = c) {y : Array E}
    (h : rowsSymbols i.old (openedOf i pl ws) c = some y) : g16Ok i pl = true := by
  unfold VerifiableInference.Desc.Own.rowsSymbols at h
  by_cases hs : shapeFits i.old = true
  swap
  · rw [if_neg hs] at h; exact nomatch h
  rw [if_pos hs] at h
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [List.range_succ_eq_map] at h
  obtain ⟨seg, hseg⟩ : ∃ seg, VerifiableInference.Desc.Own.rowsAt i.old (openedOf i pl ws) #[] 0 =
      some seg := by
    cases e : VerifiableInference.Desc.Own.rowsAt i.old (openedOf i pl ws) #[] 0 with
    | none => simp [VerifiableInference.Desc.Own.rowsFrom, e] at h
    | some seg => exact ⟨seg, rfl⟩
  obtain ⟨t, fresh, ht, -, -, hk, hf0, hfm, -⟩ := rowsAt_inv hm hseg
  have hf : colAt (openedOf i pl ws) 0 i.old.layout.members.size = some fresh := hf0
  have hfit := layMembers_fit _ _ _ _ _ _ ht
  have hcol : ∀ {w : ℕ} {col : Column}, colAt (openedOf i pl ws) 0 w = some col →
      hasCol i pl w = true ∧ col = colVal (wAt pl ws 0) (srcB i pl w) := by
    intro w col hcw
    have hh := hasCol_of hcw
    refine ⟨hh, ?_⟩
    rw [colAt_openedOf hw (by omega) hh] at hcw
    exact (Option.some.inj hcw).symm
  have hsz : ∀ w, (colVal (wAt pl ws 0) (srcB i pl w)).main.size = (srcB i pl w).1.size ∧
      (colVal (wAt pl ws 0) (srcB i pl w)).mask.size = (srcB i pl w).2.size := fun w => by
    simp [colVal]
  unfold g16Ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hm, hs⟩, ?_⟩, fun w hw' => ?_⟩, (hcol hf).1⟩, ?_⟩
  · rw [← hk, kept_laid _ _ _ _ _ _ ht, Array.size_append]
    show keptCount _ _ _ = 0 + _
    rw [Nat.zero_add, keptOf_size _ _ _ (fun w => (srcB i pl w).1.size) _ fun w hw' => by
      obtain ⟨col, h1, -⟩ := hfit w hw'
      obtain ⟨-, rfl⟩ := hcol h1
      exact ⟨_, h1, (hsz w).1⟩]
  · obtain ⟨col, h1, h2⟩ := hfit w hw'
    obtain ⟨hh, rfl⟩ := hcol h1
    refine ⟨hh, colFitsB_of ?_⟩
    rw [(hsz w).1, (hsz w).2] at h2
    simpa [blankTables] using h2
  · obtain ⟨-, rfl⟩ := hcol hf
    rw [← (hsz _).2]; exact hfm

/-- **G16's static part is exactly when `rowsSymbols` says yes** (at two masks, at least one slot,
each opened tree with `c` columns). -/
theorem g16Ok_iff {i : SwIn} {pl : Array (Nat × Nat)} {ws : ℕ → List (List UInt64)} {c : ℕ}
    (hm : i.old.masks = 2) (hc : 0 < c) (hw : ∀ t ∈ treesOf pl, (ws t).length = c) :
    g16Ok i pl = true ↔ ∃ y, rowsSymbols i.old (openedOf i pl ws) c = some y :=
  ⟨fun hG => (rows_some hG hw).imp fun _ h => h.1, fun ⟨_, h⟩ => g16Ok_of_rows hm hc hw h⟩

end converse

end FlashVerify.Lane.Enc.ReadOld.Sym

/-! ## 4. The gadget: per slot three degree-2 sums over the equality tables -/

namespace FlashVerify.Lane.Enc.ReadOld.SymC
open FlashVerify.E3

/-- A symbol's three cells among the slot's word cells (`none`: 0). -/
abbrev FSrc : Type := Option ℕ × Option ℕ × Option ℕ

def cellE {NW : ℕ} (x : Vector (Expression (F P)) NW) : Option ℕ → Expression (F P)
  | some p => if h : p < NW then x[p] else 0
  | none => 0

def cellF {NW : ℕ} (x : Vector (F P) NW) : Option ℕ → F P
  | some p => if h : p < NW then x[p] else 0
  | none => 0

def srcE {NW : ℕ} (x : Vector (Expression (F P)) NW) (s : FSrc) : Var Ext (F P) :=
  ⟨cellE x s.1, cellE x s.2.1, cellE x s.2.2⟩

def srcF {NW : ℕ} (x : Vector (F P) NW) (s : FSrc) : Ext (F P) :=
  ⟨cellF x s.1, cellF x s.2.1, cellF x s.2.2⟩

/-- Three expressions, evaluated. -/
def evalX (env : Environment (F P)) (a : Var Ext (F P)) : Ext (F P) :=
  ⟨Expression.eval env a.c0, Expression.eval env a.c1, Expression.eval env a.c2⟩

theorem evalX_cellE (env : Environment (F P)) {NW : ℕ} (x : Vector (Expression (F P)) NW)
    (s : FSrc) : evalX env (srcE x s) = srcF (x.map (Expression.eval env)) s := by
  have e : ∀ o : Option ℕ, Expression.eval env (cellE x o) = cellF (x.map (Expression.eval env)) o := by
    intro o
    cases o with
    | none => simp [cellE, cellF, circuit_norm]
    | some p => by_cases h : p < NW <;> simp [cellE, cellF, h, circuit_norm]
  simp only [evalX, srcE, srcF, e]

theorem eval_evalX (env : Environment (F P)) (v : Var Ext (F P)) :
    ProvableStruct.eval env v = evalX env v := by
  simp [evalX, circuit_norm, explicit_provable_type]

def zeroV : Var Ext (F P) := ⟨0, 0, 0⟩

def sumV : List (Var Ext (F P)) → Var Ext (F P)
  | [] => zeroV
  | a :: l => addV a (sumV l)

theorem toE_sumV (env : Environment (F P)) :
    ∀ l : List (Var Ext (F P)), toE (evalX env (sumV l)) = (l.map fun a => toE (evalX env a)).sum
  | [] => by apply Code.Cubic.ext <;> simp [sumV, zeroV, evalX, toE, circuit_norm]
  | a :: l => by
    rw [List.map_cons, List.sum_cons, ← toE_sumV env l]
    apply Code.Cubic.ext <;> simp [sumV, addV, evalX, toE, circuit_norm, Code.Cubic.add_c0,
      Code.Cubic.add_c1, Code.Cubic.add_c2]

theorem toE_mulExpr (env : Environment (F P)) (a b : Var Ext (F P)) :
    toE (evalX env (mulExpr a b)) = toE (evalX env a) * toE (evalX env b) := by
  apply Code.Cubic.ext <;>
    simp [mulExpr, evalX, toE, circuit_norm, Code.Cubic.mul_c0, Code.Cubic.mul_c1,
      Code.Cubic.mul_c2]

/-! ### One sum: Σ_t e_t · src_t -/

structure DotIn (n NW : ℕ) (F : Type) where
  e : Vector (Ext F) n
  x : Vector F NW
deriving ProvableStruct

def dotSel (n NW : ℕ) (sel : Fin n → FSrc) (e : Vector (Var Ext (F P)) n)
    (x : Vector (Expression (F P)) NW) : Var Ext (F P) :=
  sumV (List.ofFn fun t => mulExpr e[t] (srcE x (sel t)))

def dotMain (n NW : ℕ) (sel : Fin n → FSrc) (i : Var (DotIn n NW) (F P)) :
    Circuit (F P) (Var Ext (F P)) :=
  witnessEq (dotSel n NW sel i.e i.x)

instance dotElaborated (n NW : ℕ) (sel : Fin n → FSrc) :
    ElaboratedCircuit (F P) (DotIn n NW) Ext (dotMain n NW sel) := by
  elaborate_circuit

def dotSpec (n NW : ℕ) (sel : Fin n → FSrc) (i : DotIn n NW (F P)) (o : Ext (F P)) : Prop :=
  toE o = ∑ t : Fin n, toE i.e[t] * toE (srcF i.x (sel t))

theorem dot_soundness (n NW : ℕ) (sel : Fin n → FSrc) :
    Soundness (F P) (dotMain n NW sel) (fun _ => True) (dotSpec n NW sel) := by
  circuit_proof_start [dotMain, witnessEq]
  obtain ⟨he, hx⟩ := h_input
  obtain ⟨h0, h1, h2⟩ := h_holds
  have ho : ({ c0 := env.get i₀, c1 := env.get (i₀ + 1), c2 := env.get (i₀ + 1 + 1) } : Ext (F P)) =
      evalX env (dotSel n NW sel input_var_e input_var_x) := by
    rw [h0, h1, h2, eval_evalX]
  simp only [dotSpec]
  rw [ho, dotSel, toE_sumV, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp, toE_mulExpr, evalX_cellE, hx]
  congr 1
  rw [← eval_evalX, ← he, ← ProvableStruct.eval_eq_eval, eval_vector]
  simp

theorem dot_completeness (n NW : ℕ) (sel : Fin n → FSrc) :
    Completeness (F P) (dotMain n NW sel) (fun _ => True) := by
  circuit_proof_start [dotMain, witnessEq]
  simp_all

/-- **Σ_t e_t · src_t** (n entries of E times n selected cells): 3 cells, degree 2. -/
def DotSel (n NW : ℕ) (sel : Fin n → FSrc) : FormalCircuit (F P) (DotIn n NW) Ext where
  main := dotMain n NW sel
  Spec := dotSpec n NW sel
  soundness := dot_soundness n NW sel
  completeness := dot_completeness n NW sel

/-! ### One slot: the rows' symbols at one position -/

/-- The static selection: the cells of each table entry (main `nk = 2^k`, mask and fresh mask
`nh = 2^h`) and of each kept row. -/
structure Sel (nk nh nK : ℕ) where
  main : Fin nk → FSrc
  mask : Fin nh → FSrc
  fresh : Fin nh → FSrc
  kept : Fin nK → FSrc

structure SlotIn (nk nh NW : ℕ) (F : Type) where
  eK : Vector (Ext F) nk
  eH : Vector (Ext F) nh
  x : Vector F NW
deriving ProvableStruct

/-- The rows of one position: main · kept · old mask · fresh mask. -/
structure RowsOut (nK : ℕ) (F : Type) where
  main : Ext F
  kept : Vector (Ext F) nK
  old : Ext F
  fresh : Ext F
deriving ProvableStruct

def slotMain (nk nh nK NW : ℕ) (S : Sel nk nh nK) (i : Var (SlotIn nk nh NW) (F P)) :
    Circuit (F P) (Var (RowsOut nK) (F P)) := do
  let a ← DotSel nk NW S.main ⟨i.eK, i.x⟩
  let b ← DotSel nh NW S.mask ⟨i.eH, i.x⟩
  let c ← DotSel nh NW S.fresh ⟨i.eH, i.x⟩
  return ⟨a, Vector.ofFn fun j => srcE i.x (S.kept j), b, c⟩

instance slotElaborated (nk nh nK NW : ℕ) (S : Sel nk nh nK) :
    ElaboratedCircuit (F P) (SlotIn nk nh NW) (RowsOut nK) (slotMain nk nh nK NW S) := by
  elaborate_circuit

def slotSpec (nk nh nK NW : ℕ) (S : Sel nk nh nK) (i : SlotIn nk nh NW (F P))
    (o : RowsOut nK (F P)) : Prop :=
  toE o.main = ∑ b : Fin nk, toE i.eK[b] * toE (srcF i.x (S.main b)) ∧
  (∀ j : Fin nK, o.kept[j] = srcF i.x (S.kept j)) ∧
  toE o.old = ∑ b : Fin nh, toE i.eH[b] * toE (srcF i.x (S.mask b)) ∧
  toE o.fresh = ∑ b : Fin nh, toE i.eH[b] * toE (srcF i.x (S.fresh b))

theorem slot_soundness (nk nh nK NW : ℕ) (S : Sel nk nh nK) :
    Soundness (F P) (slotMain nk nh nK NW S) (fun _ => True) (slotSpec nk nh nK NW S) := by
  circuit_proof_start [slotMain, DotSel, dotSpec]
  obtain ⟨h1, h2, h3⟩ := h_holds
  obtain ⟨_, _, hx⟩ := h_input
  refine ⟨h1, fun j => ?_, h2, h3⟩
  rw [eval_vector]
  simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
  rw [ProvableStruct.eval_eq_eval, eval_evalX, evalX_cellE, hx]

theorem slot_completeness (nk nh nK NW : ℕ) (S : Sel nk nh nK) :
    Completeness (F P) (slotMain nk nh nK NW S) (fun _ => True) := by
  circuit_proof_start [slotMain, DotSel]

/-- **The rows' symbols at one position**: three `DotSel` sums (9 cells) and the kept rows as
expressions. -/
def Slot (nk nh nK NW : ℕ) (S : Sel nk nh nK) :
    FormalCircuit (F P) (SlotIn nk nh NW) (RowsOut nK) where
  main := slotMain nk nh nK NW S
  Spec := slotSpec nk nh nK NW S
  soundness := slot_soundness nk nh nK NW S
  completeness := slot_completeness nk nh nK NW S

/-! ### The switch: the two equality tables once, then every slot -/

/-- One slot's word cells. -/
structure Words (NW : ℕ) (F : Type) where
  w : Vector F NW
deriving ProvableStruct

structure G16In (k h m NW : ℕ) (F : Type) where
  gk : Vector (Ext F) k
  gh : Vector (Ext F) h
  x : Vector (Words NW F) m
deriving ProvableStruct

def g16Main (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) (i : Var (G16In k h m NW) (F P)) :
    Circuit (F P) (Var (ProvableVector (RowsOut nK) m) (F P)) := do
  let eK ← EqTable k i.gk
  let eH ← EqTable h i.gh
  Circuit.map i.x fun s => Slot (2 ^ k) (2 ^ h) nK NW S ⟨eK, eH, s.w⟩

instance g16Elaborated (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    ElaboratedCircuit (F P) (G16In k h m NW) (ProvableVector (RowsOut nK) m)
      (g16Main k h nK m NW S) := by
  elaborate_circuit

/-- A point's coordinates as a function (0 past the end). -/
def pt {k : ℕ} (g : Vector (Ext (F P)) k) (t : ℕ) : Cb.Gl.E := toE (g.toList.getD t ⟨0, 0, 0⟩)

/-- **The rows' cell spec at one slot**: the main row is `Σ_b eqW_k(zk)_b · main_b`, the kept rows
are their cells, the two mask rows `Σ_b eqW_h(zh)_b · …`. -/
def RowsSpec {k h nK NW : ℕ} (S : Sel (2 ^ k) (2 ^ h) nK) (zk zh : ℕ → Cb.Gl.E)
    (x : Vector (F P) NW) (o : RowsOut nK (F P)) : Prop :=
  toE o.main = ∑ b : Fin (2 ^ k), OnBytes.Slice.eqW k zk b * toE (srcF x (S.main b)) ∧
  (∀ j : Fin nK, o.kept[j] = srcF x (S.kept j)) ∧
  toE o.old = ∑ b : Fin (2 ^ h), OnBytes.Slice.eqW h zh b * toE (srcF x (S.mask b)) ∧
  toE o.fresh = ∑ b : Fin (2 ^ h), OnBytes.Slice.eqW h zh b * toE (srcF x (S.fresh b))

def g16Spec (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) (i : G16In k h m NW (F P))
    (o : Vector (RowsOut nK (F P)) m) : Prop :=
  ∀ (j : ℕ) (hj : j < m), RowsSpec S (pt i.gk) (pt i.gh) i.x[j].w o[j]

theorem words_eval (env : Environment (F P)) {NW : ℕ} (v : Var (Words NW) (F P)) :
    (eval env v).w = v.w.map (Expression.eval env) := by
  obtain ⟨w⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type]

theorem rows_main (env : Environment (F P)) {nK : ℕ} (a : Var Ext (F P)) (kp : Vector (Var Ext (F P)) nK)
    (b c : Var Ext (F P)) :
    (eval env ({ main := a, kept := kp, old := b, fresh := c } : Var (RowsOut nK) (F P))).main =
      eval env a := by
  first | rfl | simp [circuit_norm, explicit_provable_type]

theorem rows_old (env : Environment (F P)) {nK : ℕ} (a : Var Ext (F P)) (kp : Vector (Var Ext (F P)) nK)
    (b c : Var Ext (F P)) :
    (eval env ({ main := a, kept := kp, old := b, fresh := c } : Var (RowsOut nK) (F P))).old =
      eval env b := by
  first | rfl | simp [circuit_norm, explicit_provable_type]

theorem rows_fresh (env : Environment (F P)) {nK : ℕ} (a : Var Ext (F P)) (kp : Vector (Var Ext (F P)) nK)
    (b c : Var Ext (F P)) :
    (eval env ({ main := a, kept := kp, old := b, fresh := c } : Var (RowsOut nK) (F P))).fresh =
      eval env c := by
  first | rfl | simp [circuit_norm, explicit_provable_type]

theorem rows_kept (env : Environment (F P)) {nK : ℕ} (a : Var Ext (F P)) (kp : Vector (Var Ext (F P)) nK)
    (b c : Var Ext (F P)) :
    (eval env ({ main := a, kept := kp, old := b, fresh := c } : Var (RowsOut nK) (F P))).kept =
      eval env kp := by
  first | rfl | simp [circuit_norm, explicit_provable_type]

theorem eqTable_assumptions' (k : ℕ) (z : Vector (Ext (F P)) k) : (EqTable k).Assumptions z :=
  (eqTableP k).2.1 z

theorem g16_soundness (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    Soundness (F P) (g16Main k h nK m NW S) (fun _ => True) (g16Spec k h nK m NW S) := by
  circuit_proof_start [g16Main, Slot, slotSpec]
  obtain ⟨hK, hH, hS⟩ := h_holds
  obtain ⟨hgk, hgh, hx⟩ := h_input
  have tK := eqTable_spec k (hK (eqTable_assumptions' k _))
  have tH := eqTable_spec h (hH (eqTable_assumptions' h _))
  refine ⟨fun j hj => ?_, Or.inr (eqTable_assumptions' k _), Or.inr (eqTable_assumptions' h _)⟩
  obtain ⟨s1, s2, s3, s4⟩ := hS ⟨j, hj⟩
  have hw : Vector.map (Expression.eval env) input_var_x[j].w = input_x[j].w := by
    rw [← hx, eval_vector, Vector.getElem_map, words_eval]
  simp only [hw] at s1 s2 s3 s4
  rw [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx]
  refine ⟨?_, fun i => ?_, ?_, ?_⟩
  · rw [rows_main]
    refine Eq.trans ?_ (s1.trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [circuit_norm, explicit_provable_type]; rfl
    · rw [tK b b.isLt]; rfl
  · rw [rows_kept, ← s2 i]; rfl
  · rw [rows_old]
    refine Eq.trans ?_ (s3.trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [circuit_norm, explicit_provable_type]; rfl
    · rw [tH b b.isLt]; rfl
  · rw [rows_fresh]
    refine Eq.trans ?_ (s4.trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [circuit_norm, explicit_provable_type]; rfl
    · rw [tH b b.isLt]; rfl

theorem g16_completeness (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    Completeness (F P) (g16Main k h nK m NW S) (fun _ => True) := by
  circuit_proof_start [g16Main, Slot]
  exact ⟨eqTable_assumptions' k _, eqTable_assumptions' h _⟩

/-- **G16's gadget** at one switch: `EqTable k` on `gk` and `EqTable h` on `gh` (`gh` the first `h`
coordinates of `gamma`; the caller passes the same cells), then `Slot` at each of the `m` slots. -/
def circuit (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    FormalCircuit (F P) (G16In k h m NW) (ProvableVector (RowsOut nK) m) where
  main := g16Main k h nK m NW S
  Spec := g16Spec k h nK m NW S
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [g16Main]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP k).2.2.2, (eqTableP h).2.2.2]
  soundness := g16_soundness k h nK m NW S
  completeness := g16_completeness k h nK m NW S


/-! ### The specialisation at `h = 0` (every link group of the plan): the mask rows as expressions

At `h = 0` the mask table and the fresh mask have one entry each, with weight `eqW 0 _ 0 = 1`
(an empty product), so the two mask sums are their single source: plain expressions, no cell, and
no `EqTable h`. Per slot 3 cells (the main sum) instead of 9. `circuitH0` is the gadget,
`Glue.rowsSpec_of0`/`Glue.rows_of_spec0` turn its spec into `RowsSpec` (so `Glue.rowsSymbols_cells`
and `Glue.readOld_eq'` apply as they are). The general circuit above stays for `h > 0`. -/

/-- One slot at `h = 0`: the main sum (`DotSel`, 3 cells); kept rows, old mask and fresh mask as
expressions. -/
def slotH0Main (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) (i : Var (DotIn nk NW) (F P)) :
    Circuit (F P) (Var (RowsOut nK) (F P)) := do
  let a ← DotSel nk NW S.main i
  return ⟨a, Vector.ofFn fun j => srcE i.x (S.kept j), srcE i.x (S.mask ⟨0, hn⟩),
    srcE i.x (S.fresh ⟨0, hn⟩)⟩

instance slotH0Elaborated (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) :
    ElaboratedCircuit (F P) (DotIn nk NW) (RowsOut nK) (slotH0Main nk nh nK NW hn S) := by
  elaborate_circuit

def slotH0Spec (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) (i : DotIn nk NW (F P))
    (o : RowsOut nK (F P)) : Prop :=
  toE o.main = ∑ b : Fin nk, toE i.e[b] * toE (srcF i.x (S.main b)) ∧
  (∀ j : Fin nK, o.kept[j] = srcF i.x (S.kept j)) ∧
  o.old = srcF i.x (S.mask ⟨0, hn⟩) ∧ o.fresh = srcF i.x (S.fresh ⟨0, hn⟩)

theorem slotH0_soundness (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) :
    Soundness (F P) (slotH0Main nk nh nK NW hn S) (fun _ => True) (slotH0Spec nk nh nK NW hn S) := by
  circuit_proof_start [slotH0Main, DotSel, dotSpec]
  obtain ⟨_, hx⟩ := h_input
  refine ⟨h_holds, fun j => ?_, ?_, ?_⟩
  · rw [eval_vector]
    simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn]
    rw [ProvableStruct.eval_eq_eval, eval_evalX, evalX_cellE, hx]
  · simp only [eval_evalX, evalX_cellE, hx]
  · simp only [eval_evalX, evalX_cellE, hx]

theorem slotH0_completeness (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) :
    Completeness (F P) (slotH0Main nk nh nK NW hn S) (fun _ => True) := by
  circuit_proof_start [slotH0Main, DotSel]

/-- **The rows' symbols at one position, `h = 0`**: one `DotSel` sum (3 cells); the kept rows and
the two mask rows as expressions. -/
def SlotH0 (nk nh nK NW : ℕ) (hn : 0 < nh) (S : Sel nk nh nK) :
    FormalCircuit (F P) (DotIn nk NW) (RowsOut nK) where
  main := slotH0Main nk nh nK NW hn S
  Spec := slotH0Spec nk nh nK NW hn S
  soundness := slotH0_soundness nk nh nK NW hn S
  completeness := slotH0_completeness nk nh nK NW hn S

structure G16InH0 (k m NW : ℕ) (F : Type) where
  gk : Vector (Ext F) k
  x : Vector (Words NW F) m
deriving ProvableStruct

def g16H0Main (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) (i : Var (G16InH0 k m NW) (F P)) :
    Circuit (F P) (Var (ProvableVector (RowsOut nK) m) (F P)) := do
  let eK ← EqTable k i.gk
  Circuit.map i.x fun s => SlotH0 (2 ^ k) (2 ^ h) nK NW (Nat.two_pow_pos h) S ⟨eK, s.w⟩

instance g16H0Elaborated (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    ElaboratedCircuit (F P) (G16InH0 k m NW) (ProvableVector (RowsOut nK) m)
      (g16H0Main k h nK m NW S) := by
  elaborate_circuit

/-- The rows' cell spec at one slot, `h = 0` form: the main row as `RowsSpec`; the two mask rows
are the cells of the one table entry. -/
def RowsSpecH0 {k h nK NW : ℕ} (S : Sel (2 ^ k) (2 ^ h) nK) (zk : ℕ → Cb.Gl.E)
    (x : Vector (F P) NW) (o : RowsOut nK (F P)) : Prop :=
  toE o.main = ∑ b : Fin (2 ^ k), OnBytes.Slice.eqW k zk b * toE (srcF x (S.main b)) ∧
  (∀ j : Fin nK, o.kept[j] = srcF x (S.kept j)) ∧
  o.old = srcF x (S.mask ⟨0, Nat.two_pow_pos h⟩) ∧ o.fresh = srcF x (S.fresh ⟨0, Nat.two_pow_pos h⟩)

def g16H0Spec (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) (i : G16InH0 k m NW (F P))
    (o : Vector (RowsOut nK (F P)) m) : Prop :=
  ∀ (j : ℕ) (hj : j < m), RowsSpecH0 S (pt i.gk) i.x[j].w o[j]

theorem g16H0_soundness (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    Soundness (F P) (g16H0Main k h nK m NW S) (fun _ => True) (g16H0Spec k h nK m NW S) := by
  circuit_proof_start [g16H0Main, SlotH0, slotH0Spec]
  obtain ⟨hK, hS⟩ := h_holds
  obtain ⟨hgk, hx⟩ := h_input
  have tK := eqTable_spec k (hK (eqTable_assumptions' k _))
  refine ⟨fun j hj => ?_, Or.inr (eqTable_assumptions' k _)⟩
  obtain ⟨s1, s2, s3, s4⟩ := hS ⟨j, hj⟩
  have hw : Vector.map (Expression.eval env) input_var_x[j].w = input_x[j].w := by
    rw [← hx, eval_vector, Vector.getElem_map, words_eval]
  simp only [hw] at s1 s2 s3 s4
  rw [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx]
  refine ⟨?_, fun i => ?_, ?_, ?_⟩
  · rw [rows_main]
    refine Eq.trans ?_ (s1.trans (Finset.sum_congr rfl fun b _ => ?_))
    · simp only [circuit_norm, explicit_provable_type]; rfl
    · rw [tK b b.isLt]; rfl
  · rw [rows_kept, ← s2 i]; rfl
  · rw [rows_old]
    refine Eq.trans ?_ s3
    simp only [circuit_norm, explicit_provable_type]
  · rw [rows_fresh]
    refine Eq.trans ?_ s4
    simp only [circuit_norm, explicit_provable_type]

theorem g16H0_completeness (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    Completeness (F P) (g16H0Main k h nK m NW S) (fun _ => True) := by
  circuit_proof_start [g16H0Main, SlotH0]
  exact eqTable_assumptions' k _

/-- **G16's gadget at `h = 0`** (the plan's link groups): `EqTable k` on `gk`, then `SlotH0` at
each of the `m` slots. Cells ≈ `3 · 2^k + 3 m` (k = 8, m = 219: about 1.4k a switch, against 2.7k
for `circuit`). -/
def circuitH0 (k h nK m NW : ℕ) (S : Sel (2 ^ k) (2 ^ h) nK) :
    FormalCircuit (F P) (G16InH0 k m NW) (ProvableVector (RowsOut nK) m) where
  main := g16H0Main k h nK m NW S
  Spec := g16H0Spec k h nK m NW S
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [g16H0Main]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP k).2.2.2]
  soundness := g16H0_soundness k h nK m NW S
  completeness := g16H0_completeness k h nK m NW S

end FlashVerify.Lane.Enc.ReadOld.SymC

/-! ## 5. The gadget against upstream: `hy` of `readOld_eq` -/

namespace FlashVerify.Lane.Enc.ReadOld.Glue
open FlashVerify.E3 FlashVerify.Lane.Enc.ReadOld.Sym FlashVerify.Lane.Enc.ReadOld.SymC
open _root_.Tw.K2 (SwIn Col readOld)
open VerifiableInference.Desc.Own (rowsSymbols)

/-- A source's cells: word `q` of tree `t` is cell `idx t q`, inside an opened tree's width. -/
def flatO (pl : Array (ℕ × ℕ)) (B : OnBytes.TreeBook) (idx : ℕ → ℕ → ℕ) :
    Option (ℕ × ℕ) → Option ℕ
  | some p => if p.1 ∈ treesOf pl ∧ p.2 < widthAt B p.1 then some (idx p.1 p.2) else none
  | none => none

def flat (pl : Array (ℕ × ℕ)) (B : OnBytes.TreeBook) (idx : ℕ → ℕ → ℕ) (s : Src) : FSrc :=
  (flatO pl B idx s.1, flatO pl B idx s.2.1, flatO pl B idx s.2.2)

/-- **G16's selection at a switch** (public data): each table entry's and kept row's cells, under
the slot's cell layout `idx`. -/
def selOf (i : SwIn) (pl : Array (ℕ × ℕ)) (idx : ℕ → ℕ → ℕ) :
    Sel (2 ^ i.old.layout.k) (2 ^ i.old.layout.h) i.old.keptRows where
  main b := flat pl i.book idx (mainSrc i.old.layout (srcB i pl) b.val)
  mask b := flat pl i.book idx (maskSrc i.old.layout (srcB i pl) b.val)
  fresh b := flat pl i.book idx ((srcB i pl i.old.layout.members.size).2.getD b.val zeroS)
  kept j := flat pl i.book idx ((keptSrc i.old.layout (srcB i pl)).getD j.val zeroS)

/-- Row `r` of a slot's out cells: main · kept · old mask · fresh mask. -/
def rowAt {nK : ℕ} (o : RowsOut nK (F P)) (r : ℕ) : Ext (F P) :=
  if r = 0 then o.main
  else if h : r - 1 < nK then o.kept[r - 1]
  else if r = nK + 1 then o.old else o.fresh

section cells
variable {pl : Array (ℕ × ℕ)} {B : OnBytes.TreeBook} {idx : ℕ → ℕ → ℕ} {NW : ℕ}
  (x : Vector (F P) NW) (W : ℕ → ℕ → UInt64)

theorem cell_flatO (hW : ∀ t q, ¬ (t ∈ treesOf pl ∧ q < widthAt B t) → W t q = 0)
    (hx : ∀ t ∈ treesOf pl, ∀ q, q < widthAt B t →
      ∃ h : idx t q < NW, x[idx t q] = OnBytes.Slice.toF (W t q))
    (o : Option (ℕ × ℕ)) : cellF x (flatO pl B idx o) = OnBytes.Slice.toF (wordOf W o) := by
  cases o with
  | none => simp only [flatO, cellF, wordOf, OnBytes.Slice.toF_zero]
  | some p =>
    by_cases hp : p.1 ∈ treesOf pl ∧ p.2 < widthAt B p.1
    · obtain ⟨hl, he⟩ := hx p.1 hp.1 p.2 hp.2
      simp only [flatO, if_pos hp, cellF, dif_pos hl, he, wordOf]
    · simp only [flatO, if_neg hp, cellF, wordOf, hW p.1 p.2 hp, OnBytes.Slice.toF_zero]

/-- A source's cells, read in E, are its symbol read in E. -/
theorem toE_srcF (hW : ∀ t q, ¬ (t ∈ treesOf pl ∧ q < widthAt B t) → W t q = 0)
    (hx : ∀ t ∈ treesOf pl, ∀ q, q < widthAt B t →
      ∃ h : idx t q < NW, x[idx t q] = OnBytes.Slice.toF (W t q)) (s : Src) :
    toE (srcF x (flat pl B idx s)) = OnBytes.Slice.readE (s.val W) := by
  rw [Src.val, OnBytes.Slice.readE_mk3]
  simp only [toE, srcF, flat, cell_flatO x W hW hx]

end cells

theorem wAt_zero {pl : Array (ℕ × ℕ)} {B : OnBytes.TreeBook} {ws : ℕ → List (List UInt64)}
    (hw : ∀ t ∈ treesOf pl, ∀ v ∈ ws t, v.length = widthAt B t) (slot : ℕ) :
    ∀ t q, ¬ (t ∈ treesOf pl ∧ q < widthAt B t) → wAt pl ws slot t q = 0 := by
  intro t q h
  unfold wAt
  by_cases ht : t ∈ treesOf pl
  · rw [if_pos ht]
    have hq : widthAt B t ≤ q := by
      by_contra hq; exact h ⟨ht, by omega⟩
    cases hv : (ws t)[slot]? with
    | none =>
      have hgv : (ws t).getD slot [] = [] := by simp [List.getD_eq_getElem?_getD, hv]
      rw [hgv]; rfl
    | some v =>
      have hl := hw t ht v (List.mem_of_getElem? hv)
      have hgv : (ws t).getD slot [] = v := by simp [List.getD_eq_getElem?_getD, hv]
      rw [hgv]
      exact List.getD_eq_default _ _ (by omega)
  · rw [if_neg ht]

theorem list_getD_map_val (W : ℕ → ℕ → UInt64) (l : List Src) (j : ℕ) :
    (l.map (Src.val W)).getD j OnBytes.zeroE = (l.getD j zeroS).val W := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl

/-- **G16 from the cells** (soundness against upstream; this is `readOld_eq`'s `hy`). Static:
`g16Ok` (decided). Data: each opened tree has `c` columns of its width (`ws`); the slots' word
cells hold the column words under the layout `idx`; the out cells meet the rows' cell spec at the
point `gamma`. Then `rowsSymbols` says yes, and its symbols are the out cells read in E. -/
theorem rowsSymbols_cells {i : SwIn} {pl : Array (ℕ × ℕ)} {ws : ℕ → List (List UInt64)} {c : ℕ}
    (hG : g16Ok i pl = true)
    (hw : ∀ t ∈ treesOf pl, (ws t).length = c ∧ ∀ v ∈ ws t, v.length = widthAt i.book t)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (x : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < c → ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF (((ws t).getD slot []).getD q 0))
    (out : ℕ → RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < c → RowsSpec (selOf i pl idx) (OnBytes.Slice.readL i.old.gamma)
      (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h)) (x slot) (out slot)) :
    ∃ y, rowsSymbols i.old (openedOf i pl ws) c = some y ∧ y.size = c * i.old.rows ∧
      ∀ slot, slot < c → ∀ r, r < i.old.rows →
        OnBytes.Slice.readV y (slot * i.old.rows + r) = toE (rowAt (out slot) r) := by
  have hG' := hG
  unfold g16Ok at hG'
  simp only [Bool.and_eq_true, beq_iff_eq] at hG'
  have hm : i.old.masks = 2 := hG'.1.1.1.1.1
  obtain ⟨y, hy, hsz⟩ := rows_some hG (fun t ht => (hw t ht).1)
  refine ⟨y, hy, hsz, fun slot hs r hr => ?_⟩
  obtain ⟨-, hR⟩ := rows_read hm hy
  obtain ⟨r0, rK, rM, rF⟩ := hR slot hs
  have hc : ∀ w, OnBytes.colB (openedOf i pl ws) w slot = colVal (wAt pl ws slot) (srcB i pl w) :=
    colB_openedOf (fun t ht => (hw t ht).1) hs
  have hW := wAt_zero (fun t ht => (hw t ht).2) slot
  have hX : ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF (wAt pl ws slot t q) := by
    intro t ht q hq
    obtain ⟨h1, h2⟩ := hx slot hs t ht q hq
    exact ⟨h1, by rw [h2, wAt, if_pos ht]⟩
  have hsrc := toE_srcF (x slot) (wAt pl ws slot) hW hX
  obtain ⟨o1, o2, o3, o4⟩ := hout slot hs
  have hrows : i.old.rows = 1 + i.old.keptRows + 2 := by simp [OnBytes.SingleRows.rows, hm]
  unfold rowAt
  by_cases h0 : r = 0
  · subst h0
    rw [if_pos rfl, Nat.add_zero, r0, o1, Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mainTable_val hc, ← hsrc]
    rfl
  · rw [if_neg h0]
    by_cases hk : r - 1 < i.old.keptRows
    · rw [dif_pos hk]
      rw [show slot * i.old.rows + r = slot * i.old.rows + 1 + (r - 1) by omega]
      unfold OnBytes.Slice.readV
      rw [rK (r - 1) hk, keptSymbols_val hc, list_getD_map_val, ← hsrc]
      have := o2 ⟨r - 1, hk⟩
      simp only [Fin.getElem_fin] at this
      rw [this]
      rfl
    · rw [dif_neg hk]
      by_cases h1 : r = i.old.keptRows + 1
      · rw [if_pos h1]
        rw [show slot * i.old.rows + r = slot * i.old.rows + i.old.maskRow 0 by
          simp [OnBytes.SingleRows.maskRow]; omega]
        rw [rM, o3, Finset.sum_range]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [maskTable_val hc, ← hsrc]
        rfl
      · rw [if_neg h1]
        rw [show slot * i.old.rows + r = slot * i.old.rows + i.old.maskRow 1 by
          simp [OnBytes.SingleRows.maskRow]; omega]
        rw [rF, o4, Finset.sum_range]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc, colVal, getD_map_val, ← hsrc]
        rfl

/-! ### The gadget's spec, at the point `gamma` -/

theorem eqW_congr (n : ℕ) {z z' : ℕ → Cb.Gl.E} (h : ∀ t, t < n → z t = z' t) (b : ℕ) :
    OnBytes.Slice.eqW n z b = OnBytes.Slice.eqW n z' b := by
  simp only [OnBytes.Slice.eqW_def]
  exact Finset.prod_congr rfl fun t _ => by rw [h t.val t.isLt]

theorem pt_eq {k : ℕ} (g : Vector (Ext (F P)) k) (t : ℕ) (ht : t < k) : pt g t = toE g[t] := by
  simp [pt, List.getD_eq_getElem?_getD, ht]

/-- **The gadget's spec gives the rows' cell spec** at the point whose coordinates the cells `gk`,
`gh` hold. -/
theorem rows_of_spec {k h nK m NW : ℕ} {S : Sel (2 ^ k) (2 ^ h) nK} {inp : G16In k h m NW (F P)}
    {o : Vector (RowsOut nK (F P)) m} (hs : g16Spec k h nK m NW S inp o) {zk zh : ℕ → Cb.Gl.E}
    (hk : ∀ t (ht : t < k), toE inp.gk[t] = zk t) (hh : ∀ t (ht : t < h), toE inp.gh[t] = zh t)
    (j : ℕ) (hj : j < m) : RowsSpec S zk zh inp.x[j].w o[j] := by
  obtain ⟨s1, s2, s3, s4⟩ := hs j hj
  refine ⟨s1.trans ?_, s2, s3.trans ?_, s4.trans ?_⟩ <;>
    refine Finset.sum_congr rfl fun b _ => ?_ <;> congr 1 <;> apply eqW_congr <;> intro t ht
  · rw [pt_eq _ _ ht, hk t ht]
  · rw [pt_eq _ _ ht, hh t ht]
  · rw [pt_eq _ _ ht, hh t ht]

/-- **At `h = 0` the `h = 0` spec is `RowsSpec`**: a sum over the one entry with weight
`eqW 0 _ 0 = 1`. -/
theorem rowsSpec_of0 {k h nK NW : ℕ} {S : Sel (2 ^ k) (2 ^ h) nK} {zk : ℕ → Cb.Gl.E}
    (zh : ℕ → Cb.Gl.E) {x : Vector (F P) NW} {o : RowsOut nK (F P)} (hh : h = 0)
    (hs : RowsSpecH0 S zk x o) : RowsSpec S zk zh x o := by
  subst hh
  obtain ⟨s1, s2, s3, s4⟩ := hs
  have one : ∀ f : Fin (2 ^ 0) → Cb.Gl.E,
      ∑ b : Fin (2 ^ 0), OnBytes.Slice.eqW 0 zh b * f b = f ⟨0, Nat.two_pow_pos 0⟩ := by
    intro f
    rw [Finset.sum_eq_single ⟨0, Nat.two_pow_pos 0⟩
      (fun b _ hb => absurd (Fin.ext (by have h1 : b.val < 1 := b.isLt; show b.val = 0; omega)) hb)
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp [OnBytes.Slice.eqW_def]
  refine ⟨s1, s2, ?_, ?_⟩
  · rw [one]; exact congrArg toE s3
  · rw [one]; exact congrArg toE s4

/-- **`circuitH0`'s spec gives the rows' cell spec** at `h = 0`, at the point whose coordinates the
cells `gk` hold (any `zh`). -/
theorem rows_of_spec0 {k h nK m NW : ℕ} {S : Sel (2 ^ k) (2 ^ h) nK} {inp : G16InH0 k m NW (F P)}
    {o : Vector (RowsOut nK (F P)) m} (hs : g16H0Spec k h nK m NW S inp o) (hh : h = 0)
    {zk : ℕ → Cb.Gl.E} (zh : ℕ → Cb.Gl.E) (hk : ∀ t (ht : t < k), toE inp.gk[t] = zk t)
    (j : ℕ) (hj : j < m) : RowsSpec S zk zh inp.x[j].w o[j] := by
  obtain ⟨s1, s2, s3, s4⟩ := hs j hj
  refine rowsSpec_of0 zh hh ⟨s1.trans ?_, s2, s3, s4⟩
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  apply eqW_congr
  intro t ht
  rw [pt_eq _ _ ht, hk t ht]

theorem readL_take (l : List OnBytes.E) (h t : ℕ) (ht : t < h) :
    OnBytes.Slice.readL (l.take h) t = OnBytes.Slice.readL l t := by
  simp only [OnBytes.Slice.readL, List.getD_eq_getElem?_getD, List.getElem?_take, ht, if_true]

/-! ### `readOld` without `hy` -/

/-- **`readOld` from the cells, G16 included** (`readOld_of_slots` without `hy`): the positions'
list gadget gives `c` slots `av`; tree `t`'s column at slot `k` has the words `w t k`; the slots'
word cells hold them under the layout `idx`; the out cells meet the rows' cell spec at `gamma`
(`rows_of_spec` gives it from `SymC.circuit`'s spec). Then `readOld` says yes with the updated book,
the columns left, and rows' symbols `y` that are the out cells read in E. -/
theorem readOld_eq' {i : SwIn} {L : ℕ} {ds : List ℕ} {pl : Array (ℕ × ℕ)} {c : ℕ}
    (av : ℕ → ℕ) (w : ℕ → ℕ → List UInt64) (left : List Col)
    (hc : (List.range c).map av = OnBytes.listOfT ds)
    (hpl : placesOf i = some pl) (hS : staticOk i L = true) (hG : g16Ok i pl = true)
    (hw : ∀ t ∈ treesOf pl, ∀ k, k < c → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf pl).flatMap (fun t =>
      (List.range c).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (x : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < c → ∀ t ∈ treesOf pl, ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (x slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0))
    (out : ℕ → RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < c → RowsSpec (selOf i pl idx) (OnBytes.Slice.readL i.old.gamma)
      (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h)) (x slot) (out slot)) :
    ∃ y, readOld i (OnBytes.Positions.ofDraws L ds) = .ok (bookOf i L, left, y) ∧
      y.size = c * i.old.rows ∧ ∀ slot, slot < c → ∀ r, r < i.old.rows →
        OnBytes.Slice.readV y (slot * i.old.rows + r) = toE (rowAt (out slot) r) := by
  have hget : ∀ t slot, slot < c → ((List.range c).map (w t)).getD slot [] = w t slot := by
    intro t slot hs
    simp [List.getD_eq_getElem?_getD, hs]
  obtain ⟨y, hy, hsz, hval⟩ := rowsSymbols_cells (ws := fun t => (List.range c).map (w t)) hG
    (fun t ht => ⟨by simp, fun v hv => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
      exact hw t ht k (List.mem_range.1 hk)⟩)
    idx x (fun slot hs t ht q hq => by rw [hget t slot hs]; exact hx slot hs t ht q hq) out hout
  exact ⟨y, readOld_of_slots av w left y hc hpl hS hw ho hy, hsz, hval⟩

end FlashVerify.Lane.Enc.ReadOld.Glue

/-! ## 6. Part 2: at the plan every tree a switch opens has the positions' range

`staticOk` supports only trees as long as the positions' range (then a tree's own list is the
positions' list). The written dry lists of the full-size proof file (upstream
`Johnson/G/DryProofLit.lean`: what the program's dry run of the three chains states, held against
the verifier's description by upstream's side library, `written_zFull`) say: every round "LOC" —
the first chain's 25 code switches at range 23, and the shared chain's one at range 32 that opens
no tree — opens only trees of depth equal to its range. -/

namespace FlashVerify.Lane.Enc.ReadOld.Plan

/-- Every round "LOC" of a list of records opens only trees of depth = its range. -/
def locDepthOk (recs : List (Fmt.Round × List Fmt.Stored)) : Bool :=
  recs.all fun r => r.1.entry.name != "LOC" || r.1.opens.all fun o => o.1.a == r.1.entry.logN

theorem locDepth_recs : locDepthOk Johnson.G.dryProofRecsFull = true := by decide +kernel

theorem mem_unrunR {recs : List (Fmt.Round × List Fmt.Stored)} {runs : List (ℕ × ℕ)}
    {r : Fmt.Round × List Fmt.Stored} (h : r ∈ Johnson.G.unrunR recs runs) : r ∈ recs := by
  unfold Johnson.G.unrunR at h
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 h
  cases e : recs[x.2]? with
  | none => rw [e] at hx; simp at hx
  | some r' =>
    rw [e] at hx
    simp only [Option.elim_some, List.mem_replicate] at hx
    rw [hx.2]
    exact List.mem_of_getElem? e

/-- **At the full-size proof file's written rounds, every round "LOC" opens only trees whose depth
is the round's range.** -/
theorem loc_trees_full : ∀ r ∈ Johnson.G.dryProofFull.1, r.1.entry.name = "LOC" →
    ∀ o ∈ r.1.opens, o.1.a = r.1.entry.logN := by
  intro r hr hn o ho
  have h := List.all_eq_true.1 locDepth_recs r (mem_unrunR hr)
  simp only [hn, bne_self_eq_false, Bool.false_or, List.all_eq_true, beq_iff_eq] at h
  exact h o ho

end FlashVerify.Lane.Enc.ReadOld.Plan
