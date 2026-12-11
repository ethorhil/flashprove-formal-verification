import FlashVerify.Lane.Enc.ReadOldSymbols

/-!
# SW-3d: `staticOk` and `g16Ok` checked in the circuit, on the live record at the switch

`ReadOld.staticOk i L` and `Sym.g16Ok i pl` are Bools on the switch input `i : SwIn` (its book
`i.book`, statement `i.st`, carried rows `i.old`). That is the run's live state, which no stored
file holds, so they cannot be decided at the stored files (lead decision, card SW-3c of the lead =
SW-3d here). This file checks them in the circuit instead.

**The cells** (`LiveIn m nT NP G`): the numbers both tests read, at the switch's `m` members, the
fresh mask and `nT` tree slots (capacities, not values: `NP` parts per tree, `G` groups per part):
* `s : ScalC`: `old.masks`, `layout.k/h`, `gamma.length`, the four layout array sizes, `keptRows`;
* `mem[w] : MemC`: member `w`'s `kept` flag and `mainFirst`/`maskFirst` (is-some flag, value);
* `slot[w]`, `fresh : SlotC`: the read message's id, its book place (flag, tree), whether the
  statement has it, and its `mainRows`/`maskRows`;
* `tree[s] : TreeC`: a tree's number (the key), whether the book has it, its parts' count,
  `oneList`, `lists`, `logN`, and for each part slot the part's id, `answers` and `groups`
  (padded with part 0, so a check on a pad slot repeats part 0's).
Plus the prover's advice: per member two selector bits, per tree the shared groups list.

**The representation predicate** `LiveRep x i` (what K2-C / K12-8's state relation must give): each
cell's `ZMod.val` IS the record's number at that place (`x.val = n`, so every number is below `P`;
flags are `bn b`, 0 or 1; absent entries read as the defaults of `mainRowsOf` etc.). The tree keys
are free: a tree slot holds the book's tree at the number its key cell holds.

**The circuit** `circuit m nT NP G kp hp L` (a `GeneralFormalCircuit`, plan parameters `m`, `kp`,
`hp`, `L` and capacities) checks the clauses: sizes and `masks` against the parameters, per member
the two `ColFits` disjunctions (selector bits, 32-bit range checks), per read message its place,
its oracle and that its tree is one of the tree slots (product chain), per tree slot its presence,
`oneList → lists = 0`, `logN = L`, its parts' count `≤ NP`, each part among the read messages
(product chain) and G9 (every part with answers has the shared groups list; `oneList` → it has at
most one entry), and the kept count as one degree-2 sum.

Theorems:
* `ok_of_spec` (soundness against upstream): `LiveRep` and the circuit's `LiveSpec` give
  `placesOf i = some (plOf i)`, `staticOk i L = true` and `g16Ok i (plOf i) = true`.
* `spec_of_ok` (completeness against upstream): `LiveRep`, `staticOk`, `g16Ok`, the advice cells
  (`AdvRep`, `adviceOf`) and `LiveFits` (the sizes are the parameters, the tree slots are the
  opened trees, parts and groups fit the capacities, row counts below 2^32) give `LiveSpec`.
* `circuit` with `live_soundness`/`live_completeness` (Spec = `LiveSpec`).
* `readOld_live`: `Glue.readOld_eq'` with `staticOk`/`g16Ok` from the cells, not hypotheses.

Parts: `openS_of_facts`/`openS_facts`, `g9_of`/`g9_inv`, `src_of`, `colFits_of_spec`/
`spec_of_colFits`, `le_of_r3`, `keptCount_sum`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.ReadOld.Live
open OnBytes
open _root_.Tw.K2 (SwIn Col readOld)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)
open FlashVerify.Lane.Enc.ReadOld.Sym (g16Ok hasCol colFitsB srcB srcCols colSrc)
open VerifiableInference.Desc.LinkJoin (keptCount)
open VerifiableInference.Desc.Own (shapeFits)

instance fact1P : Fact (1 < P) := ⟨by rw [P_eq]; norm_num⟩

/-! ## 1. The record's numbers -/

/-- A Bool as a number. -/
def bn (b : Bool) : ℕ := if b then 1 else 0

/-- Oracle message `o`'s main rows (0 if the statement has no `o`). -/
def mainRowsOf (S : Statement) (o : ℕ) : ℕ := ((S.oracles[o]?).map (·.shape.mainRows)).getD 0

/-- Oracle message `o`'s mask rows (0 if absent). -/
def maskRowsOf (S : Statement) (o : ℕ) : ℕ := ((S.oracles[o]?).map (·.shape.maskRows)).getD 0

/-- Oracle message `o`'s answers (0 if absent). -/
def answersOf (S : Statement) (o : ℕ) : ℕ := ((S.oracles[o]?).map (·.shape.answers)).getD 0

/-- Oracle message `o`'s groups (`[]` if absent). -/
def groupsOf (S : Statement) (o : ℕ) : List ℕ := ((S.oracles[o]?).map (·.groups)).getD []

/-- The book's tree `t` (the default tree if absent). -/
def treeAt (B : TreeBook) (t : ℕ) : Tree := (B.trees[t]?).getD default

/-- Part slot `p` of a tree: its part `p`, padded with part 0. -/
def partAt (tree : Tree) (p : ℕ) : ℕ := tree.parts.getD p (tree.parts.getD 0 0)

/-- The read messages' places, read with the default `(0, 0)` (= `placesOf` where all are placed). -/
def plOf (i : SwIn) : Array (ℕ × ℕ) := (idsOf i).map fun o => (i.book.place[o]?).getD (0, 0)

/-- The groups lists that G9 compares: those of the tree's parts with answers. -/
def relList (S : Statement) (tree : Tree) : List (List ℕ) :=
  tree.parts.toList.filterMap fun o =>
    (S.oracles[o]?).bind fun x => if x.shape.answers == 0 then none else some x.groups

/-- The shared groups list of a tree (the first of `relList`). -/
def refOf (S : Statement) (tree : Tree) : List ℕ := (relList S tree).headD []

/-! ## 2. Upstream's tests, unpacked -/

theorem bn_true {b : Bool} (h : bn b = 1) : b = true := by cases b <;> simp_all [bn]

theorem bn_false {b : Bool} (h : bn b = 0) : b = false := by cases b <;> simp_all [bn]

theorem bn_lt (b : Bool) : bn b < 2 := by cases b <;> simp [bn]

theorem bn_t {b : Bool} (h : b = true) : bn b = 1 := by subst h; rfl

theorem bn_f {b : Bool} (h : b = false) : bn b = 0 := by subst h; rfl

theorem bn_ne0 {n : ℕ} (h : n ≠ 0) : bn (n != 0) = 1 := by
  unfold bn; rw [if_pos (bne_iff_ne.2 h)]

theorem bn_eq0 {n : ℕ} (h : n = 0) : bn (n != 0) = 0 := by subst h; rfl

theorem bn_not_t {b : Bool} (h : b = true) : bn (!b) = 0 := by subst h; rfl

theorem bn_not_f {b : Bool} (h : ¬ b = true) : bn (!b) = 1 := by
  cases b
  · rfl
  · exact absurd rfl h

theorem g9_eq (S : Statement) (tree : Tree) : g9 S tree = match relList S tree with
    | [] => true
    | a :: l => l.all (· == a) && (!tree.oneList || decide (a.length ≤ 1)) := rfl

theorem mem_relList {S : Statement} {tree : Tree} {a : List ℕ} :
    a ∈ relList S tree ↔ ∃ o ∈ tree.parts.toList, ∃ x, S.oracles[o]? = some x ∧
      x.shape.answers ≠ 0 ∧ x.groups = a := by
  unfold relList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, hb⟩
    cases hx : S.oracles[o]? with
    | none => rw [hx] at hb; simp at hb
    | some x =>
      rw [hx] at hb
      by_cases h0 : x.shape.answers = 0
      · simp [h0] at hb
      · simp [h0] at hb
        exact ⟨o, ho, x, hx, h0, hb⟩
  · rintro ⟨o, ho, x, hx, h0, hg⟩
    exact ⟨o, ho, by rw [hx]; simp [h0, hg]⟩

/-- **G9 from a shared list**: every part with answers has the groups `R`, and if the tree is
opened at one list only, `R` has at most one entry (when some part has answers). -/
theorem g9_of {S : Statement} {tree : Tree} (R : List ℕ) (hrel : ∀ a ∈ relList S tree, a = R)
    (hone : tree.oneList = true → relList S tree ≠ [] → R.length ≤ 1) : g9 S tree = true := by
  rw [g9_eq]
  split
  · rfl
  · rename_i a l hl
    have ha : a = R := hrel a (by rw [hl]; exact List.mem_cons_self)
    have hall : l.all (· == a) = true := List.all_eq_true.2 fun b hb => by
      simp [(hrel b (by rw [hl]; exact List.mem_cons_of_mem _ hb)).trans ha.symm]
    cases h1 : tree.oneList
    · simp [hall]
    · have h2 : a.length ≤ 1 := ha ▸ hone h1 (by rw [hl]; simp)
      simp [hall, h2]

/-- **G9, backwards**: every list of `relList` is the first, and at `oneList` it has at most one
entry. -/
theorem g9_inv {S : Statement} {tree : Tree} (h : g9 S tree = true) :
    (∀ a ∈ relList S tree, a = refOf S tree) ∧
      (tree.oneList = true → relList S tree ≠ [] → (refOf S tree).length ≤ 1) := by
  rw [g9_eq] at h
  unfold refOf
  revert h
  cases relList S tree with
  | nil => intro _; simp
  | cons a l =>
    intro h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun b hb => ?_, fun ho _ => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · exact h1 b hb
    · simp only [List.headD_cons]
      rcases h2 with h2 | h2
      · simp [ho] at h2
      · exact h2

theorem bump_ne {B : TreeBook} {t t' : ℕ} (h : t ≠ t') : (bump B t).trees[t']? = B.trees[t']? := by
  simp only [bump, Array.getElem?_modify, if_neg h]

/-- **The static loop says yes** at distinct trees that are each in the book, pass G9 and G10, and
have the range `L`. -/
theorem openS_of_facts {S : Statement} {B0 : TreeBook} {L : ℕ} :
    ∀ (ts : List ℕ) (B : TreeBook), ts.Nodup → (∀ t ∈ ts, B.trees[t]? = B0.trees[t]?) →
      (∀ t ∈ ts, ∃ tree, B0.trees[t]? = some tree ∧ g9 S tree = true ∧
        (tree.oneList = true → tree.lists = 0) ∧ tree.shape.logN = L) →
      (openS S B0 L ts B).isSome = true
  | [], _, _, _, _ => by simp [openS]
  | t :: ts, B, hnd, hB, hf => by
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨tree, h0, h9, honce, hL⟩ := hf t List.mem_cons_self
    have hBt : B.trees[t]? = some tree := (hB t List.mem_cons_self).trans h0
    have h10 : (!tree.oneList || tree.lists == 0) = true := by
      cases ho : tree.oneList
      · rfl
      · simp [honce ho]
    have hok : (g9 S tree && (!tree.oneList || tree.lists == 0) && tree.shape.logN == L) = true := by
      simp only [h9, h10, hL, beq_self_eq_true, Bool.and_self]
    unfold openS
    rw [hBt, h0]
    simp only
    rw [if_pos hok]
    refine openS_of_facts ts (bump B t) hnd'.2 (fun t' ht' => ?_)
      (fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'))
    have hne : t ≠ t' := fun e => hnd'.1 (e ▸ ht')
    rw [bump_ne hne]
    exact hB t' (List.mem_cons_of_mem _ ht')

/-- **The static loop, backwards** (distinct trees): a yes means each tree is in the book, passes
G9 and G10, and has the range `L`. -/
theorem openS_facts {S : Statement} {B0 : TreeBook} {L : ℕ} :
    ∀ (ts : List ℕ) (B B' : TreeBook), ts.Nodup → (∀ t ∈ ts, B.trees[t]? = B0.trees[t]?) →
      openS S B0 L ts B = some B' →
      ∀ t ∈ ts, ∃ tree, B0.trees[t]? = some tree ∧ g9 S tree = true ∧
        (tree.oneList = true → tree.lists = 0) ∧ tree.shape.logN = L
  | [], _, _, _, _, _, t, ht => by simp at ht
  | t :: ts, B, B', hnd, hB, h, t', ht' => by
    have hnd' := List.nodup_cons.1 hnd
    unfold openS at h
    split at h
    · rename_i tree tree0 hBt hB0
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨⟨h9, h10⟩, hL⟩ := hok
        have e : tree = tree0 := by
          rw [hB t List.mem_cons_self, hB0] at hBt; exact (Option.some.inj hBt).symm
        rcases List.mem_cons.1 ht' with rfl | ht''
        · refine ⟨tree0, hB0, e ▸ h9, fun h1 => ?_, hL⟩
          rw [← e] at h1
          rw [← e]
          simpa [h1] using h10
        · refine openS_facts ts (bump B t) B' hnd'.2 (fun t'' h'' => ?_) h t' ht''
          have hne : t ≠ t'' := fun e' => hnd'.1 (e' ▸ h'')
          rw [bump_ne hne]
          exact hB t'' (List.mem_cons_of_mem _ h'')
      · cases h
    · cases h

theorem mem_treesOf_iff {pl : Array (ℕ × ℕ)} {t : ℕ} :
    t ∈ treesOf pl ↔ ∃ y ∈ pl.toList, y.1 = t := by
  rw [treesOf, listOfT_eq, Fmt.listOf_mem]
  simp only [Array.toList_map, List.mem_map]

theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ a ∈ l, (f a).isSome = true
  | [], _, _, a, ha => by simp at ha
  | b :: l, r, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => rw [hb] at h; simp at h
    | some y =>
      rw [hb] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp at h
      | some r' =>
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [hb]; rfl
        · exact mapM_isSome f l r' hl a ha

theorem placesOf_eq {i : SwIn} (hp : ∀ o ∈ (idsOf i).toList, (i.book.place[o]?).isSome = true) :
    placesOf i = some (plOf i) := by
  unfold placesOf
  rw [Array.mapM_eq_mapM_toList,
    mapM_some _ (fun o => (i.book.place[o]?).getD (0, 0)) _ fun o ho => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hp o ho)
      simp [hy]]
  show some _ = some _
  congr 1
  apply Array.toList_inj.1
  simp [plOf]

theorem placesOf_inv {i : SwIn} {pl : Array (ℕ × ℕ)} (h : placesOf i = some pl) :
    (∀ o ∈ (idsOf i).toList, (i.book.place[o]?).isSome = true) ∧ pl = plOf i := by
  have hs : ∀ o ∈ (idsOf i).toList, (i.book.place[o]?).isSome = true := by
    unfold placesOf at h
    rw [Array.mapM_eq_mapM_toList] at h
    cases hl : (idsOf i).toList.mapM (fun o => i.book.place[o]?) with
    | none => rw [hl] at h; simp at h
    | some r => exact mapM_isSome _ _ r hl
  refine ⟨hs, ?_⟩
  rw [placesOf_eq hs] at h
  exact (Option.some.inj h).symm

theorem plOf_size (i : SwIn) : (plOf i).size = (idsOf i).size := by simp [plOf]

theorem zip_at {i : SwIn} {w : ℕ} (hw : w < (idsOf i).size) :
    ((idsOf i).zip (plOf i))[w]? =
      some ((idsOf i)[w], (i.book.place[(idsOf i)[w]]?).getD (0, 0)) := by
  rw [Array.getElem?_eq_getElem (by rw [Array.size_zip, plOf_size, Nat.min_self]; exact hw),
    Array.getElem_zip]
  simp [plOf]

/-- **Member `w` of the read list** has a column (its tree and its message are there), and its
sources are as many as its message's main and mask rows. -/
theorem src_of {i : SwIn} {w : ℕ} (hw : w < (idsOf i).size) {tree : Tree} {x : Oracle}
    (ht : i.book.trees[((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1]? = some tree)
    (hx : i.st.oracles[(idsOf i)[w]]? = some x) :
    hasCol i (plOf i) w = true ∧ (srcB i (plOf i) w).1.size = x.shape.mainRows ∧
      (srcB i (plOf i) w).2.size = x.shape.maskRows := by
  have hz := zip_at hw
  have hsrc : srcB i (plOf i) w =
      colSrc x ((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1
        (mainSkip tree ((i.book.place[(idsOf i)[w]]?).getD (0, 0)).2)
        (maskSkip tree ((i.book.place[(idsOf i)[w]]?).getD (0, 0)).2) := by
    unfold srcB srcCols
    rw [Array.getD_eq_getD_getElem? (xs := Array.map _ _), Array.getElem?_map, hz]
    simp only [Option.map_some, Option.getD_some, ht, hx]
  refine ⟨?_, ?_, ?_⟩
  · unfold hasCol
    rw [hz]
    simp only [ht, hx]
  · rw [hsrc]; simp [colSrc]
  · rw [hsrc]; simp [colSrc]

theorem g16_of {i : SwIn} (hm : i.old.masks = 2) (hs : shapeFits i.old = true)
    (hcol : ∀ w, w ≤ i.old.layout.members.size → hasCol i (plOf i) w = true)
    (hfit : ∀ w, w < i.old.layout.members.size → colFitsB i.old.layout w
      (srcB i (plOf i) w).1.size (srcB i (plOf i) w).2.size (2 ^ i.old.layout.k)
      (2 ^ i.old.layout.h) = true)
    (hkept : keptCount i.old.layout (fun w => (srcB i (plOf i) w).1.size)
      (List.range i.old.layout.members.size) = i.old.keptRows)
    (hfr : (srcB i (plOf i) i.old.layout.members.size).2.size = 2 ^ i.old.layout.h) :
    g16Ok i (plOf i) = true := by
  unfold g16Ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨⟨⟨hm, hs⟩, hkept⟩, fun w hw => ⟨hcol w (by omega), hfit w hw⟩⟩, hcol _ le_rfl⟩, hfr⟩

theorem g16_inv {i : SwIn} {pl : Array (ℕ × ℕ)} (h : g16Ok i pl = true) :
    i.old.masks = 2 ∧ shapeFits i.old = true ∧
    (∀ w, w ≤ i.old.layout.members.size → hasCol i pl w = true) ∧
    (∀ w, w < i.old.layout.members.size → colFitsB i.old.layout w
      (srcB i pl w).1.size (srcB i pl w).2.size (2 ^ i.old.layout.k) (2 ^ i.old.layout.h) = true) ∧
    keptCount i.old.layout (fun w => (srcB i pl w).1.size)
      (List.range i.old.layout.members.size) = i.old.keptRows ∧
    (srcB i pl i.old.layout.members.size).2.size = 2 ^ i.old.layout.h := by
  unfold g16Ok at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hm, hs⟩, hk⟩, hall⟩, hc⟩, hf⟩ := h
  refine ⟨hm, hs, fun w hw => ?_, fun w hw => (hall w hw).2, hk, hf⟩
  rcases Nat.lt_or_eq_of_le hw with hw | rfl
  · exact (hall w hw).1
  · exact hc

theorem keptCount_sum (Ly : GroupLayout) (f : ℕ → ℕ) : ∀ ws : List ℕ,
    keptCount Ly f ws = (ws.map fun w => bn (Ly.kept.getD w false) * f w).sum
  | [] => rfl
  | w :: ws => by
    show (if Ly.kept.getD w false then f w else 0) + keptCount Ly f ws = _
    rw [keptCount_sum Ly f ws, List.map_cons, List.sum_cons]
    cases Ly.kept.getD w false <;> simp [bn]

/-! ## 3. Field facts -/

theorem val_one' : (1 : F P).val = 1 := ZMod.val_one P

theorem val_two' : (2 : F P).val = 2 := by
  rw [show (2 : F P) = ((2 : ℕ) : F P) by norm_num, ZMod.val_natCast_of_lt (by rw [P_eq]; norm_num)]

theorem val_nat {c : ℕ} (hc : c < P) : ((c : ℕ) : F P).val = c := ZMod.val_natCast_of_lt hc

/-- A cell holding the number `n` is zero exactly when `n` is. -/
theorem cell_zero {a : F P} {n : ℕ} (ha : a.val = n) : a = 0 ↔ n = 0 := by
  constructor
  · intro h; rw [← ha, h, ZMod.val_zero]
  · intro h; rw [← ZMod.val_eq_zero, ha, h]

/-- A cell holding the number `n` is one exactly when `n` is. -/
theorem cell_one {a : F P} {n : ℕ} (ha : a.val = n) : a = 1 ↔ n = 1 := by
  constructor
  · intro h; rw [← ha, h, val_one']
  · intro h
    apply ZMod.val_injective
    rw [ha, h, val_one']

theorem cell_eq {a b : F P} {n k : ℕ} (ha : a.val = n) (hb : b.val = k) : a = b ↔ n = k := by
  constructor
  · intro h; rw [← ha, ← hb, h]
  · intro h; apply ZMod.val_injective; rw [ha, hb, h]

theorem cell_nat {a : F P} {n c : ℕ} (ha : a.val = n) (hc : c < P) : a = (c : F P) ↔ n = c :=
  cell_eq ha (val_nat hc)

theorem bit_cases {a : F P} (h : a * (a - 1) = 0) : a = 0 ∨ a = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)

/-- **`x + y ≤ B` from three 32-bit range checks** (`x`, `y`, `B − x − y`), `B < 2^32`. -/
theorem le_of_r3 {x y : F P} {B : ℕ} (hB : B < 2 ^ 32) (hx : x.val < 2 ^ 32) (hy : y.val < 2 ^ 32)
    (hd : ((B : F P) - x - y).val < 2 ^ 32) : x.val + y.val ≤ B := by
  by_contra hlt
  rw [not_le] at hlt
  have hP := P_eq
  have e : (B : F P) - x - y = -(((x.val + y.val - B : ℕ) : F P)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hz : (((x.val + y.val - B : ℕ) : F P)).val = x.val + y.val - B :=
    ZMod.val_natCast_of_lt (by omega)
  have hne : (((x.val + y.val - B : ℕ) : F P)) ≠ 0 := by
    intro h0; rw [h0, ZMod.val_zero] at hz; omega
  rw [e, ZMod.neg_val, if_neg hne, hz] at hd
  omega

/-- The converse: `x + y ≤ B < 2^32` gives the range check of `B − x − y`. -/
theorem r3_of_le {x y : F P} {B : ℕ} (hB : B < 2 ^ 32) (h : x.val + y.val ≤ B) :
    ((B : F P) - x - y).val < 2 ^ 32 := by
  have hP := P_eq
  have e : (B : F P) - x - y = ((B - x.val - y.val : ℕ) : F P) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem le_of_r2 {x : F P} {B : ℕ} (hB : B < 2 ^ 32) (hx : x.val < 2 ^ 32)
    (hd : ((B : F P) - x).val < 2 ^ 32) : x.val ≤ B := by
  have := le_of_r3 (y := 0) hB hx (by rw [ZMod.val_zero]; norm_num) (by rwa [sub_zero])
  rw [ZMod.val_zero] at this
  omega

theorem r2_of_le {x : F P} {B : ℕ} (hB : B < 2 ^ 32) (h : x.val ≤ B) :
    ((B : F P) - x).val < 2 ^ 32 := by
  have := r3_of_le (x := x) (y := 0) hB (by rw [ZMod.val_zero]; omega)
  rwa [sub_zero] at this

theorem val_lt32 {a : F P} {n : ℕ} (ha : a.val = n) (h : n < 2 ^ 32) : a.val < 2 ^ 32 := ha ▸ h

/-- A field sum of `m` products of small cells is the Nat sum (no wrap). -/
theorem val_sum {m : ℕ} (hm : m < 2 ^ 31) (u v : Fin m → F P) (hu : ∀ w, (u w).val < 2)
    (hv : ∀ w, (v w).val < 2 ^ 32) :
    (∑ w, u w * v w).val = ∑ w, (u w).val * (v w).val := by
  have hP := P_eq
  have e : ∑ w, u w * v w = ((∑ w, (u w).val * (v w).val : ℕ) : F P) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hb : ∑ w, (u w).val * (v w).val ≤ ∑ _w : Fin m, 2 ^ 32 :=
    Finset.sum_le_sum fun w _ => by
      have h1 := hu w; have h2 := hv w
      calc (u w).val * (v w).val ≤ 1 * (v w).val := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ 32 := by omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  rw [e, ZMod.val_natCast_of_lt]
  have hm' : m * 2 ^ 32 < 2 ^ 31 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hm (by positivity)
  calc ∑ w, (u w).val * (v w).val ≤ m * 2 ^ 32 := hb
    _ < P := by rw [hP]; omega


/-! ## 4. The cells and the representation predicate -/

/-- The carried rows' scalars. -/
structure ScalC (F : Type) where
  masks : F
  k : F
  h : F
  gammaLen : F
  memSize : F
  keptSize : F
  mfSize : F
  kfSize : F
  keptRows : F
deriving ProvableStruct

/-- One member's layout entries: kept flag, `mainFirst` and `maskFirst` (is-some flag, value). -/
structure MemC (F : Type) where
  kept : F
  mfS : F
  mfV : F
  kfS : F
  kfV : F
deriving ProvableStruct

/-- One read message: its id, its book place (flag, tree), whether the statement has it, its row
counts. -/
structure SlotC (F : Type) where
  key : F
  placed : F
  tree : F
  stated : F
  mainRows : F
  maskRows : F
deriving ProvableStruct

/-- One part slot of a tree: the part's id, its answers and groups (length, `G` padded entries). -/
structure PartC (G : ℕ) (F : Type) where
  key : F
  answers : F
  gLen : F
  g : Vector F G
deriving ProvableStruct

/-- One tree slot: the tree's number (key), whether the book has it, its parts' count, `oneList`,
`lists`, `logN`, and `NP` part slots. -/
structure TreeC (NP G : ℕ) (F : Type) where
  key : F
  treeIn : F
  nParts : F
  oneList : F
  lists : F
  logN : F
  parts : Vector (PartC G F) NP
deriving ProvableStruct

/-- A member's advice: the selectors of its two `ColFits` disjunctions. -/
structure MemA (F : Type) where
  a : F
  c : F
deriving ProvableStruct

/-- A tree's advice: the shared groups list (length, `G` entries) and `len · (len − 1)`. -/
structure TreeA (G : ℕ) (F : Type) where
  refLen : F
  nn : F
  ref : Vector F G
deriving ProvableStruct

/-- **The switch's live cells**: the record part (`s`, `mem`, `slot`, `fresh`, `tree`) and the
prover's advice (`madv`, `tadv`). -/
structure LiveIn (m nT NP G : ℕ) (F : Type) where
  s : ScalC F
  mem : Vector (MemC F) m
  slot : Vector (SlotC F) m
  fresh : SlotC F
  tree : Vector (TreeC NP G F) nT
  madv : Vector (MemA F) m
  tadv : Vector (TreeA G F) nT
deriving ProvableStruct

structure ScalRep (x : ScalC (F P)) (o : SingleRows) : Prop where
  masks : x.masks.val = o.masks
  k : x.k.val = o.layout.k
  h : x.h.val = o.layout.h
  gammaLen : x.gammaLen.val = o.gamma.length
  memSize : x.memSize.val = o.layout.members.size
  keptSize : x.keptSize.val = o.layout.kept.size
  mfSize : x.mfSize.val = o.layout.mainFirst.size
  kfSize : x.kfSize.val = o.layout.maskFirst.size
  keptRows : x.keptRows.val = o.keptRows

structure MemRep (x : MemC (F P)) (Ly : GroupLayout) (w : ℕ) : Prop where
  kept : x.kept.val = bn (Ly.kept.getD w false)
  mfS : x.mfS.val = bn (Ly.mainFirst.getD w none).isSome
  mfV : x.mfV.val = (Ly.mainFirst.getD w none).getD 0
  kfS : x.kfS.val = bn (Ly.maskFirst.getD w none).isSome
  kfV : x.kfV.val = (Ly.maskFirst.getD w none).getD 0

structure SlotRep (x : SlotC (F P)) (S : Statement) (B : TreeBook) (o : ℕ) : Prop where
  key : x.key.val = o
  placed : x.placed.val = bn (B.place[o]?).isSome
  tree : x.tree.val = ((B.place[o]?).getD (0, 0)).1
  stated : x.stated.val = bn (S.oracles[o]?).isSome
  mainRows : x.mainRows.val = mainRowsOf S o
  maskRows : x.maskRows.val = maskRowsOf S o

structure PartRep {G : ℕ} (x : PartC G (F P)) (S : Statement) (o : ℕ) : Prop where
  key : x.key.val = o
  answers : x.answers.val = answersOf S o
  gLen : x.gLen.val = (groupsOf S o).length
  g : ∀ j : Fin G, x.g[j].val = (groupsOf S o).getD j 0

structure TreeRep {NP G : ℕ} (x : TreeC NP G (F P)) (S : Statement) (B : TreeBook) : Prop where
  treeIn : x.treeIn.val = bn (B.trees[x.key.val]?).isSome
  nParts : x.nParts.val = (treeAt B x.key.val).parts.size
  oneList : x.oneList.val = bn (treeAt B x.key.val).oneList
  lists : x.lists.val = (treeAt B x.key.val).lists
  logN : x.logN.val = (treeAt B x.key.val).shape.logN
  parts : ∀ p : Fin NP, PartRep x.parts[p] S (partAt (treeAt B x.key.val) p)

/-- **The representation predicate** (what K2-C / K12-8's state relation must give at the switch):
every record cell's value is the live record's number there. The keys of the tree slots are free;
each tree slot holds the book's tree at its key. The advice cells are not constrained here. -/
structure LiveRep {m nT NP G : ℕ} (x : LiveIn m nT NP G (F P)) (i : SwIn) : Prop where
  scal : ScalRep x.s i.old
  mem : ∀ w : Fin m, MemRep x.mem[w] i.old.layout w
  slot : ∀ w : Fin m, SlotRep x.slot[w] i.st i.book (i.old.layout.members.getD w 0)
  fresh : SlotRep x.fresh i.st i.book i.old.fresh
  tree : ∀ s : Fin nT, TreeRep x.tree[s] i.st i.book

/-! ## 5. The sub-circuits -/

/-- One member's `ColFits` clauses, with the two selectors `a` (mask block) and `c` (main block). -/
structure MbrIn (F : Type) where
  kept : F
  mfS : F
  mfV : F
  kfS : F
  kfV : F
  mainRows : F
  maskRows : F
  a : F
  c : F
deriving ProvableStruct

def mbrMain (K H : ℕ) (x : Var MbrIn (F P)) : Circuit (F P) Unit := do
  assertZero (x.a * (x.a - 1))
  assertZero ((1 - x.a) * x.maskRows)
  assertZero (x.a * (1 - x.kfS))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) (x.a * x.kfV)
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl)
    (x.a * (Expression.const (H : F P) - x.kfV - x.maskRows))
  assertZero (x.c * (x.c - 1))
  assertZero ((1 - x.c) * (1 - x.kept) * x.mainRows)
  assertZero (x.c * (1 - x.mfS))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) (x.c * x.mfV)
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl)
    (x.c * (Expression.const (K : F P) - x.mfV - x.mainRows))

instance mbrElaborated (K H : ℕ) : ElaboratedCircuit (F P) MbrIn unit (mbrMain K H) := by
  elaborate_circuit

def MbrSpec (K H : ℕ) (x : MbrIn (F P)) : Prop :=
  x.a * (x.a - 1) = 0 ∧ (1 - x.a) * x.maskRows = 0 ∧ x.a * (1 - x.kfS) = 0 ∧
    (x.a * x.kfV).val < 2 ^ 32 ∧ (x.a * ((H : F P) - x.kfV - x.maskRows)).val < 2 ^ 32 ∧
    x.c * (x.c - 1) = 0 ∧ (1 - x.c) * (1 - x.kept) * x.mainRows = 0 ∧ x.c * (1 - x.mfS) = 0 ∧
    (x.c * x.mfV).val < 2 ^ 32 ∧ (x.c * ((K : F P) - x.mfV - x.mainRows)).val < 2 ^ 32

theorem mbr_soundness (K H : ℕ) :
    GeneralFormalCircuit.Soundness (Input := MbrIn) (Output := unit) (F P) (mbrMain K H)
      (fun _ _ => True) (fun x _ _ => MbrSpec K H x) := by
  circuit_proof_start [mbrMain, Gadgets.ToBits.rangeCheck]
  exact h_holds

theorem mbr_completeness (K H : ℕ) :
    GeneralFormalCircuit.Completeness (Input := MbrIn) (Output := unit) (F P) (mbrMain K H)
      (fun x _ _ => MbrSpec K H x) (fun x _ _ => MbrSpec K H x) := by
  circuit_proof_start [mbrMain, Gadgets.ToBits.rangeCheck]
  exact ⟨h_assumptions, h_assumptions⟩

def Mbr (K H : ℕ) : GeneralFormalCircuit (F P) MbrIn unit where
  main := mbrMain K H
  elaborated := mbrElaborated K H
  Assumptions _ _ := True
  Spec x _ _ := MbrSpec K H x
  ProverAssumptions x _ _ := MbrSpec K H x
  ProverSpec x _ _ := MbrSpec K H x
  soundness := mbr_soundness K H
  completeness := mbr_completeness K H

/-- One read message: placed, stated, row counts of 32 bits, its tree one of the tree keys. -/
structure SlIn (nT : ℕ) (F : Type) where
  placed : F
  stated : F
  mainRows : F
  maskRows : F
  tree : F
  keys : Vector F nT
deriving ProvableStruct

def slMain (nT : ℕ) [NeZero nT] (x : Var (SlIn nT) (F P)) : Circuit (F P) Unit := do
  assertZero (x.placed - 1)
  assertZero (x.stated - 1)
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.mainRows
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.maskRows
  PosList.Mem nT ⟨x.tree, x.keys⟩

instance slElaborated (nT : ℕ) [NeZero nT] : ElaboratedCircuit (F P) (SlIn nT) unit (slMain nT) := by
  elaborate_circuit

def SlSpec (nT : ℕ) (x : SlIn nT (F P)) : Prop :=
  x.placed = 1 ∧ x.stated = 1 ∧ x.mainRows.val < 2 ^ 32 ∧ x.maskRows.val < 2 ^ 32 ∧
    ∃ s : Fin nT, x.tree = x.keys[s]

theorem sl_soundness (nT : ℕ) [NeZero nT] :
    GeneralFormalCircuit.Soundness (Input := SlIn nT) (Output := unit) (F P) (slMain nT)
      (fun _ _ => True) (fun x _ _ => SlSpec nT x) := by
  circuit_proof_start [slMain, Gadgets.ToBits.rangeCheck, PosList.Mem]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
  refine ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, h3, h4, ?_⟩
  obtain ⟨k, hk⟩ := h5
  exact ⟨k, by simpa using hk⟩

theorem sl_completeness (nT : ℕ) [NeZero nT] :
    GeneralFormalCircuit.Completeness (Input := SlIn nT) (Output := unit) (F P) (slMain nT)
      (fun x _ _ => SlSpec nT x) (fun x _ _ => SlSpec nT x) := by
  circuit_proof_start [slMain, Gadgets.ToBits.rangeCheck, PosList.Mem]
  obtain ⟨h1, h2, h3, h4, ⟨k, hk⟩⟩ := h_assumptions
  dsimp only at h1 h2 h3 h4 hk
  refine ⟨⟨by rw [h1, sub_self], by rw [h2, sub_self], h3, h4, ⟨k, by simpa using hk⟩⟩,
    h1, h2, h3, h4, ⟨k, hk⟩⟩

def Sl (nT : ℕ) [NeZero nT] : GeneralFormalCircuit (F P) (SlIn nT) unit where
  main := slMain nT
  elaborated := slElaborated nT
  Assumptions _ _ := True
  Spec x _ _ := SlSpec nT x
  ProverAssumptions x _ _ := SlSpec nT x
  ProverSpec x _ _ := SlSpec nT x
  soundness := sl_soundness nT
  completeness := sl_completeness nT


/-- One part slot of a tree: its id is one of the read messages', and G9's tests (a part with
answers has the shared list; at `oneList` that list has at most one entry). -/
structure PtIn (G n : ℕ) (F : Type) where
  key : F
  answers : F
  gLen : F
  oneList : F
  refLen : F
  nn : F
  g : Vector F G
  ref : Vector F G
  ids : Vector F n
deriving ProvableStruct

def ptMain (G n : ℕ) [NeZero n] (x : Var (PtIn G n) (F P)) : Circuit (F P) Unit := do
  PosList.Mem n ⟨x.key, x.ids⟩
  assertZero (x.answers * (x.gLen - x.refLen))
  Circuit.forEach (Vector.ofFn fun j : Fin G => x.answers * (x.g[j] - x.ref[j])) fun e =>
    assertZero e
  assertZero (x.oneList * x.answers * x.nn)

instance ptElaborated (G n : ℕ) [NeZero n] : ElaboratedCircuit (F P) (PtIn G n) unit (ptMain G n) := by
  elaborate_circuit

def PtSpec (G n : ℕ) (x : PtIn G n (F P)) : Prop :=
  (∃ k : Fin n, x.key = x.ids[k]) ∧ x.answers * (x.gLen - x.refLen) = 0 ∧
    (∀ j : Fin G, x.answers * (x.g[j] - x.ref[j]) = 0) ∧ x.oneList * x.answers * x.nn = 0

theorem pt_soundness (G n : ℕ) [NeZero n] :
    GeneralFormalCircuit.Soundness (Input := PtIn G n) (Output := unit) (F P) (ptMain G n)
      (fun _ _ => True) (fun x _ _ => PtSpec G n x) := by
  circuit_proof_start [ptMain, PosList.Mem]
  obtain ⟨⟨k, hk⟩, h2, h3, h4⟩ := h_holds
  obtain ⟨e1, e2, e3, e4, e5, e6, hg, hr, e9⟩ := h_input
  refine ⟨⟨k, by simpa using hk⟩, h2, fun j => ?_, h4⟩
  rw [← hg, ← hr]
  simp only [Fin.getElem_fin, Vector.getElem_map]
  exact h3 j

theorem pt_completeness (G n : ℕ) [NeZero n] :
    GeneralFormalCircuit.Completeness (Input := PtIn G n) (Output := unit) (F P) (ptMain G n)
      (fun x _ _ => PtSpec G n x) (fun x _ _ => PtSpec G n x) := by
  circuit_proof_start [ptMain, PosList.Mem]
  obtain ⟨⟨k, hk⟩, h2, h3, h4⟩ := h_assumptions
  obtain ⟨e1, e2, e3, e4, e5, e6, hg, hr, e9⟩ := h_input
  refine ⟨⟨⟨k, by simpa using hk⟩, h2, fun j => ?_, h4⟩, ⟨k, hk⟩, h2, h3, h4⟩
  have := h3 j
  simp only [Fin.getElem_fin] at this
  rw [← hg, ← hr] at this
  simp only [Vector.getElem_map] at this
  exact this

def Pt (G n : ℕ) [NeZero n] : GeneralFormalCircuit (F P) (PtIn G n) unit where
  main := ptMain G n
  elaborated := ptElaborated G n
  Assumptions _ _ := True
  Spec x _ _ := PtSpec G n x
  ProverAssumptions x _ _ := PtSpec G n x
  ProverSpec x _ _ := PtSpec G n x
  soundness := pt_soundness G n
  completeness := pt_completeness G n

/-- One tree slot, with its advice and the read messages' ids. -/
structure TrIn (NP G n : ℕ) (F : Type) where
  t : TreeC NP G F
  a : TreeA G F
  ids : Vector F n
deriving ProvableStruct

instance (G : ℕ) : Inhabited (Var (PartC G) (F P)) := ⟨⟨0, 0, 0, Vector.replicate G 0⟩⟩

/-- A part slot's cells, with the tree's shared ones. -/
def ptOf {NP G n : ℕ} {E : Type} (x : TrIn NP G n E) (pc : PartC G E) : PtIn G n E :=
  ⟨pc.key, pc.answers, pc.gLen, x.t.oneList, x.a.refLen, x.a.nn, pc.g, x.a.ref, x.ids⟩

def trMain (L NP G n : ℕ) [NeZero n] (x : Var (TrIn NP G n) (F P)) : Circuit (F P) Unit := do
  assertZero (x.t.treeIn - 1)
  assertZero (x.t.oneList * x.t.lists)
  assertZero (x.t.logN - Expression.const (L : F P))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.t.nParts
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) (Expression.const (NP : F P) - x.t.nParts)
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a.refLen
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) (Expression.const (G : F P) - x.a.refLen)
  assertZero (x.a.nn - x.a.refLen * (x.a.refLen - 1))
  Circuit.forEach x.t.parts fun pc => Pt G n (ptOf x pc)

instance trElaborated (L NP G n : ℕ) [NeZero n] :
    ElaboratedCircuit (F P) (TrIn NP G n) unit (trMain L NP G n) := by
  elaborate_circuit

def TrSpec (L NP G n : ℕ) (x : TrIn NP G n (F P)) : Prop :=
  x.t.treeIn = 1 ∧ x.t.oneList * x.t.lists = 0 ∧ x.t.logN = (L : F P) ∧
    x.t.nParts.val < 2 ^ 32 ∧ ((NP : F P) - x.t.nParts).val < 2 ^ 32 ∧
    x.a.refLen.val < 2 ^ 32 ∧ ((G : F P) - x.a.refLen).val < 2 ^ 32 ∧
    x.a.nn = x.a.refLen * (x.a.refLen - 1) ∧ ∀ p : Fin NP, PtSpec G n (ptOf x x.t.parts[p])

theorem partC_eval (env : Environment (F P)) {G : ℕ} (v : Var (PartC G) (F P)) :
    eval env v = ⟨Expression.eval env v.key, Expression.eval env v.answers,
      Expression.eval env v.gLen, v.g.map (Expression.eval env)⟩ := by
  obtain ⟨a, b, c, d⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem tree_eval (env : Environment (F P)) {NP G : ℕ} (v : Var (TreeC NP G) (F P)) :
    eval env v = ⟨Expression.eval env v.key, Expression.eval env v.treeIn,
      Expression.eval env v.nParts, Expression.eval env v.oneList, Expression.eval env v.lists,
      Expression.eval env v.logN, v.parts.map (eval env)⟩ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem treeA_eval (env : Environment (F P)) {G : ℕ} (v : Var (TreeA G) (F P)) :
    eval env v = ⟨Expression.eval env v.refLen, Expression.eval env v.nn,
      v.ref.map (Expression.eval env)⟩ := by
  obtain ⟨a, b, c⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem ptOf_eval (env : Environment (F P)) {NP G n : ℕ} (v : Var (TrIn NP G n) (F P))
    (pc : Var (PartC G) (F P)) :
    eval env (ptOf v pc) = ⟨Expression.eval env pc.key, Expression.eval env pc.answers,
      Expression.eval env pc.gLen, Expression.eval env v.t.oneList, Expression.eval env v.a.refLen,
      Expression.eval env v.a.nn, pc.g.map (Expression.eval env), v.a.ref.map (Expression.eval env),
      v.ids.map (Expression.eval env)⟩ := by
  obtain ⟨t, a, ids⟩ := v
  obtain ⟨k, an, gl, g⟩ := pc
  first | rfl | simp only [circuit_norm, explicit_provable_type, ptOf]

theorem tr_soundness (L NP G n : ℕ) [NeZero n] :
    GeneralFormalCircuit.Soundness (Input := TrIn NP G n) (Output := unit) (F P) (trMain L NP G n)
      (fun _ _ => True) (fun x _ _ => TrSpec L NP G n x) := by
  circuit_proof_start [trMain, Gadgets.ToBits.rangeCheck, Pt]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h_holds
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7⟩, ⟨a1, a2, a3⟩, hids⟩ := h_input
  refine ⟨sub_eq_zero.1 h1, h2, sub_eq_zero.1 h3, h4, h5, h6, h7, sub_eq_zero.1 h8, fun p => ?_⟩
  have := h9 p
  rw [← ProvableStruct.eval_eq_eval, ptOf_eval] at this
  dsimp only at this
  rw [t4, a1, a2, a3, hids] at this
  simp only [ptOf]
  rw [← t7, Fin.getElem_fin, ← getElem_eval_vector, partC_eval]
  exact this

theorem tr_completeness (L NP G n : ℕ) [NeZero n] :
    GeneralFormalCircuit.Completeness (Input := TrIn NP G n) (Output := unit) (F P) (trMain L NP G n)
      (fun x _ _ => TrSpec L NP G n x) (fun x _ _ => TrSpec L NP G n x) := by
  circuit_proof_start [trMain, Gadgets.ToBits.rangeCheck, Pt]
  have hA := h_assumptions
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hA
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7⟩, ⟨a1, a2, a3⟩, hids⟩ := h_input
  refine ⟨⟨by rw [h1, sub_self], h2, by rw [h3, sub_self], h4, h5, h6, h7, by rw [h8, sub_self],
    fun p => ?_⟩, h_assumptions⟩
  have := h9 p
  simp only [ptOf] at this
  rw [← t7, Fin.getElem_fin, ← getElem_eval_vector, partC_eval] at this
  rw [← ProvableStruct.eval_eq_eval, ptOf_eval]
  dsimp only
  rw [t4, a1, a2, a3, hids]
  exact this

def Tr (L NP G n : ℕ) [NeZero n] : GeneralFormalCircuit (F P) (TrIn NP G n) unit where
  main := trMain L NP G n
  elaborated := trElaborated L NP G n
  Assumptions _ _ := True
  Spec x _ _ := TrSpec L NP G n x
  ProverAssumptions x _ _ := TrSpec L NP G n x
  ProverSpec x _ _ := TrSpec L NP G n x
  soundness := tr_soundness L NP G n
  completeness := tr_completeness L NP G n


/-! ## 6. The switch's spec, and what it means against upstream -/

section spec
variable {m nT NP G : ℕ}

/-- A read message's cells: member `w`'s slot, or the fresh mask's (`w ≥ m`). -/
def slotAt (x : LiveIn m nT NP G (F P)) (w : ℕ) : SlotC (F P) :=
  if h : w < m then x.slot[w] else x.fresh

/-- The tree slots' keys. -/
def keysOf {E : Type} (x : LiveIn m nT NP G E) : Vector E nT := x.tree.map (·.key)

/-- The read messages' ids: the members', then the fresh mask's. -/
def idsC {E : Type} (x : LiveIn m nT NP G E) : Vector E (m + 1) :=
  (x.slot.map (·.key)).push x.fresh.key

def mbrOf {E : Type} (x : LiveIn m nT NP G E) (w : Fin m) : MbrIn E :=
  ⟨x.mem[w].kept, x.mem[w].mfS, x.mem[w].mfV, x.mem[w].kfS, x.mem[w].kfV, x.slot[w].mainRows,
    x.slot[w].maskRows, x.madv[w].a, x.madv[w].c⟩

def slOf {E : Type} (x : LiveIn m nT NP G E) (y : SlotC E) : SlIn nT E :=
  ⟨y.placed, y.stated, y.mainRows, y.maskRows, y.tree, keysOf x⟩

def trOf {E : Type} (x : LiveIn m nT NP G E) (s : Fin nT) : TrIn NP G (m + 1) E :=
  ⟨x.tree[s], x.tadv[s], idsC x⟩

/-- **The switch circuit's spec** (plan parameters: `m` members, layout `kp`, `hp`, range `L`). -/
structure LiveSpec (m nT NP G kp hp L : ℕ) (x : LiveIn m nT NP G (F P)) : Prop where
  masks : x.s.masks = 2
  memSize : x.s.memSize = (m : F P)
  k : x.s.k = (kp : F P)
  h : x.s.h = (hp : F P)
  gammaLen : x.s.gammaLen = (kp : F P)
  keptSize : x.s.keptSize = (m : F P)
  mfSize : x.s.mfSize = (m : F P)
  kfSize : x.s.kfSize = (m : F P)
  freshMask : x.fresh.maskRows = ((2 ^ hp : ℕ) : F P)
  hk : hp ≤ kp
  keptSum : ∑ w : Fin m, x.mem[w].kept * x.slot[w].mainRows = x.s.keptRows
  mbr : ∀ w : Fin m, MbrSpec (2 ^ kp) (2 ^ hp) (mbrOf x w)
  slot : ∀ w : Fin m, SlSpec nT (slOf x x.slot[w])
  freshSl : SlSpec nT (slOf x x.fresh)
  tree : ∀ s : Fin nT, TrSpec L NP G (m + 1) (trOf x s)

theorem idsC_get (x : LiveIn m nT NP G (F P)) (w : ℕ) (hw : w < m + 1) :
    (idsC x)[w] = (slotAt x w).key := by
  unfold idsC slotAt
  by_cases h : w < m
  · rw [dif_pos h, Vector.getElem_push_lt h, Vector.getElem_map]
  · have e : w = m := by omega
    subst e
    rw [dif_neg h, Vector.getElem_push_eq]

theorem keysOf_get (x : LiveIn m nT NP G (F P)) (s : Fin nT) : (keysOf x)[s] = x.tree[s].key := by
  unfold keysOf; simp

theorem range_sum (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, range_sum f n, Finset.sum_range_succ]
    simp

theorem colFits_of_spec {Ly : GroupLayout} {w nM nZ K H : ℕ} {y : MbrIn (F P)}
    (hK : K < 2 ^ 32) (hH : H < 2 ^ 32) (hS : MbrSpec K H y)
    (rk : y.kept.val = bn (Ly.kept.getD w false))
    (rmS : y.mfS.val = bn (Ly.mainFirst.getD w none).isSome)
    (rmV : y.mfV.val = (Ly.mainFirst.getD w none).getD 0)
    (rkS : y.kfS.val = bn (Ly.maskFirst.getD w none).isSome)
    (rkV : y.kfV.val = (Ly.maskFirst.getD w none).getD 0)
    (rM : y.mainRows.val = nM) (rZ : y.maskRows.val = nZ) (hM : nM < 2 ^ 32) (hZ : nZ < 2 ^ 32) :
    colFitsB Ly w nM nZ K H = true := by
  obtain ⟨a1, a2, a3, a4, a5, c1, c2, c3, c4, c5⟩ := hS
  unfold colFitsB
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rcases bit_cases a1 with ha | ha
    · left
      rw [ha, sub_zero, one_mul] at a2
      exact (cell_zero rZ).1 a2
    · right
      rw [ha, one_mul, sub_eq_zero] at a3
      have hs := bn_true ((cell_one rkS).1 a3.symm)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
      rw [hf, Option.getD_some] at rkV
      rw [ha, one_mul] at a4 a5
      have := le_of_r3 hH a4 (by rw [rZ]; exact hZ) a5
      rw [rkV, rZ] at this
      simp only [hf, decide_eq_true_eq]
      exact this
  · rcases bit_cases c1 with hc | hc
    · left
      rw [hc, sub_zero, one_mul] at c2
      rcases mul_eq_zero.1 c2 with h | h
      · left; exact bn_true ((cell_one rk).1 (sub_eq_zero.1 h).symm)
      · right; exact (cell_zero rM).1 h
    · right
      rw [hc, one_mul, sub_eq_zero] at c3
      have hs := bn_true ((cell_one rmS).1 c3.symm)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hs
      rw [hf, Option.getD_some] at rmV
      rw [hc, one_mul] at c4 c5
      have := le_of_r3 hK c4 (by rw [rM]; exact hM) c5
      rw [rmV, rM] at this
      simp only [hf, decide_eq_true_eq]
      exact this

theorem ids_eq {i : SwIn} (hmasks : i.old.masks = 2) :
    idsOf i = i.old.layout.members.push i.old.fresh := by
  unfold idsOf singleRowsOracles; simp [hmasks]

theorem ids_size {i : SwIn} {m : ℕ} (hmasks : i.old.masks = 2)
    (hmem : i.old.layout.members.size = m) : (idsOf i).size = m + 1 := by
  rw [ids_eq hmasks, Array.size_push, hmem]

theorem ids_get {i : SwIn} {m : ℕ} (hmasks : i.old.masks = 2) (hmem : i.old.layout.members.size = m)
    {w : ℕ} (hw : w < m) :
    (idsOf i)[w]'(by rw [ids_size hmasks hmem]; omega) = i.old.layout.members.getD w 0 := by
  simp only [ids_eq hmasks]
  rw [Array.getElem_push, dif_pos (by omega), Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by omega), Option.getD_some]

theorem ids_fresh {i : SwIn} {m : ℕ} (hmasks : i.old.masks = 2)
    (hmem : i.old.layout.members.size = m) :
    (idsOf i)[m]'(by rw [ids_size hmasks hmem]; omega) = i.old.fresh := by
  simp only [ids_eq hmasks]
  rw [Array.getElem_push, dif_neg (by omega)]

/-- The read messages' cells, uniform: slot `w` holds the record's message `(idsOf i)[w]`. -/
theorem slot_rep {x : LiveIn m nT NP G (F P)} {i : SwIn} (R : LiveRep x i)
    (hmasks : i.old.masks = 2) (hmem : i.old.layout.members.size = m) (w : ℕ) (hw : w < m + 1) :
    SlotRep (slotAt x w) i.st i.book ((idsOf i)[w]'(by rw [ids_size hmasks hmem]; exact hw)) := by
  by_cases h : w < m
  · simp only [slotAt, dif_pos h]
    rw [ids_get hmasks hmem h]
    exact R.slot ⟨w, h⟩
  · have e' : w = m := by omega
    subst e'
    simp only [slotAt, dif_neg h]
    rw [ids_fresh hmasks hmem]
    exact R.fresh

theorem idsC_val {x : LiveIn m nT NP G (F P)} {i : SwIn} (R : LiveRep x i)
    (hmasks : i.old.masks = 2) (hmem : i.old.layout.members.size = m) (k : ℕ) (hk : k < m + 1) :
    ((idsC x)[k]).val = (idsOf i)[k]'(by rw [ids_size hmasks hmem]; exact hk) := by
  rw [idsC_get x k hk]
  exact (slot_rep R hmasks hmem k hk).key

/-- The read messages, uniform: slot `w` holds the record's message `(idsOf i)[w]`. -/
theorem slot_facts {x : LiveIn m nT NP G (F P)} {i : SwIn} {kp hp L : ℕ} (R : LiveRep x i)
    (S : LiveSpec m nT NP G kp hp L x) (hmasks : i.old.masks = 2)
    (hmem : i.old.layout.members.size = m) (w : ℕ) (hw : w < m + 1) :
    ∃ hw' : w < (idsOf i).size,
      SlotRep (slotAt x w) i.st i.book ((idsOf i)[w]'hw') ∧ SlSpec nT (slOf x (slotAt x w)) := by
  refine ⟨by rw [ids_size hmasks hmem]; exact hw, ?_⟩
  by_cases h : w < m
  · simp only [slotAt, dif_pos h]
    rw [ids_get hmasks hmem h]
    exact ⟨R.slot ⟨w, h⟩, S.slot ⟨w, h⟩⟩
  · have e' : w = m := by omega
    subst e'
    simp only [slotAt, dif_neg h]
    rw [ids_fresh hmasks hmem]
    exact ⟨R.fresh, S.freshSl⟩

/-- What a tree slot's cells give: the book has the tree, G10, the range `L`, its parts are read
messages, and G9. -/
theorem tree_facts {x : LiveIn m nT NP G (F P)} {i : SwIn} {kp hp L : ℕ} (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) (hL : L < P) (R : LiveRep x i) (S : LiveSpec m nT NP G kp hp L x)
    (hmasks : i.old.masks = 2) (hmem : i.old.layout.members.size = m) (s : Fin nT) :
    i.book.trees[x.tree[s].key.val]? = some (treeAt i.book x.tree[s].key.val) ∧
    ((treeAt i.book x.tree[s].key.val).oneList = true →
      (treeAt i.book x.tree[s].key.val).lists = 0) ∧
    (treeAt i.book x.tree[s].key.val).shape.logN = L ∧
    (∀ q ∈ (treeAt i.book x.tree[s].key.val).parts.toList, q ∈ (idsOf i).toList) ∧
    g9 i.st (treeAt i.book x.tree[s].key.val) = true := by
  have TR := R.tree s
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := S.tree s
  simp only [trOf] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  have r1 := TR.treeIn
  have r2 := TR.nParts
  have r3 := TR.oneList
  have r4 := TR.lists
  have r5 := TR.logN
  have r6 := TR.parts
  generalize ht : x.tree[s].key.val = t at r1 r2 r3 r4 r5 r6 ⊢
  generalize hT : treeAt i.book t = tree at r2 r3 r4 r5 r6 ⊢
  -- the tree is in the book
  have hin : i.book.trees[t]? = some tree := by
    have := bn_true ((cell_one r1).1 t1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
    rw [hy, ← hT, treeAt, hy, Option.getD_some]
  have hsize : tree.parts.size ≤ NP := by
    have := le_of_r2 hNP t4 t5
    rw [r2] at this
    exact this
  have hrefLen : (x.tadv[s].refLen).val ≤ G := le_of_r2 hG t6 t7
  -- each part slot below the count is the tree's part
  have hpart : ∀ p (hp : p < tree.parts.size), PartRep (x.tree[s].parts[p]'(by omega)) i.st
      tree.parts[p] := by
    intro p hp
    have := r6 ⟨p, by omega⟩
    have e : partAt tree p = tree.parts[p] := by
      rw [partAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some]
    rw [e] at this
    exact this
  refine ⟨hin, fun h1 => ?_, ?_, fun q hq => ?_, ?_⟩
  · rcases mul_eq_zero.1 t2 with h | h
    · have := bn_false ((cell_zero r3).1 h)
      rw [h1] at this; cases this
    · exact (cell_zero r4).1 h
  · exact (cell_nat r5 hL).1 t3
  · obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hq
    rw [Array.length_toList] at hp
    obtain ⟨⟨k, hk⟩, -, -, -⟩ := t9 ⟨p, by omega⟩
    simp only [ptOf] at hk
    have PR := hpart p hp
    obtain ⟨hw', SR, -⟩ := slot_facts R S hmasks hmem k k.isLt
    simp only [Fin.getElem_fin] at hk
    rw [idsC_get x k k.isLt] at hk
    have e := (cell_eq PR.key SR.key).1 (by simpa using hk)
    rw [Array.getElem_toList, e]
    exact Array.getElem_mem_toList _
  · -- G9: every part with answers has the groups `R0`
    let R0 : List ℕ := (List.range (x.tadv[s].refLen).val).map fun j =>
      if h : j < G then (x.tadv[s].ref[j]).val else 0
    have hrel : ∀ p (hp : p < tree.parts.size) (xo : Oracle), i.st.oracles[tree.parts[p]]? = some xo →
        xo.shape.answers ≠ 0 → xo.groups = R0 ∧ (x.tree[s].parts[p]'(by omega)).answers ≠ 0 := by
      intro p hp xo hxo h0
      have PR := hpart p hp
      obtain ⟨-, u2, u3, -⟩ := t9 ⟨p, by omega⟩
      simp only [ptOf] at u2 u3
      have hans : (x.tree[s].parts[p]'(by omega)).answers ≠ 0 := by
        intro hz
        have := (cell_zero PR.answers).1 hz
        simp [answersOf, hxo] at this
        exact h0 this
      have hgs : groupsOf i.st tree.parts[p] = xo.groups := by simp [groupsOf, hxo]
      refine ⟨?_, hans⟩
      have hlen : xo.groups.length = (x.tadv[s].refLen).val := by
        have := (mul_eq_zero.1 u2).resolve_left hans
        rw [← hgs, ← PR.gLen]
        exact congrArg ZMod.val (sub_eq_zero.1 this)
      apply List.ext_getElem
      · simp [R0, hlen]
      · intro n h1 h2
        have hnG : n < G := by omega
        have hj := (mul_eq_zero.1 (u3 ⟨n, hnG⟩)).resolve_left hans
        have hv := PR.g ⟨n, hnG⟩
        rw [hgs] at hv
        simp only [R0, List.getElem_map, List.getElem_range, dif_pos hnG]
        rw [← List.getD_eq_getElem _ 0 h1, ← hv]
        exact congrArg ZMod.val (sub_eq_zero.1 hj)
    apply g9_of R0
    · intro a ha
      obtain ⟨o, ho, xo, hxo, h0, rfl⟩ := mem_relList.1 ha
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ho
      rw [Array.length_toList] at hp
      rw [Array.getElem_toList] at hxo
      exact (hrel p hp xo hxo h0).1
    · intro h1 hne
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨o, ho, xo, hxo, h0, -⟩ := mem_relList.1 ha
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ho
      rw [Array.length_toList] at hp
      rw [Array.getElem_toList] at hxo
      have hans := (hrel p hp xo hxo h0).2
      obtain ⟨-, -, -, u4⟩ := t9 ⟨p, by omega⟩
      simp only [ptOf] at u4
      have h1c : x.tree[s].oneList = 1 := by
        rw [cell_one r3, h1]; rfl
      rw [h1c, one_mul] at u4
      have hnn := (mul_eq_zero.1 u4).resolve_left hans
      rw [hnn] at t8
      have hr : (x.tadv[s].refLen).val ≤ 1 := by
        rcases mul_eq_zero.1 t8.symm with h | h
        · rw [h, ZMod.val_zero]; omega
        · rw [sub_eq_zero.1 h, val_one']
      simp only [R0, List.length_map, List.length_range]
      exact hr

/-- **Soundness against upstream**: where the cells hold the live record (`LiveRep`) and meet the
circuit's spec, the reading's places are `plOf i`, and `staticOk` and `g16Ok` say yes. -/
theorem ok_of_spec {m nT NP G kp hp L : ℕ} (hm : m < 2 ^ 31) (hkp : kp < 32) (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) (hL : L < P) {x : LiveIn m nT NP G (F P)} {i : SwIn}
    (R : LiveRep x i) (S : LiveSpec m nT NP G kp hp L x) :
    placesOf i = some (plOf i) ∧ staticOk i L = true ∧ g16Ok i (plOf i) = true := by
  have hP := P_eq
  have hK : 2 ^ kp < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hkp
  have hH : 2 ^ hp < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by have := S.hk; omega)
  have hmasks : i.old.masks = 2 := by
    have := R.scal.masks; rw [S.masks, val_two'] at this; exact this.symm
  have hmem : i.old.layout.members.size = m := by
    have := R.scal.memSize; rw [S.memSize, val_nat (by omega)] at this; exact this.symm
  have hk : i.old.layout.k = kp := by
    have := R.scal.k; rw [S.k, val_nat (by omega)] at this; exact this.symm
  have hh : i.old.layout.h = hp := by
    have := R.scal.h; rw [S.h, val_nat (by have := S.hk; omega)] at this; exact this.symm
  have hgam : i.old.gamma.length = kp := by
    have := R.scal.gammaLen; rw [S.gammaLen, val_nat (by omega)] at this; exact this.symm
  have hks : i.old.layout.kept.size = m := by
    have := R.scal.keptSize; rw [S.keptSize, val_nat (by omega)] at this; exact this.symm
  have hmf : i.old.layout.mainFirst.size = m := by
    have := R.scal.mfSize; rw [S.mfSize, val_nat (by omega)] at this; exact this.symm
  have hkf : i.old.layout.maskFirst.size = m := by
    have := R.scal.kfSize; rw [S.kfSize, val_nat (by omega)] at this; exact this.symm
  have hsz : (idsOf i).size = m + 1 := by
    unfold idsOf singleRowsOracles; simp [hmasks, hmem]
  -- per read message
  have hslot : ∀ w (hw : w < (idsOf i).size),
      (i.book.place[(idsOf i)[w]]?).isSome = true ∧ (i.st.oracles[(idsOf i)[w]]?).isSome = true ∧
      mainRowsOf i.st (idsOf i)[w] < 2 ^ 32 ∧ maskRowsOf i.st (idsOf i)[w] < 2 ^ 32 ∧
      ∃ s : Fin nT, ((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1 = x.tree[s].key.val := by
    intro w hw
    obtain ⟨hw', SR, l1, l2, l3, l4, ⟨s, hs⟩⟩ := slot_facts R S hmasks hmem w (by omega)
    simp only [slOf] at l1 l2 l3 l4 hs
    refine ⟨bn_true ((cell_one SR.placed).1 l1), bn_true ((cell_one SR.stated).1 l2),
      SR.mainRows ▸ l3, SR.maskRows ▸ l4, s, ?_⟩
    rw [keysOf_get] at hs
    rw [← SR.tree, hs]
  have hmemIds : ∀ o ∈ (idsOf i).toList, ∃ w, ∃ hw : w < (idsOf i).size, (idsOf i)[w] = o := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem ho
    rw [Array.length_toList] at hw
    exact ⟨w, hw, by rw [Array.getElem_toList]⟩
  have hplaced : ∀ o ∈ (idsOf i).toList, (i.book.place[o]?).isSome = true := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := hmemIds o ho
    exact (hslot w hw).1
  have hpl := placesOf_eq hplaced
  -- the opened trees are tree slots
  have htrees : ∀ t ∈ treesOf (plOf i), ∃ s : Fin nT, x.tree[s].key.val = t := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_treesOf_iff.1 ht
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hy
    rw [Array.length_toList, plOf_size] at hw
    obtain ⟨s, hs⟩ := (hslot w hw).2.2.2.2
    refine ⟨s, ?_⟩
    rw [← hs, Array.getElem_toList]
    simp [plOf]
  have hfacts := tree_facts hNP hG hL R S hmasks hmem
  refine ⟨hpl, ?_, ?_⟩
  · unfold staticOk
    rw [hpl]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.all_eq_true]
      intro t ht
      obtain ⟨s, rfl⟩ := htrees t ht
      obtain ⟨hin, -, -, hsub, -⟩ := hfacts s
      rw [hin]
      show (treeAt i.book x.tree[s].key.val).parts.all (idsOf i).contains = true
      rw [← Array.all_toList, List.all_eq_true]
      intro q hq
      simpa using hsub q hq
    · refine openS_of_facts _ _ (nodup_treesOf _) (fun _ _ => rfl) fun t ht => ?_
      obtain ⟨s, rfl⟩ := htrees t ht
      obtain ⟨hin, h10, hL', -, h9⟩ := hfacts s
      exact ⟨_, hin, h9, h10, hL'⟩
    · refine Array.all_eq_true_iff_forall_mem.2 fun y hy => ?_
      have hy' : y ∈ ((idsOf i).zip (plOf i)).toList := Array.mem_toList_iff.2 hy
      rw [Array.toList_zip] at hy'
      obtain ⟨w, hw, e⟩ := hmemIds y.1 (List.of_mem_zip hy').1
      rw [← e]
      exact (hslot w hw).2.1
  · -- G16's static part
    have hcolw : ∀ w (hw : w < (idsOf i).size), ∃ xo, i.st.oracles[(idsOf i)[w]]? = some xo ∧
        hasCol i (plOf i) w = true ∧ (srcB i (plOf i) w).1.size = xo.shape.mainRows ∧
        (srcB i (plOf i) w).2.size = xo.shape.maskRows := by
      intro w hw
      obtain ⟨-, hst, -, -, s, hs⟩ := hslot w hw
      obtain ⟨xo, hxo⟩ := Option.isSome_iff_exists.1 hst
      obtain ⟨hin, -⟩ := hfacts s
      rw [← hs] at hin
      exact ⟨xo, hxo, src_of hw hin hxo⟩
    refine g16_of hmasks ?_ (fun w hw => ?_) (fun w hw => ?_) ?_ ?_
    · simp [VerifiableInference.Desc.Own.shapeFits, hgam, hk, hh, S.hk, hks, hmf, hkf, hmem]
    · obtain ⟨xo, -, hc, -⟩ := hcolw w (by omega)
      exact hc
    · obtain ⟨xo, hxo, -, h1, h2⟩ := hcolw w (by omega)
      have hw' : w < m := by omega
      have MR : MemRep x.mem[w] i.old.layout w := R.mem ⟨w, hw'⟩
      have SR : SlotRep x.slot[w] i.st i.book (i.old.layout.members.getD w 0) := R.slot ⟨w, hw'⟩
      rw [← ids_get hmasks hmem hw'] at SR
      have e1 : mainRowsOf i.st (idsOf i)[w] = xo.shape.mainRows := by simp [mainRowsOf, hxo]
      have e2 : maskRowsOf i.st (idsOf i)[w] = xo.shape.maskRows := by simp [maskRowsOf, hxo]
      obtain ⟨-, -, b3, b4, -⟩ := hslot w (by omega)
      rw [h1, h2, hk, hh]
      exact colFits_of_spec hK hH (S.mbr ⟨w, hw'⟩) MR.kept MR.mfS MR.mfV MR.kfS MR.kfV
        (SR.mainRows.trans e1) (SR.maskRows.trans e2) (e1 ▸ b3) (e2 ▸ b4)
    · have hv := val_sum hm (fun w => x.mem[w].kept) (fun w => x.slot[w].mainRows)
        (fun w => by simp only; rw [(R.mem w).kept]; exact bn_lt _)
        (fun w => by
          simp only
          rw [(R.slot w).mainRows, ← ids_get hmasks hmem w.isLt]
          exact (hslot w (by omega)).2.2.1)
      simp only at hv
      rw [keptCount_sum, hmem, range_sum, Finset.sum_range, ← R.scal.keptRows, ← S.keptSum, hv]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨xo, hxo, -, h1, -⟩ := hcolw w (by omega)
      rw [(R.mem w).kept, (R.slot w).mainRows, h1, ← ids_get hmasks hmem w.isLt]
      simp [mainRowsOf, hxo]
    · obtain ⟨xo, hxo, -, -, h2⟩ := hcolw m (by omega)
      have FR := R.fresh
      rw [← ids_fresh hmasks hmem] at FR
      rw [hmem, h2, hh]
      have := FR.maskRows
      rw [S.freshMask, val_nat (lt_trans hH (by rw [hP]; norm_num))] at this
      simp only [maskRowsOf, hxo, Option.map_some, Option.getD_some] at this
      exact this.symm

end spec


/-! ## 7. Completeness against upstream: the honest cells meet the spec -/

section complete
variable {m nT NP G : ℕ}

/-- **The honest advice**: the selectors are "has mask rows" and "has main rows that are not kept";
a tree's shared list is the first groups list of `relList`. -/
structure AdvRep (x : LiveIn m nT NP G (F P)) (i : SwIn) : Prop where
  a : ∀ w : Fin m, (x.madv[w].a).val = bn (maskRowsOf i.st (i.old.layout.members.getD w 0) != 0)
  c : ∀ w : Fin m, (x.madv[w].c).val = bn (!(i.old.layout.kept.getD w false ||
    mainRowsOf i.st (i.old.layout.members.getD w 0) == 0))
  refLen : ∀ s : Fin nT,
    (x.tadv[s].refLen).val = (refOf i.st (treeAt i.book x.tree[s].key.val)).length
  nn : ∀ s : Fin nT, (x.tadv[s].nn).val = (refOf i.st (treeAt i.book x.tree[s].key.val)).length *
    ((refOf i.st (treeAt i.book x.tree[s].key.val)).length - 1)
  ref : ∀ (s : Fin nT) (j : Fin G),
    (x.tadv[s].ref[j]).val = (refOf i.st (treeAt i.book x.tree[s].key.val)).getD j 0

/-- **What the honest side must supply besides `staticOk` and `g16Ok`**: the sizes are the plan
parameters, the tree slots are exactly the opened trees, parts and shared groups lists fit the
capacities, and the read messages' row counts have 32 bits. -/
structure LiveFits (m nT NP G kp hp : ℕ) (x : LiveIn m nT NP G (F P)) (i : SwIn) : Prop where
  members : i.old.layout.members.size = m
  k : i.old.layout.k = kp
  h : i.old.layout.h = hp
  keysIn : ∀ s : Fin nT, x.tree[s].key.val ∈ treesOf (plOf i)
  keysCover : ∀ t ∈ treesOf (plOf i), ∃ s : Fin nT, x.tree[s].key.val = t
  parts : ∀ t ∈ treesOf (plOf i),
    0 < (treeAt i.book t).parts.size ∧ (treeAt i.book t).parts.size ≤ NP
  groups : ∀ t ∈ treesOf (plOf i), (refOf i.st (treeAt i.book t)).length ≤ G
  small : ∀ o ∈ (idsOf i).toList, mainRowsOf i.st o < 2 ^ 32 ∧ maskRowsOf i.st o < 2 ^ 32

theorem cell_bit {a : F P} {b : Bool} (h : a.val = bn b) : a * (a - 1) = 0 := by
  cases b
  · rw [(cell_zero h).2 rfl, zero_mul]
  · rw [(cell_one h).2 rfl, sub_self, mul_zero]

/-- The converse of `colFits_of_spec`, at the honest selectors. -/
theorem spec_of_colFits {Ly : GroupLayout} {w nM nZ K H : ℕ} {y : MbrIn (F P)}
    (hK : K < 2 ^ 32) (hH : H < 2 ^ 32) (hc : colFitsB Ly w nM nZ K H = true)
    (rk : y.kept.val = bn (Ly.kept.getD w false))
    (rmS : y.mfS.val = bn (Ly.mainFirst.getD w none).isSome)
    (rmV : y.mfV.val = (Ly.mainFirst.getD w none).getD 0)
    (rkS : y.kfS.val = bn (Ly.maskFirst.getD w none).isSome)
    (rkV : y.kfV.val = (Ly.maskFirst.getD w none).getD 0)
    (rM : y.mainRows.val = nM) (rZ : y.maskRows.val = nZ)
    (ra : y.a.val = bn (nZ != 0)) (rc : y.c.val = bn (!(Ly.kept.getD w false || nM == 0))) :
    MbrSpec K H y := by
  unfold colFitsB at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  refine ⟨cell_bit ra, ?_, ?_, ?_, ?_, cell_bit rc, ?_, ?_, ?_, ?_⟩
  · by_cases hz : nZ = 0
    · rw [(cell_zero rZ).2 hz, mul_zero]
    · rw [(cell_one ra).2 (bn_ne0 hz), sub_self, zero_mul]
  · by_cases hz : nZ = 0
    · rw [(cell_zero ra).2 (bn_eq0 hz), zero_mul]
    · rcases h1 with h1 | h1
      · exact absurd h1 hz
      · cases hf : Ly.maskFirst.getD w none with
        | none => rw [hf] at h1; cases h1
        | some f =>
          rw [(cell_one rkS).2 (by rw [hf]; rfl), sub_self, mul_zero]
  · by_cases hz : nZ = 0
    · rw [(cell_zero ra).2 (bn_eq0 hz), zero_mul, ZMod.val_zero]; norm_num
    · rcases h1 with h1 | h1
      · exact absurd h1 hz
      · cases hf : Ly.maskFirst.getD w none with
        | none => rw [hf] at h1; cases h1
        | some f =>
          rw [hf] at h1 rkV
          simp only [decide_eq_true_eq] at h1
          rw [(cell_one ra).2 (bn_ne0 hz), one_mul, rkV, Option.getD_some]
          omega
  · by_cases hz : nZ = 0
    · rw [(cell_zero ra).2 (bn_eq0 hz), zero_mul, ZMod.val_zero]; norm_num
    · rcases h1 with h1 | h1
      · exact absurd h1 hz
      · cases hf : Ly.maskFirst.getD w none with
        | none => rw [hf] at h1; cases h1
        | some f =>
          rw [hf] at h1 rkV
          simp only [decide_eq_true_eq] at h1
          rw [(cell_one ra).2 (bn_ne0 hz), one_mul]
          exact r3_of_le hH (by rw [rkV, rZ, Option.getD_some]; exact h1)
  · by_cases hn : (Ly.kept.getD w false || nM == 0) = true
    · rw [(cell_zero rc).2 (bn_not_t hn), sub_zero, one_mul]
      simp only [Bool.or_eq_true, beq_iff_eq] at hn
      rcases hn with hn | hn
      · rw [(cell_one rk).2 (bn_t hn), sub_self, zero_mul]
      · rw [(cell_zero rM).2 hn, mul_zero]
    · rw [(cell_one rc).2 (bn_not_f hn), sub_self, zero_mul, zero_mul]
  · by_cases hn : (Ly.kept.getD w false || nM == 0) = true
    · rw [(cell_zero rc).2 (bn_not_t hn), zero_mul]
    · have hn0 := hn
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      rcases h2 with (h2 | h2) | h2
      · exact absurd h2 hn.1
      · exact absurd h2 hn.2
      · cases hf : Ly.mainFirst.getD w none with
        | none => rw [hf] at h2; cases h2
        | some f => rw [(cell_one rmS).2 (by rw [hf]; rfl), sub_self, mul_zero]
  · by_cases hn : (Ly.kept.getD w false || nM == 0) = true
    · rw [(cell_zero rc).2 (bn_not_t hn), zero_mul, ZMod.val_zero]; norm_num
    · have hn0 := hn
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      rcases h2 with (h2 | h2) | h2
      · exact absurd h2 hn.1
      · exact absurd h2 hn.2
      · cases hf : Ly.mainFirst.getD w none with
        | none => rw [hf] at h2; cases h2
        | some f =>
          rw [hf] at h2 rmV
          simp only [decide_eq_true_eq] at h2
          rw [(cell_one rc).2 (bn_not_f hn0), one_mul, rmV, Option.getD_some]
          omega
  · by_cases hn : (Ly.kept.getD w false || nM == 0) = true
    · rw [(cell_zero rc).2 (bn_not_t hn), zero_mul, ZMod.val_zero]; norm_num
    · have hn0 := hn
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
      rcases h2 with (h2 | h2) | h2
      · exact absurd h2 hn.1
      · exact absurd h2 hn.2
      · cases hf : Ly.mainFirst.getD w none with
        | none => rw [hf] at h2; cases h2
        | some f =>
          rw [hf] at h2 rmV
          simp only [decide_eq_true_eq] at h2
          rw [(cell_one rc).2 (bn_not_f hn0), one_mul]
          exact r3_of_le hK (by rw [rmV, rM, Option.getD_some]; exact h2)

theorem hasCol_inv {i : SwIn} {w : ℕ} (hw : w < (idsOf i).size) (h : hasCol i (plOf i) w = true) :
    ∃ tree xo, i.book.trees[((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1]? = some tree ∧
      i.st.oracles[(idsOf i)[w]]? = some xo := by
  unfold hasCol at h
  rw [zip_at hw] at h
  simp only at h
  revert h
  cases ht : i.book.trees[((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1]? with
  | none => simp
  | some tree =>
    cases hx : i.st.oracles[(idsOf i)[w]]? with
    | none => simp
    | some xo => intro _; exact ⟨tree, xo, rfl, rfl⟩


theorem nn_cell {a b : F P} {r : ℕ} (hr : r < 2 ^ 32) (ha : a.val = r)
    (hb : b.val = r * (r - 1)) : b = a * (a - 1) := by
  have hP := P_eq
  apply ZMod.val_injective
  rw [hb]
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · rw [(cell_zero ha).2 h0, zero_mul, ZMod.val_zero, h0, zero_mul]
  · have e : a * (a - 1) = ((r * (r - 1) : ℕ) : F P) := by
      rw [Nat.cast_mul, Nat.cast_sub h0, ← ha, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [e, ZMod.val_natCast_of_lt]
    calc r * (r - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 2) := Nat.mul_le_mul (by omega) (by omega)
      _ < P := by rw [hP]; norm_num

/-- **Completeness against upstream**: where the cells hold the live record (`LiveRep`), the
advice is the honest one (`AdvRep`) and the sizes fit (`LiveFits`), a yes of `staticOk` and `g16Ok`
gives the circuit's spec. -/
theorem spec_of_ok {m nT NP G kp hp L : ℕ} (hm : m < 2 ^ 31) (hkp : kp < 32) (hNP : NP < 2 ^ 32)
    (hG : G < 2 ^ 32) (hL : L < P) {x : LiveIn m nT NP G (F P)} {i : SwIn}
    (R : LiveRep x i) (A : AdvRep x i) (Fi : LiveFits m nT NP G kp hp x i)
    (hS : staticOk i L = true) (hG16 : g16Ok i (plOf i) = true) :
    LiveSpec m nT NP G kp hp L x := by
  have hP := P_eq
  have hmem := Fi.members
  obtain ⟨hmasks, hshape, hcol, hfit, hkept, hfr⟩ := g16_inv hG16
  have hK : 2 ^ kp < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hkp
  simp only [VerifiableInference.Desc.Own.shapeFits, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hshape
  obtain ⟨⟨⟨⟨hgam, hhk⟩, hks⟩, hmf⟩, hkf⟩ := hshape
  have hhp : hp ≤ kp := by rw [← Fi.h, ← Fi.k]; exact hhk
  have hH : 2 ^ hp < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsz := ids_size hmasks hmem
  obtain ⟨pl, hpl⟩ : ∃ pl, placesOf i = some pl := by
    cases h : placesOf i with
    | none => simp [staticOk, h] at hS
    | some pl => exact ⟨pl, rfl⟩
  obtain ⟨hplaced, rfl⟩ := placesOf_inv hpl
  obtain ⟨hAll, hB', hOr⟩ := static_parts hpl hS
  -- per read message
  have hstated : ∀ w (hw : w < (idsOf i).size), (i.st.oracles[(idsOf i)[w]]?).isSome = true := by
    intro w hw
    have hy : ((idsOf i)[w], (i.book.place[(idsOf i)[w]]?).getD (0, 0)) ∈
        ((idsOf i).zip (plOf i)) := Array.mem_of_getElem? (zip_at hw)
    exact Array.all_eq_true_iff_forall_mem.1 hOr _ hy
  have htreeOf : ∀ w (hw : w < (idsOf i).size),
      ((i.book.place[(idsOf i)[w]]?).getD (0, 0)).1 ∈ treesOf (plOf i) := by
    intro w hw
    apply mem_treesOf_iff.2
    refine ⟨(plOf i)[w]'(by rw [plOf_size]; exact hw), Array.getElem_mem_toList _, ?_⟩
    simp [plOf]
  have hsmall : ∀ w (hw : w < (idsOf i).size), mainRowsOf i.st (idsOf i)[w] < 2 ^ 32 ∧
      maskRowsOf i.st (idsOf i)[w] < 2 ^ 32 := fun w hw =>
    Fi.small _ (Array.getElem_mem_toList _)
  have hslotSpec : ∀ (y : SlotC (F P)) w (hw : w < (idsOf i).size),
      SlotRep y i.st i.book (idsOf i)[w] → SlSpec nT (slOf x y) := by
    intro y w hw SR
    obtain ⟨s, hs⟩ := Fi.keysCover _ (htreeOf w hw)
    refine ⟨(cell_one SR.placed).2 (bn_t (hplaced _ (Array.getElem_mem_toList _))),
      (cell_one SR.stated).2 (bn_t (hstated w hw)),
      SR.mainRows ▸ (hsmall w hw).1, SR.maskRows ▸ (hsmall w hw).2, s, ?_⟩
    simp only [slOf, keysOf_get]
    exact (cell_eq SR.tree rfl).2 hs.symm
  -- per tree slot
  have htf : ∀ s : Fin nT, ∃ tree, i.book.trees[x.tree[s].key.val]? = some tree ∧
      g9 i.st tree = true ∧ (tree.oneList = true → tree.lists = 0) ∧ tree.shape.logN = L :=
    fun s => openS_facts _ _ _ (nodup_treesOf _) (fun _ _ => rfl) hB' _ (Fi.keysIn s)
  have hidsC := idsC_val R hmasks hmem
  have hT : ∀ s : Fin nT, i.book.trees[x.tree[s].key.val]? = some (treeAt i.book x.tree[s].key.val) := by
    intro s
    obtain ⟨tree, h, -⟩ := htf s
    rw [h, treeAt, h, Option.getD_some]
  -- the honest kept count and sizes
  have hsrc : ∀ w (hw : w < (idsOf i).size), ∃ xo, i.st.oracles[(idsOf i)[w]]? = some xo ∧
      (srcB i (plOf i) w).1.size = xo.shape.mainRows ∧
      (srcB i (plOf i) w).2.size = xo.shape.maskRows := by
    intro w hw
    obtain ⟨tree, xo, ht, hx⟩ := hasCol_inv hw (hcol w (by rw [hsz] at hw; omega))
    obtain ⟨-, h1, h2⟩ := src_of hw ht hx
    exact ⟨xo, hx, h1, h2⟩
  have hmr : ∀ w (hw : w < m), (srcB i (plOf i) w).1.size =
      mainRowsOf i.st (i.old.layout.members.getD w 0) ∧ (srcB i (plOf i) w).2.size =
      maskRowsOf i.st (i.old.layout.members.getD w 0) := by
    intro w hw
    obtain ⟨xo, hx, h1, h2⟩ := hsrc w (by omega)
    rw [← ids_get hmasks hmem hw]
    simp [h1, h2, mainRowsOf, maskRowsOf, hx]
  refine ⟨(cell_eq R.scal.masks val_two').2 hmasks, (cell_nat R.scal.memSize (by omega)).2 hmem,
    (cell_nat R.scal.k (by omega)).2 Fi.k, (cell_nat R.scal.h (by omega)).2 Fi.h,
    (cell_nat R.scal.gammaLen (by omega)).2 (hgam.trans Fi.k),
    (cell_nat R.scal.keptSize (by omega)).2 (hks.trans hmem),
    (cell_nat R.scal.mfSize (by omega)).2 (hmf.trans hmem),
    (cell_nat R.scal.kfSize (by omega)).2 (hkf.trans hmem), ?_, hhp, ?_, fun w => ?_, fun w => ?_,
    ?_, fun s => ?_⟩
  · -- the fresh mask's rows
    obtain ⟨xo, hx, -, h2⟩ := hsrc m (by omega)
    have FR := R.fresh
    rw [← ids_fresh hmasks hmem] at FR
    refine (cell_nat FR.maskRows (lt_trans hH (by rw [hP]; norm_num))).2 ?_
    rw [← Fi.h, ← hfr, hmem, h2]
    simp [maskRowsOf, hx]
  · -- the kept count
    apply ZMod.val_injective
    have hv := val_sum hm (fun w => x.mem[w].kept) (fun w => x.slot[w].mainRows)
      (fun w => by simp only; rw [(R.mem w).kept]; exact bn_lt _)
      (fun w => by
        simp only
        rw [(R.slot w).mainRows, ← ids_get hmasks hmem w.isLt]
        exact (hsmall w (by omega)).1)
    simp only at hv
    rw [hv, R.scal.keptRows, ← hkept, keptCount_sum, hmem, range_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [(R.mem w).kept, (R.slot w).mainRows, (hmr w w.isLt).1]
  · -- a member's `ColFits`
    have MR := R.mem w
    have SR := R.slot w
    have hf := hfit w (by omega)
    rw [(hmr w w.isLt).1, (hmr w w.isLt).2, Fi.k, Fi.h] at hf
    exact spec_of_colFits hK hH hf MR.kept MR.mfS MR.mfV MR.kfS MR.kfV SR.mainRows SR.maskRows
      (A.a w) (A.c w)
  · have SR := R.slot w
    rw [← ids_get hmasks hmem w.isLt] at SR
    exact hslotSpec _ w (by omega) SR
  · have FR := R.fresh
    rw [← ids_fresh hmasks hmem] at FR
    exact hslotSpec _ m (by omega) FR
  · -- a tree slot
    have TR := R.tree s
    obtain ⟨tree, htr, h9, h10, hLt⟩ := htf s
    have e : treeAt i.book x.tree[s].key.val = tree := by rw [treeAt, htr, Option.getD_some]
    have hkin := Fi.keysIn s
    obtain ⟨hp0, hpN⟩ := Fi.parts _ hkin
    have hgl := Fi.groups _ hkin
    have r2 := TR.nParts
    have r3 := TR.oneList
    have r4 := TR.lists
    have r5 := TR.logN
    have r6 := TR.parts
    rw [e] at hp0 hpN hgl r2 r3 r4 r5 r6
    have AR := A.refLen s
    have AN := A.nn s
    have AF := A.ref s
    rw [e] at AR AN AF
    have hsub : ∀ q ∈ tree.parts.toList, q ∈ (idsOf i).toList := by
      have := List.all_eq_true.1 hAll _ hkin
      rw [htr] at this
      simp only [Option.map_some, Option.getD_some] at this
      intro q hq
      have := Array.all_eq_true_iff_forall_mem.1 this q (Array.mem_toList_iff.1 hq)
      simpa using this
    obtain ⟨g1, g2⟩ := g9_inv h9
    unfold TrSpec trOf
    dsimp only
    refine ⟨(cell_one TR.treeIn).2 (by rw [htr]; rfl), ?_, (cell_nat r5 hL).2 hLt,
      r2 ▸ (by omega), r2_of_le hNP (by rw [r2]; exact hpN),
      AR ▸ (by omega), r2_of_le hG (by rw [AR]; exact hgl), nn_cell (by omega) AR AN,
      fun p => ?_⟩
    · cases ho : tree.oneList
      · rw [(cell_zero r3).2 (bn_f ho), zero_mul]
      · rw [(cell_zero r4).2 (h10 ho), mul_zero]
    · have PR := r6 p
      simp only [ptOf, trOf]
      have hpm : partAt tree p ∈ tree.parts.toList := by
        unfold partAt
        by_cases hp : p.val < tree.parts.size
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some]
          exact Array.getElem_mem_toList _
        · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp0, Option.getD_some]
          exact Array.getElem_mem_toList _
      -- a part with answers is in `relList`, so it has the shared list
      have hrel : x.tree[s].parts[p].answers ≠ 0 →
          groupsOf i.st (partAt tree p) = refOf i.st tree ∧ relList i.st tree ≠ [] := by
        intro hne
        have h0 : answersOf i.st (partAt tree p) ≠ 0 := fun h => hne ((cell_zero PR.answers).2 h)
        cases hx : i.st.oracles[partAt tree p]? with
        | none => simp [answersOf, hx] at h0
        | some xo =>
          have h0' : xo.shape.answers ≠ 0 := by simpa [answersOf, hx] using h0
          have hm' : xo.groups ∈ relList i.st tree := mem_relList.2 ⟨_, hpm, xo, hx, h0', rfl⟩
          refine ⟨by simp [groupsOf, hx, g1 _ hm'], List.ne_nil_of_mem hm'⟩
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem (hsub _ hpm)
      rw [Array.length_toList] at hk
      refine ⟨⟨⟨k, by omega⟩, (cell_eq PR.key (hidsC k (by omega))).2 ?_⟩, ?_, fun j => ?_, ?_⟩
      · rw [← hke, Array.getElem_toList]
      · by_cases hz : x.tree[s].parts[p].answers = 0
        · rw [hz, zero_mul]
        · obtain ⟨hg, -⟩ := hrel hz
          rw [(cell_eq PR.gLen AR).2 (by rw [hg]), sub_self, mul_zero]
      · by_cases hz : x.tree[s].parts[p].answers = 0
        · rw [hz, zero_mul]
        · obtain ⟨hg, -⟩ := hrel hz
          rw [(cell_eq (PR.g j) (AF j)).2 (by rw [hg]), sub_self, mul_zero]
      · cases ho : tree.oneList
        · rw [(cell_zero r3).2 (bn_f ho), zero_mul, zero_mul]
        · by_cases hz : x.tree[s].parts[p].answers = 0
          · rw [hz, mul_zero, zero_mul]
          · obtain ⟨-, hne⟩ := hrel hz
            have h1 := g2 ho hne
            rw [(cell_zero AN).2 (by
              rcases Nat.lt_or_ge (refOf i.st tree).length 1 with h | h
              · rw [show (refOf i.st tree).length = 0 by omega, zero_mul]
              · rw [show (refOf i.st tree).length = 1 by omega]), mul_zero]

end complete


/-! ## 8. The switch circuit -/

section circuit

/-- A sum of expressions. -/
def sumE : List (Expression (F P)) → Expression (F P)
  | [] => 0
  | x :: l => x + sumE l

theorem eval_sumE (env : Environment (F P)) :
    ∀ l : List (Expression (F P)), Expression.eval env (sumE l) = (l.map (Expression.eval env)).sum
  | [] => by simp [sumE, circuit_norm]
  | x :: l => by simp [sumE, circuit_norm, eval_sumE env l]

instance : Inhabited (Var MbrIn (F P)) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance (nT : ℕ) : Inhabited (Var (SlIn nT) (F P)) := ⟨⟨0, 0, 0, 0, 0, Vector.replicate nT 0⟩⟩
instance (NP G n : ℕ) : Inhabited (Var (TrIn NP G n) (F P)) :=
  ⟨⟨⟨0, 0, 0, 0, 0, 0, Vector.replicate NP default⟩, ⟨0, 0, Vector.replicate G 0⟩,
    Vector.replicate n 0⟩⟩

/-- The scalar clauses and the kept count. -/
structure SclIn (m : ℕ) (F : Type) where
  masks : F
  memSize : F
  k : F
  h : F
  gammaLen : F
  keptSize : F
  mfSize : F
  kfSize : F
  freshMask : F
  keptRows : F
  kept : Vector F m
  mainRows : Vector F m
deriving ProvableStruct

def sclMain (m kp hp : ℕ) (x : Var (SclIn m) (F P)) : Circuit (F P) Unit := do
  assertZero (x.masks - 2)
  assertZero (x.memSize - Expression.const (m : F P))
  assertZero (x.k - Expression.const (kp : F P))
  assertZero (x.h - Expression.const (hp : F P))
  assertZero (x.gammaLen - Expression.const (kp : F P))
  assertZero (x.keptSize - Expression.const (m : F P))
  assertZero (x.mfSize - Expression.const (m : F P))
  assertZero (x.kfSize - Expression.const (m : F P))
  assertZero (x.freshMask - Expression.const ((2 ^ hp : ℕ) : F P))
  assertZero (Expression.const (if hp ≤ kp then (0 : F P) else 1))
  assertZero (sumE (List.ofFn fun w : Fin m => x.kept[w] * x.mainRows[w]) - x.keptRows)

instance sclElaborated (m kp hp : ℕ) : ElaboratedCircuit (F P) (SclIn m) unit (sclMain m kp hp) := by
  elaborate_circuit

def SclSpec (m kp hp : ℕ) (x : SclIn m (F P)) : Prop :=
  x.masks = 2 ∧ x.memSize = (m : F P) ∧ x.k = (kp : F P) ∧ x.h = (hp : F P) ∧
    x.gammaLen = (kp : F P) ∧ x.keptSize = (m : F P) ∧ x.mfSize = (m : F P) ∧
    x.kfSize = (m : F P) ∧ x.freshMask = ((2 ^ hp : ℕ) : F P) ∧ hp ≤ kp ∧
    ∑ w : Fin m, x.kept[w] * x.mainRows[w] = x.keptRows

theorem sum_ofFn_eval (env : Environment (F P)) {m : ℕ} (a b : Vector (Expression (F P)) m) :
    Expression.eval env (sumE (List.ofFn fun w : Fin m => a[(w : ℕ)] * b[(w : ℕ)])) =
      ∑ w : Fin m, (a.map (Expression.eval env))[(w : ℕ)] * (b.map (Expression.eval env))[(w : ℕ)] := by
  rw [eval_sumE, List.map_ofFn, ← List.sum_ofFn]
  congr 1
  apply List.ofFn_inj.2
  funext w
  simp [circuit_norm]

theorem scl_soundness (m kp hp : ℕ) :
    GeneralFormalCircuit.Soundness (Input := SclIn m) (Output := unit) (F P) (sclMain m kp hp)
      (fun _ _ => True) (fun x _ _ => SclSpec m kp hp x) := by
  circuit_proof_start [sclMain]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h_holds
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hk, hm⟩ := h_input
  refine ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2, sub_eq_zero.1 h3, sub_eq_zero.1 h4,
    sub_eq_zero.1 h5, sub_eq_zero.1 h6, sub_eq_zero.1 h7, sub_eq_zero.1 h8, sub_eq_zero.1 h9, ?_, ?_⟩
  · by_contra hc
    rw [if_neg hc] at h10
    exact one_ne_zero h10
  · rw [sum_ofFn_eval, hk, hm] at h11
    exact sub_eq_zero.1 h11

theorem scl_completeness (m kp hp : ℕ) :
    GeneralFormalCircuit.Completeness (Input := SclIn m) (Output := unit) (F P) (sclMain m kp hp)
      (fun x _ _ => SclSpec m kp hp x) (fun x _ _ => SclSpec m kp hp x) := by
  circuit_proof_start [sclMain]
  have hA := h_assumptions
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hA
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hk, hm⟩ := h_input
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨⟨by rw [h1, sub_self], by rw [h2, sub_self], by rw [h3, sub_self], by rw [h4, sub_self],
    by rw [h5, sub_self], by rw [h6, sub_self], by rw [h7, sub_self], by rw [h8, sub_self],
    by rw [h9, sub_self], by rw [if_pos h10], ?_⟩, h_assumptions⟩
  rw [sum_ofFn_eval, hk, hm]
  simp only [Fin.getElem_fin] at h11
  rw [h11, sub_self]

def Scl (m kp hp : ℕ) : GeneralFormalCircuit (F P) (SclIn m) unit where
  main := sclMain m kp hp
  elaborated := sclElaborated m kp hp
  Assumptions _ _ := True
  Spec x _ _ := SclSpec m kp hp x
  ProverAssumptions x _ _ := SclSpec m kp hp x
  ProverSpec x _ _ := SclSpec m kp hp x
  soundness := scl_soundness m kp hp
  completeness := scl_completeness m kp hp

variable {m nT NP G : ℕ}

/-- The scalar sub-circuit's cells. -/
def sclOf {E : Type} (x : LiveIn m nT NP G E) : SclIn m E :=
  ⟨x.s.masks, x.s.memSize, x.s.k, x.s.h, x.s.gammaLen, x.s.keptSize, x.s.mfSize, x.s.kfSize,
    x.fresh.maskRows, x.s.keptRows, x.mem.map (·.kept), x.slot.map (·.mainRows)⟩

/-- **The spec from the sub-circuits' specs.** -/
theorem liveSpec_of {kp hp L : ℕ} {x : LiveIn m nT NP G (F P)} (h0 : SclSpec m kp hp (sclOf x))
    (h1 : ∀ w : Fin m, MbrSpec (2 ^ kp) (2 ^ hp) (mbrOf x w))
    (h2 : ∀ w : Fin m, SlSpec nT (slOf x x.slot[w])) (h3 : SlSpec nT (slOf x x.fresh))
    (h4 : ∀ s : Fin nT, TrSpec L NP G (m + 1) (trOf x s)) : LiveSpec m nT NP G kp hp L x := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h0
  simp only [sclOf, Fin.getElem_fin, Vector.getElem_map] at a11
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, h1, h2, h3, h4⟩

theorem sclSpec_of {kp hp L : ℕ} {x : LiveIn m nT NP G (F P)} (S : LiveSpec m nT NP G kp hp L x) :
    SclSpec m kp hp (sclOf x) := by
  refine ⟨S.masks, S.memSize, S.k, S.h, S.gammaLen, S.keptSize, S.mfSize, S.kfSize, S.freshMask,
    S.hk, ?_⟩
  simp only [sclOf, Fin.getElem_fin, Vector.getElem_map]
  exact S.keptSum

def liveMain (m nT NP G kp hp L : ℕ) [NeZero nT] (x : Var (LiveIn m nT NP G) (F P)) :
    Circuit (F P) Unit := do
  Scl m kp hp (sclOf x)
  Circuit.forEach (Vector.ofFn (mbrOf x)) fun y => Mbr (2 ^ kp) (2 ^ hp) y
  Circuit.forEach (x.slot.map (slOf x)) fun y => Sl nT y
  Sl nT (slOf x x.fresh)
  Circuit.forEach (Vector.ofFn (trOf x)) fun y => Tr L NP G (m + 1) y

instance liveElaborated (m nT NP G kp hp L : ℕ) [NeZero nT] :
    ElaboratedCircuit (F P) (LiveIn m nT NP G) unit (liveMain m nT NP G kp hp L) := by
  elaborate_circuit

theorem live_eval (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) :
    eval env v = ⟨eval env v.s, v.mem.map (eval env), v.slot.map (eval env), eval env v.fresh,
      v.tree.map (eval env), v.madv.map (eval env), v.tadv.map (eval env)⟩ := by
  obtain ⟨a, b, c, d, e, f, g⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem scal_eval (env : Environment (F P)) (v : Var ScalC (F P)) :
    eval env v = ⟨Expression.eval env v.masks, Expression.eval env v.k, Expression.eval env v.h,
      Expression.eval env v.gammaLen, Expression.eval env v.memSize, Expression.eval env v.keptSize,
      Expression.eval env v.mfSize, Expression.eval env v.kfSize, Expression.eval env v.keptRows⟩ := by
  obtain ⟨a, b, c, d, e, f, g, h, k⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem mem_eval (env : Environment (F P)) (v : Var MemC (F P)) :
    eval env v = ⟨Expression.eval env v.kept, Expression.eval env v.mfS, Expression.eval env v.mfV,
      Expression.eval env v.kfS, Expression.eval env v.kfV⟩ := by
  obtain ⟨a, b, c, d, e⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem slot_eval (env : Environment (F P)) (v : Var SlotC (F P)) :
    eval env v = ⟨Expression.eval env v.key, Expression.eval env v.placed,
      Expression.eval env v.tree, Expression.eval env v.stated, Expression.eval env v.mainRows,
      Expression.eval env v.maskRows⟩ := by
  obtain ⟨a, b, c, d, e, f⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem memA_eval (env : Environment (F P)) (v : Var MemA (F P)) :
    eval env v = ⟨Expression.eval env v.a, Expression.eval env v.c⟩ := by
  obtain ⟨a, b⟩ := v
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem sclOf_eval (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) :
    eval env (sclOf v) = sclOf (eval env v) := by
  rw [live_eval]
  simp only [sclOf]
  first | rfl | simp only [circuit_norm, explicit_provable_type]
  refine ⟨?_, ?_⟩ <;>
    (ext j hj
     simp only [Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
     first | rw [mem_eval] | rw [slot_eval])

theorem mbrOf_eval (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) (w : Fin m) :
    eval env (mbrOf v w) = mbrOf (eval env v) w := by
  rw [live_eval]
  simp only [mbrOf, Vector.getElem_map, mem_eval, slot_eval, memA_eval]
  first | rfl | simp only [circuit_norm, explicit_provable_type, eval_vector]

theorem slOf_eval (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) (y : Var SlotC (F P)) :
    eval env (slOf v y) = slOf (eval env v) (eval env y) := by
  rw [live_eval]
  simp only [slOf, keysOf]
  first | rfl | simp only [circuit_norm, explicit_provable_type]
  ext j hj
  simp only [Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
  rw [tree_eval]

theorem trOf_eval (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) (s : Fin nT) :
    eval env (trOf v s) = trOf (eval env v) s := by
  rw [live_eval]
  simp only [trOf, idsC]
  first | rfl | simp only [circuit_norm, explicit_provable_type]
  rw [Vector.map_push]
  refine congrArg₂ Vector.push ?_ ?_
  · ext j hj
    simp only [Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
    rw [slot_eval]
  · rw [← ProvableStruct.eval_eq_eval, live_eval, slot_eval]

theorem live_slot (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) (w : Fin m) :
    (eval env v).slot[w] = eval env v.slot[w] := by
  rw [live_eval]; simp

theorem live_fresh (env : Environment (F P)) (v : Var (LiveIn m nT NP G) (F P)) :
    (eval env v).fresh = eval env v.fresh := by
  rw [live_eval]

theorem live_sound_of (env : Environment (F P)) {kp hp L : ℕ} (V : Var (LiveIn m nT NP G) (F P))
    (h0 : SclSpec m kp hp (eval env (sclOf V)))
    (h1 : ∀ w : Fin m, MbrSpec (2 ^ kp) (2 ^ hp) (eval env (mbrOf V w)))
    (h2 : ∀ w : Fin m, SlSpec nT (eval env (slOf V V.slot[w])))
    (h3 : SlSpec nT (eval env (slOf V V.fresh)))
    (h4 : ∀ s : Fin nT, TrSpec L NP G (m + 1) (eval env (trOf V s))) :
    LiveSpec m nT NP G kp hp L (eval env V) := by
  apply liveSpec_of
  · rw [← sclOf_eval]; exact h0
  · intro w; rw [← mbrOf_eval]; exact h1 w
  · intro w; rw [live_slot, ← slOf_eval]; exact h2 w
  · rw [live_fresh, ← slOf_eval]; exact h3
  · intro s; rw [← trOf_eval]; exact h4 s

theorem live_complete_of (env : Environment (F P)) {kp hp L : ℕ} (V : Var (LiveIn m nT NP G) (F P))
    (S : LiveSpec m nT NP G kp hp L (eval env V)) :
    SclSpec m kp hp (eval env (sclOf V)) ∧
    (∀ w : Fin m, MbrSpec (2 ^ kp) (2 ^ hp) (eval env (mbrOf V w))) ∧
    (∀ w : Fin m, SlSpec nT (eval env (slOf V V.slot[w]))) ∧
    SlSpec nT (eval env (slOf V V.fresh)) ∧
    (∀ s : Fin nT, TrSpec L NP G (m + 1) (eval env (trOf V s))) := by
  refine ⟨?_, fun w => ?_, fun w => ?_, ?_, fun s => ?_⟩
  · rw [sclOf_eval]; exact sclSpec_of S
  · rw [mbrOf_eval]; exact S.mbr w
  · rw [slOf_eval, ← live_slot]; exact S.slot w
  · rw [slOf_eval, ← live_fresh]; exact S.freshSl
  · rw [trOf_eval]; exact S.tree s

theorem live_soundness (m nT NP G kp hp L : ℕ) [NeZero nT] :
    GeneralFormalCircuit.Soundness (Input := LiveIn m nT NP G) (Output := unit) (F P)
      (liveMain m nT NP G kp hp L) (fun _ _ => True)
      (fun x _ _ => LiveSpec m nT NP G kp hp L x) := by
  circuit_proof_start [liveMain, Scl, Mbr, Sl, Tr]
  obtain ⟨h0, h1, h2, h3, h4⟩ := h_holds
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, hmem, hslot, ⟨f1, f2, f3, f4, f5, f6⟩, htree,
    hmadv, htadv⟩ := h_input
  have hV : eval env (⟨⟨input_var_s_masks, input_var_s_k, input_var_s_h, input_var_s_gammaLen,
      input_var_s_memSize, input_var_s_keptSize, input_var_s_mfSize, input_var_s_kfSize,
      input_var_s_keptRows⟩, input_var_mem, input_var_slot, ⟨input_var_fresh_key,
      input_var_fresh_placed, input_var_fresh_tree, input_var_fresh_stated, input_var_fresh_mainRows,
      input_var_fresh_maskRows⟩, input_var_tree, input_var_madv, input_var_tadv⟩ :
        Var (LiveIn m nT NP G) (F P)) =
      ⟨⟨input_s_masks, input_s_k, input_s_h, input_s_gammaLen, input_s_memSize, input_s_keptSize,
        input_s_mfSize, input_s_kfSize, input_s_keptRows⟩, input_mem, input_slot,
        ⟨input_fresh_key, input_fresh_placed, input_fresh_tree, input_fresh_stated,
          input_fresh_mainRows, input_fresh_maskRows⟩, input_tree, input_madv, input_tadv⟩ := by
    rw [live_eval, scal_eval, slot_eval]
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, f1, f2, f3, f4, f5, f6, ← eval_vector, hmem,
      hslot, htree, hmadv, htadv]
  rw [← hV]
  refine live_sound_of env _ ?_ (fun w => ?_) (fun w => ?_) ?_ (fun s => ?_)
  · have := h0
    simp only [← ProvableStruct.eval_eq_eval] at this
    exact this
  · have := h1 w
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, ← ProvableStruct.eval_eq_eval] at this
    exact this
  · have := h2 w
    simp only [Fin.getElem_fin, Vector.getElem_map, ← ProvableStruct.eval_eq_eval] at this
    exact this
  · have := h3
    simp only [← ProvableStruct.eval_eq_eval] at this
    exact this
  · have := h4 s
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, ← ProvableStruct.eval_eq_eval] at this
    exact this

theorem live_completeness (m nT NP G kp hp L : ℕ) [NeZero nT] :
    GeneralFormalCircuit.Completeness (Input := LiveIn m nT NP G) (Output := unit) (F P)
      (liveMain m nT NP G kp hp L) (fun x _ _ => LiveSpec m nT NP G kp hp L x)
      (fun x _ _ => LiveSpec m nT NP G kp hp L x) := by
  circuit_proof_start [liveMain, Scl, Mbr, Sl, Tr]
  have hA := h_assumptions
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩, hmem, hslot, ⟨f1, f2, f3, f4, f5, f6⟩, htree,
    hmadv, htadv⟩ := h_input
  have hV : eval env.toEnvironment (⟨⟨input_var_s_masks, input_var_s_k, input_var_s_h,
      input_var_s_gammaLen, input_var_s_memSize, input_var_s_keptSize, input_var_s_mfSize,
      input_var_s_kfSize, input_var_s_keptRows⟩, input_var_mem, input_var_slot,
      ⟨input_var_fresh_key, input_var_fresh_placed, input_var_fresh_tree, input_var_fresh_stated,
      input_var_fresh_mainRows, input_var_fresh_maskRows⟩, input_var_tree, input_var_madv,
      input_var_tadv⟩ : Var (LiveIn m nT NP G) (F P)) =
      ⟨⟨input_s_masks, input_s_k, input_s_h, input_s_gammaLen, input_s_memSize, input_s_keptSize,
        input_s_mfSize, input_s_kfSize, input_s_keptRows⟩, input_mem, input_slot,
        ⟨input_fresh_key, input_fresh_placed, input_fresh_tree, input_fresh_stated,
          input_fresh_mainRows, input_fresh_maskRows⟩, input_tree, input_madv, input_tadv⟩ := by
    rw [live_eval, scal_eval, slot_eval]
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9, f1, f2, f3, f4, f5, f6, ← eval_vector, hmem,
      hslot, htree, hmadv, htadv]
  rw [← hV] at hA
  obtain ⟨c0, c1, c2, c3, c4⟩ := live_complete_of env.toEnvironment _ hA
  refine ⟨⟨?_, fun w => ?_, fun w => ?_, ?_, fun s => ?_⟩, h_assumptions⟩
  · simp only [← ProvableStruct.eval_eq_eval]; exact c0
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, ← ProvableStruct.eval_eq_eval]; exact c1 w
  · simp only [Fin.getElem_fin, Vector.getElem_map, ← ProvableStruct.eval_eq_eval]; exact c2 w
  · simp only [← ProvableStruct.eval_eq_eval]; exact c3
  · simp only [Fin.getElem_fin, Vector.getElem_ofFn, ← ProvableStruct.eval_eq_eval]; exact c4 s

/-- **The switch circuit** for `staticOk` and `g16Ok` on the live record (plan parameters `m`,
`kp`, `hp`, `L`; capacities `nT`, `NP`, `G`). Spec = `LiveSpec`, which `ok_of_spec` turns into
`staticOk`/`g16Ok` under `LiveRep`, and `spec_of_ok` gives back for the honest cells. -/
def circuit (m nT NP G kp hp L : ℕ) [NeZero nT] :
    GeneralFormalCircuit (F P) (LiveIn m nT NP G) unit where
  main := liveMain m nT NP G kp hp L
  elaborated := liveElaborated m nT NP G kp hp L
  Assumptions _ _ := True
  Spec x _ _ := LiveSpec m nT NP G kp hp L x
  ProverAssumptions x _ _ := LiveSpec m nT NP G kp hp L x
  ProverSpec x _ _ := LiveSpec m nT NP G kp hp L x
  soundness := live_soundness m nT NP G kp hp L
  completeness := live_completeness m nT NP G kp hp L

end circuit


/-! ## 9. `readOld` with the static tests from the cells -/

/-- **`readOld` from the cells, `staticOk` and `g16Ok` included** (`Glue.readOld_eq'` without its
hypotheses `hpl`, `hS`, `hG`): where the switch's live cells hold the record (`LiveRep`) and meet
the circuit's spec (`LiveSpec`), and the column, word and G16 out cells are as `readOld_eq'` asks
(at the places `plOf i`), `readOld` says yes with the updated book, the columns left, and rows'
symbols `y` that are the out cells read in E. -/
theorem readOld_live {m nT NP G kp hp L : ℕ} (hm : m < 2 ^ 31) (hkp : kp < 32)
    (hNP : NP < 2 ^ 32) (hG : G < 2 ^ 32) (hL : L < P) {x : LiveIn m nT NP G (F P)} {i : SwIn}
    (R : LiveRep x i) (S : LiveSpec m nT NP G kp hp L x)
    {ds : List ℕ} {c : ℕ} (av : ℕ → ℕ) (w : ℕ → ℕ → List UInt64) (left : List Col)
    (hc : (List.range c).map av = OnBytes.listOfT ds)
    (hw : ∀ t ∈ treesOf (plOf i), ∀ k, k < c → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf (plOf i)).flatMap (fun t =>
      (List.range c).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (idx : ℕ → ℕ → ℕ) {NW : ℕ} (xw : ℕ → Vector (F P) NW)
    (hx : ∀ slot, slot < c → ∀ t ∈ treesOf (plOf i), ∀ q, q < widthAt i.book t →
      ∃ h : idx t q < NW, (xw slot)[idx t q] = OnBytes.Slice.toF ((w t slot).getD q 0))
    (out : ℕ → SymC.RowsOut i.old.keptRows (F P))
    (hout : ∀ slot, slot < c → SymC.RowsSpec (Glue.selOf i (plOf i) idx)
      (OnBytes.Slice.readL i.old.gamma) (OnBytes.Slice.readL (i.old.gamma.take i.old.layout.h))
      (xw slot) (out slot)) :
    ∃ y, readOld i (OnBytes.Positions.ofDraws L ds) = .ok (bookOf i L, left, y) ∧
      y.size = c * i.old.rows ∧ ∀ slot, slot < c → ∀ r, r < i.old.rows →
        OnBytes.Slice.readV y (slot * i.old.rows + r) = FlashVerify.E3.toE (Glue.rowAt (out slot) r) := by
  obtain ⟨hpl, hS, hG16⟩ := ok_of_spec hm hkp hNP hG hL R S
  exact Glue.readOld_eq' av w left hc hpl hS hG16 hw ho idx xw hx out hout

end FlashVerify.Lane.Enc.ReadOld.Live
