import FlashVerify.Lane.Enc.ReadOldSymbols
import FlashVerify.Lane.Enc.ReadOldLive
import Johnson.Desc.K2.Honest.Returns.SentRead
import Johnson.Desc.K2.Honest.Returns.FiveReached

/-!
# SW-3t: the switch's static tests (`staticOk`, `g16Ok`) from what upstream shows of the switch input

`ReadOld.staticOk i L` and `Sym.g16Ok i pl` are Bools on the switch input `i : SwIn`: its book
`i.book`, statement `i.st` and carried rows `i.old`. `i` is the run's state behind the sending, not
a plan constant. Upstream never writes that state out as a constant either: its library speaks of
the book at a reached state clause by clause (seats and shapes are the written list `LFull`'s, the
trees' depths are the plan's read list's, the opened trees were never opened, …). So `staticOk` and
`g16Ok` cannot be decided on `i`. Instead this file derives them from upstream's own named premises,
and discharges the one premise that is ours (depth `=` instead of upstream's `≤`) by a closed fact
on the written plan.

1. `staticOk_of_readOld`: a yes of upstream `readOld i pos` (any columns), with `pos.logN = L` and
   every opened tree at least `L` deep, gives `staticOk i L` (`staticOk` is `readOld`'s own
   G8–G15 minus the columns, with G11's `≤` made `=`). `staticOk_carried`: the same behind the
   sending, with the depth taken in front.
2. `placesOf_some`, `treesOf_of_places`, `placesOf_of_placed`: our places and trees are upstream's
   `Returns.placesOf`, `Returns.treesOf`.
3. `StaticFits i L`: upstream's `Returns.ReadFits` without the columns, with the trees at depth `L`.
   `StaticFits.static_ok` (gives `staticOk i L`), `StaticFits.g16_ok` (gives `g16Ok i pl` at the
   places `pl`), via `openS_of_facts`, `g16Ok_core`, `src_at`.
4. `StaticFits.of_readFits` (from `ReadFits` and the depth), `staticOk_of_readFits`,
   `g16Ok_of_readFits` (no depth needed).
5. Across the sending: `depth_carried`, `StaticFits.older` (upstream `Returns.Older`, given by
   `Returns.older_sent`).
6. `AtPlan`: `depth_written` (closed, by Lean's kernel: every entry of the 25 written read lists has
   depth `logW`; `logW_eq`: 23), `link_depth_reached` / `head_depth_reached` / `fin_depth_reached`
   (every opened tree has depth `logW` at a reached state in front of each of the 25 switches, from
   upstream's `*_five_reached`), and `link_staticFits` / `head_staticFits` / `fin_staticFits`:
   `ReadFits` in front at range `logW` gives `StaticFits … logW`.

Left to the caller (K2-2): `ReadFits` at the input in front of the sending (upstream pays it
clause by clause at reached states: `link_lay_reached`/`LayFits.reads`, `link_book_reached`,
`link_own_reached`/`link_own_first`, `link_fields_reached` (masks), `link_leafOk_all`,
`link_unopened_reached`, and the head/fin sisters; it assembles none of them into one `ReadFits`),
upstream's head premises (`InScope`, `readFiles`, `IM.Open`, `planOk`, `cutOf`, `shape`, `madeRow`,
`sendsAreB`, `laidAtCodes`, `prepOf`, `numsAt`, `Reach`), `Returns.Older` from the input in front to
the one behind (`older_sent` at the honest sending; at the run's sending: `sending_keeps_at_yes`,
AtFullSide/K2/BookTreesA.lean, gives the book half), and that the positions' range is `logW` (the
old main code's depth; the Loc tie `Rep`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.ReadOld.BookTie
open OnBytes
open _root_.Tw.K2 (SwIn Col openOne readOld)
open VerifiableInference.Desc.K2.Honest
open VerifiableInference.Desc.LinkJoin (ColFits keptCount)
open FlashVerify.Lane.Enc.ReadOld.Sym (g16Ok hasCol colFitsB srcB srcCols colSrc)

/-! ## 1. `staticOk` from a yes of `readOld` -/

/-- G9 is upstream's `leafOk`. -/
theorem g9_eq (S : Statement) (tree : Tree) : g9 S tree = _root_.Tw.K2.leafOk S tree := rfl

/-- **The opening loop's yes gives the static loop's yes**, where every tree of the list is at least
`L` deep and the positions' range is `L`. -/
theorem openS_of_fold {S : Statement} {ft : Nat} {pos : Positions} {B0 : TreeBook} {L : Nat}
    (hL : pos.logN = L) :
    ∀ (ts : List Nat) (B : TreeBook) (cols : List Col)
      (acc : Array (Nat × Array Nat × Array (Array F)))
      (r : TreeBook × List Col × Array (Nat × Array Nat × Array (Array F))),
    (∀ t ∈ ts, ∀ tree0, B0.trees[t]? = some tree0 → L ≤ tree0.shape.logN) →
    ts.foldlM (fun s t => openOne S ft pos B0 t s) (B, cols, acc) = .ok r →
    (openS S B0 L ts B).isSome = true
  | [], _, _, _, _, _, _ => by simp [openS]
  | t :: ts, B, cols, acc, r, hd, hf => by
    rw [List.foldlM_cons] at hf
    cases hs : openOne S ft pos B0 t (B, cols, acc) with
    | error e => rw [hs] at hf; cases hf
    | ok r1 =>
      rw [hs] at hf
      simp only [bind, Except.bind] at hf
      obtain ⟨tree, tree0, A⟩ := (_root_.Tw.K2.openOne_iff S ft pos B0 t _ _).1 hs
      have hA : B.trees[t]? = some tree := A.here
      have h0 := hd t List.mem_cons_self tree0 A.there
      have h10 : (!tree.oneList || tree.lists == 0) = true := by
        cases ho : tree.oneList
        · rfl
        · simp [A.once ho]
      have h11 : tree0.shape.logN = L := Nat.le_antisymm (hL ▸ A.range) h0
      have hok : (g9 S tree && (!tree.oneList || tree.lists == 0) && tree0.shape.logN == L) =
          true := by
        simp only [g9_eq, A.leaf, h10, h11, beq_self_eq_true, Bool.and_self]
      rw [A.out] at hf
      have ih := openS_of_fold hL ts _ _ _ r (fun t' ht' => hd t' (List.mem_cons_of_mem _ ht')) hf
      unfold openS
      rw [hA, A.there]
      simp only
      rw [if_pos hok]
      exact ih

/-- A loop in `Option` that says yes says yes at each step. -/
theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ x ∈ l, (f x).isSome = true
  | [], _, _, x, hx => by simp at hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some rs =>
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [ha]; rfl
        · exact mapM_isSome f l rs hl x hx

/-- A yes of `symbolsAt` needs the message in the statement. -/
theorem oracle_of_symbolsAt {S : Statement} {B : TreeBook} {pos : Positions}
    {cols : List VerifiableInference.Desc.Own.Opened} {o : Nat} {p : Nat × Nat}
    (h : (VerifiableInference.Desc.Own.symbolsAt S B pos cols o p).isSome = true) :
    (S.oracles[o]?).isSome = true := by
  cases hx : S.oracles[o]? with
  | some _ => rfl
  | none =>
    exfalso
    unfold VerifiableInference.Desc.Own.symbolsAt at h
    split at h <;> simp_all

/-- **`staticOk` from a yes of upstream `readOld`** (any columns, any symbols): where the
positions' range is `L` and every opened tree is at least `L` deep (`readOld`'s G11 asks at most
`L`). -/
theorem staticOk_of_readOld {i : SwIn} {pos : Positions} {L : Nat} {B : TreeBook}
    {left : List Col} {y : Array E} (h : readOld i pos = .ok (B, left, y)) (hL : pos.logN = L)
    (hd : ∀ pl, placesOf i = some pl → ∀ t ∈ treesOf pl, ∀ tree, i.book.trees[t]? = some tree →
      L ≤ tree.shape.logN) :
    staticOk i L = true := by
  obtain ⟨places, cols, opened, R⟩ := VerifiableInference.Desc.First.K2.readOld_inv h
  have hpl : placesOf i = some places := R.hPlaces
  unfold staticOk
  rw [hpl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨R.hAll, ?_⟩, ?_⟩
  · exact openS_of_fold hL _ _ _ _ _ (fun t ht tree0 h0 => hd places hpl t ht tree0 h0) R.hOpen
  · have hs := R.hSymbols
    rw [Array.mapM_eq_mapM_toList] at hs
    cases hl : ((singleRowsOracles i.old).zip places).toList.mapM (fun y =>
        VerifiableInference.Desc.Own.symbolsAt i.st i.book pos cols.toList y.1 y.2) with
    | none => rw [hl] at hs; simp at hs
    | some l =>
      refine Array.all_eq_true_iff_forall_mem.2 fun y hy => ?_
      exact oracle_of_symbolsAt (mapM_isSome _ _ l hl y (Array.mem_toList_iff.2 hy))

/-! ## 2. The places of the read messages -/

variable {i : SwIn} {pos : Positions}

/-- A loop in `Option` that says yes says, at each step, the value it read. -/
theorem list_mapM_getD {α β : Type} (f : α → Option β) (d : β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r = l.map fun x => (f x).getD d
  | [], r, h => by simp at h; subst h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some rs =>
        simp [ha, hl] at h
        subst h
        simp [ha, list_mapM_getD f d l rs hl]

/-- **A yes of the places' look-up is upstream's `Returns.placesOf`.** -/
theorem placesOf_some {pl : Array (Nat × Nat)} (hpl : placesOf i = some pl) :
    pl = Returns.placesOf i := by
  unfold placesOf at hpl
  rw [Array.mapM_eq_mapM_toList] at hpl
  cases hl : (idsOf i).toList.mapM (fun o => i.book.place[o]?) with
  | none => rw [hl] at hpl; simp at hpl
  | some l =>
    rw [hl] at hpl
    have e : l.toArray = pl := Option.some.inj hpl
    subst e
    apply Array.toList_inj.1
    rw [list_mapM_getD _ (0, 0) _ _ hl]
    unfold Returns.placesOf
    simp [idsOf, Returns.idsOf, Array.getD_eq_getD_getElem?]

/-- The trees opened are upstream's `Returns.treesOf`. -/
theorem treesOf_of_places {pl : Array (Nat × Nat)} (hpl : placesOf i = some pl) :
    treesOf pl = Returns.treesOf i := by
  rw [placesOf_some hpl]
  rfl

/-- Where every read message has a place, the look-up says yes. -/
theorem placesOf_of_placed (hp : ∀ o ∈ (Returns.idsOf i).toList, o < i.book.place.size) :
    placesOf i = some (Returns.placesOf i) := by
  unfold placesOf
  rw [Array.mapM_eq_mapM_toList,
    Returns.mapM_map _ (fun o => i.book.place.getD o (0, 0)) _ fun o ho => by
      show i.book.place[o]? = some (i.book.place.getD o (0, 0))
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hp o ho), Option.getD_some]]
  show some _ = some _
  congr 1
  apply Array.toList_inj.1
  unfold Returns.placesOf
  simp [idsOf, Returns.idsOf]

/-! ## 3. The static premises alone: `StaticFits`

Upstream's `Returns.ReadFits` (all premises of `readOld`'s yes) without the columns, and with the
trees' depth exactly `L`. Each field is one of upstream's own clauses, in its letters. -/

/-- **What `staticOk` and `g16Ok` need of a switch input**, column-free. -/
structure StaticFits (i : SwIn) (L : Nat) : Prop where
  masks : i.old.masks = 2
  challenges : i.old.gamma.length = i.old.layout.k
  maskVars : i.old.layout.h ≤ i.old.layout.k
  keptSize : i.old.layout.kept.size = i.old.layout.members.size
  mainSize : i.old.layout.mainFirst.size = i.old.layout.members.size
  maskSize : i.old.layout.maskFirst.size = i.old.layout.members.size
  placed : ∀ o ∈ (Returns.idsOf i).toList, o < i.book.place.size
  stated : ∀ o ∈ (Returns.idsOf i).toList, o < i.st.oracles.size
  own : ∀ t ∈ Returns.treesOf i, ∀ tree, i.book.trees[t]? = some tree →
    ∀ q ∈ tree.parts.toList, q ∈ (Returns.idsOf i).toList
  /-- each opened tree: in the book, G9, G10, and at depth `L` (G11 with `=`) -/
  trees : ∀ t ∈ Returns.treesOf i, ∃ tree, i.book.trees[t]? = some tree ∧
    _root_.Tw.K2.leafOk i.st tree = true ∧ (tree.oneList = true → tree.lists = 0) ∧
    tree.shape.logN = L
  fits : ∀ w (hw : w < i.old.layout.members.size), ColFits i.old.layout w
    (Returns.shapeAt i i.old.layout.members[w]).mainRows
    (Returns.shapeAt i i.old.layout.members[w]).maskRows (2 ^ i.old.layout.k) (2 ^ i.old.layout.h)
  keptRows : keptCount i.old.layout (fun w => (Returns.shapeAt i (i.old.layout.members.getD w 0)).mainRows)
    (List.range i.old.layout.members.size) = i.old.keptRows
  fresh : (Returns.shapeAt i i.old.fresh).maskRows = 2 ^ i.old.layout.h

/-- Another tree's count of lists leaves a tree as it is. (Shared with SW-3d: `Live.bump_ne`.) -/
theorem bump_ne {B : TreeBook} {t t' : Nat} (h : t ≠ t') : (bump B t).trees[t']? = B.trees[t']? :=
  Live.bump_ne h

/-- **The static loop says yes** at distinct trees that are each in the book, pass G9 and G10, and
are `L` deep. (From SW-3d's `Live.openS_of_facts`, with G9 read as `leafOk` by `g9_eq`.) -/
theorem openS_of_facts {S : Statement} {B0 : TreeBook} {L : Nat} (ts : List Nat) (B : TreeBook)
    (hnd : ts.Nodup) (hB : ∀ t ∈ ts, B.trees[t]? = B0.trees[t]?)
    (hf : ∀ t ∈ ts, ∃ tree, B0.trees[t]? = some tree ∧ _root_.Tw.K2.leafOk S tree = true ∧
        (tree.oneList = true → tree.lists = 0) ∧ tree.shape.logN = L) :
    (openS S B0 L ts B).isSome = true :=
  Live.openS_of_facts ts B hnd hB fun t ht => by
    obtain ⟨tree, h0, hleaf, honce, hL⟩ := hf t ht
    exact ⟨tree, h0, by rw [g9_eq]; exact hleaf, honce, hL⟩

/-- **`staticOk` from the static premises.** -/
theorem StaticFits.static_ok {L : Nat} (F : StaticFits i L) : staticOk i L = true := by
  have hpl := placesOf_of_placed F.placed
  unfold staticOk
  rw [hpl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro t ht
    cases e : i.book.trees[t]? with
    | none => simp
    | some tree =>
      show tree.parts.all (idsOf i).contains = true
      rw [← Array.all_toList, List.all_eq_true]
      intro q hq
      have := F.own t ht tree e q hq
      simpa using this
  · exact openS_of_facts _ _ (Returns.trees_nodup i) (fun _ _ => rfl) F.trees
  · refine Array.all_eq_true_iff_forall_mem.2 fun y hy => ?_
    have hy' : y ∈ ((idsOf i).zip (Returns.placesOf i)).toList := Array.mem_toList_iff.2 hy
    rw [Array.toList_zip] at hy'
    exact Option.isSome_iff_exists.2 ⟨_, Array.getElem?_eq_getElem (F.stated _ (List.of_mem_zip hy').1)⟩

/-- `ColFits` gives its Bool. -/
theorem colFitsB_of {Ly : GroupLayout} {w nM nZ K H : Nat} (h : ColFits Ly w nM nZ K H) :
    colFitsB Ly w nM nZ K H = true := by
  obtain ⟨h1, h2⟩ := h
  unfold colFitsB
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | ⟨f, hf, hle⟩
    · exact Or.inl h1
    · right; simp [hf, hle]
  · rcases h2 with h2 | h2 | ⟨f, hf, hle⟩
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr h2)
    · right; simp [hf, hle]

/-- `keptCount` reads its count only on the list. -/
theorem keptCount_congr (Ly : GroupLayout) {f g : Nat → Nat} :
    ∀ ws : List Nat, (∀ w ∈ ws, f w = g w) → keptCount Ly f ws = keptCount Ly g ws
  | [], _ => rfl
  | w :: ws, h => by
    unfold keptCount
    rw [h w List.mem_cons_self, keptCount_congr Ly ws fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]

/-- **Member `w` of the read list** has a column in `openedOf` (its tree and its message are
there), and its sources are as many as its message's main and mask rows. -/
theorem src_at (hst : ∀ o ∈ (Returns.idsOf i).toList, o < i.st.oracles.size)
    (htr : ∀ t ∈ Returns.treesOf i, ∃ tree, i.book.trees[t]? = some tree)
    {w : Nat} (hw : w < (idsOf i).size) :
    hasCol i (Returns.placesOf i) w = true ∧
      (srcB i (Returns.placesOf i) w).1.size = (Returns.shapeAt i (idsOf i)[w]).mainRows ∧
      (srcB i (Returns.placesOf i) w).2.size = (Returns.shapeAt i (idsOf i)[w]).maskRows := by
  have hpz : (Returns.placesOf i).size = (idsOf i).size := by
    simp [Returns.placesOf, idsOf, Returns.idsOf]
  have hw' : w < (Returns.placesOf i).size := hpz ▸ hw
  have hzip : ((idsOf i).zip (Returns.placesOf i))[w]? =
      some ((idsOf i)[w], (Returns.placesOf i)[w]) := by
    rw [Array.getElem?_eq_getElem (by rw [Array.size_zip, hpz, Nat.min_self]; exact hw),
      Array.getElem_zip]
  obtain ⟨tree, ht⟩ := htr _ (Returns.mem_trees i hw')
  have hlt := hst _ (Array.getElem_mem_toList hw)
  obtain ⟨x, hx⟩ : ∃ x, i.st.oracles[(idsOf i)[w]]? = some x := ⟨_, Array.getElem?_eq_getElem hlt⟩
  have hshape : Returns.shapeAt i (idsOf i)[w] = x.shape := by
    unfold Returns.shapeAt
    simp only [Array.getD_eq_getD_getElem?, hx, Option.getD_some]
  have hsrc : srcB i (Returns.placesOf i) w =
      colSrc x (Returns.placesOf i)[w].1 (mainSkip tree (Returns.placesOf i)[w].2)
        (maskSkip tree (Returns.placesOf i)[w].2) := by
    unfold srcB srcCols
    rw [Array.getD_eq_getD_getElem? (xs := Array.map _ _), Array.getElem?_map, hzip]
    simp only [Option.map_some, Option.getD_some, ht, hx]
  refine ⟨?_, ?_, ?_⟩
  · unfold hasCol
    rw [hzip]
    simp only [ht, hx]
  · rw [hsrc, hshape]; simp [colSrc]
  · rw [hsrc, hshape]; simp [colSrc]

/-- **`g16Ok` from its premises** (upstream `ReadFits`'s clauses on the layout and the shapes, the
messages stated, the trees in the book), at the places of the read messages. -/
theorem g16Ok_core (masks : i.old.masks = 2)
    (shape : VerifiableInference.Desc.Own.shapeFits i.old = true)
    (stated : ∀ o ∈ (Returns.idsOf i).toList, o < i.st.oracles.size)
    (htr : ∀ t ∈ Returns.treesOf i, ∃ tree, i.book.trees[t]? = some tree)
    (fits : ∀ w (hw : w < i.old.layout.members.size), ColFits i.old.layout w
      (Returns.shapeAt i i.old.layout.members[w]).mainRows
      (Returns.shapeAt i i.old.layout.members[w]).maskRows (2 ^ i.old.layout.k) (2 ^ i.old.layout.h))
    (keptRows : keptCount i.old.layout
      (fun w => (Returns.shapeAt i (i.old.layout.members.getD w 0)).mainRows)
      (List.range i.old.layout.members.size) = i.old.keptRows)
    (fresh : (Returns.shapeAt i i.old.fresh).maskRows = 2 ^ i.old.layout.h)
    {pl : Array (Nat × Nat)} (hpl : placesOf i = some pl) : g16Ok i pl = true := by
  cases placesOf_some hpl
  have hids : idsOf i = i.old.layout.members.push i.old.fresh := by
    unfold idsOf singleRowsOracles
    simp [masks]
  have hsz : (idsOf i).size = i.old.layout.members.size + 1 := by rw [hids, Array.size_push]
  have hmem : ∀ w (hw : w < i.old.layout.members.size),
      (idsOf i)[w]'(by omega) = i.old.layout.members[w] := by
    intro w hw
    simp only [hids, Array.getElem_push_lt hw]
  have hfr : (idsOf i)[i.old.layout.members.size]'(by omega) = i.old.fresh := by
    simp only [hids, Array.getElem_push_eq]
  unfold g16Ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨masks, shape⟩, ?_⟩, fun w hw => ?_⟩,
    (src_at stated htr (w := i.old.layout.members.size) (by omega)).1⟩, ?_⟩
  · rw [← keptRows]
    refine keptCount_congr _ _ fun w hw => ?_
    beta_reduce
    have hw' := List.mem_range.1 hw
    rw [(src_at stated htr (by omega : w < (idsOf i).size)).2.1, hmem w hw',
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw', Option.getD_some]
  · obtain ⟨hh, h1, h2⟩ := src_at stated htr (by omega : w < (idsOf i).size)
    refine ⟨hh, ?_⟩
    rw [h1, h2, hmem w hw]
    exact colFitsB_of (fits w hw)
  · rw [(src_at stated htr (w := i.old.layout.members.size) (by omega)).2.2, hfr]
    exact fresh

/-- The layout's own shape test, from its five clauses. -/
theorem shapeFits_of (h1 : i.old.gamma.length = i.old.layout.k)
    (h2 : i.old.layout.h ≤ i.old.layout.k)
    (h3 : i.old.layout.kept.size = i.old.layout.members.size)
    (h4 : i.old.layout.mainFirst.size = i.old.layout.members.size)
    (h5 : i.old.layout.maskFirst.size = i.old.layout.members.size) :
    VerifiableInference.Desc.Own.shapeFits i.old = true := by
  simp [VerifiableInference.Desc.Own.shapeFits, h1, h2, h3, h4, h5]

/-- **`g16Ok` from the static premises.** -/
theorem StaticFits.g16_ok {L : Nat} (F : StaticFits i L) {pl : Array (Nat × Nat)}
    (hpl : placesOf i = some pl) : g16Ok i pl = true :=
  g16Ok_core F.masks (shapeFits_of F.challenges F.maskVars F.keptSize F.mainSize F.maskSize)
    F.stated (fun t ht => by obtain ⟨tree, h, -⟩ := F.trees t ht; exact ⟨tree, h⟩)
    F.fits F.keptRows F.fresh hpl

/-! ## 4. From upstream's `ReadFits` -/

/-- The trees' clauses of `AllOpen`, without the columns. -/
theorem allOpen_facts {S : Statement} {ft : Nat} {B0 : TreeBook} :
    ∀ (ts : List Nat) (c : List Col), Returns.AllOpen S ft pos B0 ts c →
      ∀ t ∈ ts, ∃ tree, B0.trees[t]? = some tree ∧ _root_.Tw.K2.leafOk S tree = true ∧
        (tree.oneList = true → tree.lists = 0) ∧ tree.shape.logN ≤ pos.logN
  | [], _, _, t, ht => by simp at ht
  | t :: ts, c, hA, t', ht => by
    obtain ⟨tree, h0, h1, h2, h3, -, -, hrest⟩ := hA
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨tree, h0, h1, h2, h3⟩
    · exact allOpen_facts ts _ hrest t' ht

/-- **`ReadFits` gives the static premises**, where the positions' range is `L` and every opened
tree is at least `L` deep (`ReadFits` asks at most `L`). -/
theorem StaticFits.of_readFits {L : Nat} (F : Returns.ReadFits i pos) (hL : pos.logN = L)
    (hd : ∀ t ∈ Returns.treesOf i, ∀ tree, i.book.trees[t]? = some tree → L ≤ tree.shape.logN) :
    StaticFits i L where
  masks := F.masks
  challenges := F.challenges
  maskVars := F.maskVars
  keptSize := F.keptSize
  mainSize := F.mainSize
  maskSize := F.maskSize
  placed := F.placed
  stated := F.stated
  own := F.own
  trees := fun t ht => by
    obtain ⟨tree, h0, h1, h2, h3⟩ := allOpen_facts _ _ F.opens t ht
    exact ⟨tree, h0, h1, h2, Nat.le_antisymm (hL ▸ h3) (hd t ht tree h0)⟩
  fits := F.fits
  keptRows := F.keptRows
  fresh := F.fresh

/-- **`staticOk` from `ReadFits`** at the positions `ofDraws L ds`. -/
theorem staticOk_of_readFits {L : Nat} {ds : List Nat}
    (F : Returns.ReadFits i (Positions.ofDraws L ds))
    (hd : ∀ t ∈ Returns.treesOf i, ∀ tree, i.book.trees[t]? = some tree → L ≤ tree.shape.logN) :
    staticOk i L = true :=
  (StaticFits.of_readFits F rfl hd).static_ok

/-- **`g16Ok` from `ReadFits`** (no condition on the depth). -/
theorem g16Ok_of_readFits (F : Returns.ReadFits i pos) {pl : Array (Nat × Nat)}
    (hpl : placesOf i = some pl) : g16Ok i pl = true :=
  g16Ok_core F.masks (shapeFits_of F.challenges F.maskVars F.keptSize F.mainSize F.maskSize)
    F.stated (fun t ht => by
      obtain ⟨tree, h, -⟩ := allOpen_facts _ _ F.opens t ht
      exact ⟨tree, h⟩) F.fits F.keptRows F.fresh hpl

/-! ## 5. Carrying the trees' depth across the sending

Upstream states the trees' facts at the input with the book IN FRONT of the sending
(`Returns.inFront`); the switch reads the book BEHIND it. The sending only lays new places and trees
behind the old ones (upstream `Returns.older_sent` at the honest sending, `sending_keeps_at_yes` in
AtFullSide/K2/BookTreesA.lean at any yes of the switch), so the opened trees and their depths
carry over. -/

/-- **The opened trees and their depth carry over** to an input with the same carried rows, in
which every older place and tree stands as it was. -/
theorem depth_carried {i i' : SwIn} {L : Nat} (hold : i'.old = i.old)
    (hpl : ∀ o, o < i.book.place.size → i'.book.place[o]? = i.book.place[o]?)
    (htr : ∀ t, t < i.book.trees.size → i'.book.trees[t]? = i.book.trees[t]?)
    (hp : ∀ o ∈ (Returns.idsOf i).toList, o < i.book.place.size)
    (hd : ∀ t ∈ Returns.treesOf i, ∃ tree, i.book.trees[t]? = some tree ∧ tree.shape.logN = L) :
    Returns.treesOf i' = Returns.treesOf i ∧
      ∀ t ∈ Returns.treesOf i', ∀ tree, i'.book.trees[t]? = some tree → tree.shape.logN = L := by
  have hids : Returns.idsOf i' = Returns.idsOf i := by
    unfold Returns.idsOf; rw [hold]
  have hpls : Returns.placesOf i' = Returns.placesOf i := by
    unfold Returns.placesOf
    rw [hids]
    refine Array.map_congr_left fun o ho => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      hpl o (hp o (Array.mem_toList_iff.2 ho))]
  have htrs : Returns.treesOf i' = Returns.treesOf i := by
    unfold Returns.treesOf; rw [hpls]
  refine ⟨htrs, fun t ht tree h => ?_⟩
  rw [htrs] at ht
  obtain ⟨tree0, h0, hL⟩ := hd t ht
  have hlt : t < i.book.trees.size := (Array.getElem?_eq_some_iff.1 h0).1
  rw [htr t hlt, h0] at h
  cases h
  exact hL

/-- **`staticOk` behind the sending**, from a yes of `readOld` there and the depth in front. -/
theorem staticOk_carried {i i' : SwIn} {L : Nat} {B : TreeBook}
    {left : List Col} {y : Array E} (h : readOld i' pos = .ok (B, left, y)) (hL : pos.logN = L)
    (hold : i'.old = i.old)
    (hpl : ∀ o, o < i.book.place.size → i'.book.place[o]? = i.book.place[o]?)
    (htr : ∀ t, t < i.book.trees.size → i'.book.trees[t]? = i.book.trees[t]?)
    (hp : ∀ o ∈ (Returns.idsOf i).toList, o < i.book.place.size)
    (hd : ∀ t ∈ Returns.treesOf i, ∃ tree, i.book.trees[t]? = some tree ∧ tree.shape.logN = L) :
    staticOk i' L = true := by
  obtain ⟨-, hd'⟩ := depth_carried hold hpl htr hp hd
  refine staticOk_of_readOld h hL fun pl hpl' t ht tree htree => ?_
  rw [treesOf_of_places hpl'] at ht
  exact Nat.le_of_eq (hd' t ht tree htree).symm

/-- **The static premises carry over** from the input in front of the sending to the one behind
it (upstream `Returns.Older`, which `Returns.older_sent` gives at the sending): the copy of upstream
`ReadFits.older` with the trees' clause in place of the columns'. -/
theorem StaticFits.older {i i' : SwIn} {L : Nat} (h : Returns.Older i i') (F : StaticFits i L) :
    StaticFits i' L := by
  have hids : Returns.idsOf i = i.old.layout.members.push i.old.fresh := by
    unfold Returns.idsOf singleRowsOracles
    rw [F.masks]
    rfl
  have hfresh : i.old.fresh < i.st.oracles.size :=
    F.stated _ (by rw [hids]; simp)
  have hmem : ∀ w, i.old.layout.members.getD w 0 < i.st.oracles.size := fun w => by
    by_cases hw : w < i.old.layout.members.size
    · refine F.stated _ ?_
      rw [hids, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw]
      simp
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hfresh
  have lt_of : ∀ {α : Type} (a b : Array α) (o : Nat), o < b.size → a[o]? = b[o]? → o < a.size :=
    fun a b o ho e => by
      rw [Array.getElem?_eq_getElem ho] at e
      exact (Array.getElem?_eq_some_iff.1 e).1
  have htrs := h.sameTrees F.placed
  refine
    { masks := by rw [h.old]; exact F.masks
      challenges := by rw [h.old]; exact F.challenges
      maskVars := by rw [h.old]; exact F.maskVars
      keptSize := by rw [h.old]; exact F.keptSize
      mainSize := by rw [h.old]; exact F.mainSize
      maskSize := by rw [h.old]; exact F.maskSize
      placed := fun o ho => by
        rw [h.sameIds] at ho
        exact lt_of _ _ o (F.placed o ho) (h.places o (F.placed o ho))
      stated := fun o ho => by
        rw [h.sameIds] at ho
        exact lt_of _ _ o (F.stated o ho) (h.msgs o (F.stated o ho))
      own := fun t ht tree he q hq => by
        rw [htrs] at ht
        obtain ⟨tr, h0, -⟩ := F.trees t ht
        rw [h.trees t (Array.getElem?_eq_some_iff.1 h0).1] at he
        rw [h.sameIds]
        exact F.own t ht tree he q hq
      trees := fun t ht => by
        rw [htrs] at ht
        obtain ⟨tree, h0, h1, h2, h3⟩ := F.trees t ht
        refine ⟨tree, by rw [h.trees t (Array.getElem?_eq_some_iff.1 h0).1]; exact h0, ?_, h2, h3⟩
        rw [Returns.leafOk_same fun q hq => h.msgs q (F.stated q (F.own t ht tree h0 q hq))]
        exact h1
      fits := ?_
      keptRows := ?_
      fresh := by rw [h.old, h.sameShape _ hfresh]; exact F.fresh }
  · rw [h.old]
    intro w hw
    have e : i.old.layout.members[w] = i.old.layout.members.getD w 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw]
      rfl
    rw [h.sameShape _ (e ▸ hmem w)]
    exact F.fits w hw
  · rw [h.old]
    have e : (fun w => (Returns.shapeAt i' (i.old.layout.members.getD w 0)).mainRows) =
        fun w => (Returns.shapeAt i (i.old.layout.members.getD w 0)).mainRows :=
      funext fun w => by rw [h.sameShape _ (hmem w)]
    rw [e]
    exact F.keptRows

end FlashVerify.Lane.Enc.ReadOld.BookTie

/-! ## 6. At the plan: every tree a switch opens has the old main code's depth, at all 25 places

Upstream's `link_five_reached`, `head_five_reached`, `fin_five_reached`
(Johnson/Desc/K2/Honest/Returns/FiveReached.lean) give, at a state reached in front of each of the
25 code switches (links 1 … 23 at border 14 (m + 1) + 2, the output head's at 339, behind the last
segment at 353), under upstream's premises on the public files and the opening: the opened trees
pair by pair with the plan's list of read trees `n.read`, each tree of the entry's depth
(`AllFive`); and `read_written` makes `n.read` the written `readWAt link`. The one closed fact
here (`depth_written`, by Lean's kernel) says every entry of those 25 written lists has depth
`logW`, the old main code's depth (`logW_eq`: 23). So every opened tree is exactly `logW` deep:
the depth premise of `StaticFits`. -/

namespace FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan
open OnBytes
open VerifiableInference.Desc (Block Chain FileDescription OpenedColumn)
open VerifiableInference.Desc.First (S HeadOwn FinOwn)
open VerifiableInference.Desc.First.K2 (headFrontOf finFrontOf finishFrontQ)
open VerifiableInference.Desc.First.K2Hands (shW)
open VerifiableInference.Desc.K12.Door (snAt sendsAreB laidAtCodes)
open VerifiableInference.Desc.K13.Law (LFull)
open VerifiableInference.Desc.Sound (below)
open VerifiableInference.PlanWritten (cutOf cutFirstFull madeRow)
open Johnson.Desc.First.Walk.Tied (Reach)
open P1K2 (Prep Nums prepOf numsAt)
open _root_.Tw.K2 (Par9 Sent SwIn)
open ProofFile (Cl)
open VerifiableInference.Desc.K2.Honest.Returns (AllFive readWAt logW inFront read_written frontAt
  link_five_reached head_five_reached fin_five_reached)

/-- Every entry of a list of read trees has depth `L`. -/
def depthB (L : Nat) (rd : List (Nat × Nat × Nat)) : Bool := rd.all fun r => r.2.1 == L

/-- From `AllFive` and the entries' depth: every tree of the list is in the book at depth `L`. -/
theorem depth_of_allFive {ft logN L : Nat} {B : TreeBook} :
    ∀ (ts : List Nat) (rd : List (Nat × Nat × Nat)), AllFive ft logN B ts rd →
      depthB L rd = true → ∀ t ∈ ts, ∃ tree, B.trees[t]? = some tree ∧ tree.shape.logN = L
  | [], [], _, _, t, ht => by simp at ht
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim
  | t :: ts, r :: rd, h, hd, t', ht => by
    obtain ⟨⟨tree, h1, -, -, h4, -⟩, h⟩ := h
    simp only [depthB, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hd
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨tree, h1, h4.trans hd.1⟩
    · exact depth_of_allFive ts rd h hd.2 t' ht

set_option maxRecDepth 1000000 in
/-- **At the written values every tree that a code switch reads has the old main code's depth**, at
all 25 places (links 1 … 24, and behind the last segment). By Lean's kernel. -/
theorem depth_written :
    (((List.range' 1 24).all fun l => (readWAt (some l)).any (depthB logW)) &&
      (readWAt none).any (depthB logW)) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The old main code's depth is 23. By Lean's kernel. -/
theorem logW_eq : logW = 23 := by decide +kernel

theorem depth_link {l : Nat} (h1 : 1 ≤ l) (h24 : l ≤ 24) {rd : List (Nat × Nat × Nat)}
    (h : readWAt (some l) = some rd) : depthB logW rd = true := by
  have hw := depth_written
  rw [Bool.and_eq_true] at hw
  have := List.all_eq_true.1 hw.1 l (by rw [List.mem_range'_1]; omega)
  rw [h] at this
  exact this

theorem depth_fin {rd : List (Nat × Nat × Nat)} (h : readWAt none = some rd) :
    depthB logW rd = true := by
  have hw := depth_written
  rw [Bool.and_eq_true, h] at hw
  exact hw.2

variable {P : VerifierAndGoals.PublicFiles} {pp : Inst.Model.ScalesAndPolicy} {lay : ByteArray}
  {F : FileDescription ProofFile.Inst} {Z : ProofFile.Pub} {Bs : ProofFile.PureBase}
  {base : List (Block S Cl)} {c : Chain S Cl} {A : ProofFile.SharedSeat} {B : ProofFile.SecondSeat}
  {z : ProofFile.InstPub}

/-- **At the switch into group m + 1** (m < 23, border 14 (m + 1) + 2): every tree that the reading
opens is in the book in front of the sending, at depth `logW`. -/
theorem link_depth_reached (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {m : Nat} (h23 : m < 23) {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp)
    (hn : numsAt Pp (some (m + 1)) = some n) {s : S}
    (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) (14 * (m + 1) + 2) (z, s))
    (L : Params.ReqLink) (Q : ReqGroup) (P9 : Par9) (y : Sent) (rL : Fmt.RoundView)
    (cols : List OpenedColumn) :
    ∀ t ∈ VerifiableInference.Desc.K2.Honest.Returns.treesOf
        (inFront P9 (frontAt s L Q) s.book y rL cols),
      ∃ tree, s.book.trees[t]? = some tree ∧ tree.shape.logN = logW :=
  depth_of_allFive _ _ (link_five_reached hS hR O hpl hcut hsh hy hB hLd h23 hP hn hr L Q P9 y rL
    cols) (depth_link (by omega) (by omega) (read_written O hy hP hn))

/-- **At the output head's switch** (border 339, link 24). -/
theorem head_depth_reached (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp)
    (hn : numsAt Pp (some 24) = some n) {s : S}
    (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 339 (z, s)) {a : HeadOwn}
    (here : s.here = .head a) {G : ReqGroup}
    (group : s.check.frame.groups[s.check.frame.link]? = some G) (T : SwitchTarget) (P9 : Par9)
    (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn) :
    ∀ t ∈ VerifiableInference.Desc.K2.Honest.Returns.treesOf
        (inFront P9 (headFrontOf s a T) s.book y rL cols),
      ∃ tree, s.book.trees[t]? = some tree ∧ tree.shape.logN = logW :=
  depth_of_allFive _ _ (head_five_reached hS hR O hpl hcut hsh hy hB hLd hP hn hr here group T P9 y
    rL cols) (depth_link (by omega) (by omega) (read_written O hy hP hn))

/-- **Behind the last segment** (border 353, behind the quiet front). -/
theorem fin_depth_reached (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp) (hn : numsAt Pp none = some n)
    {s t : S} (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 353 (z, s))
    (hq : finishFrontQ s = .ok t) {a : FinOwn} (here : t.here = .fin a) (Q : ReqGroup)
    (P9 : Par9) (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn) :
    ∀ u ∈ VerifiableInference.Desc.K2.Honest.Returns.treesOf
        (inFront P9 (finFrontOf t a Q) t.book y rL cols),
      ∃ tree, t.book.trees[u]? = some tree ∧ tree.shape.logN = logW :=
  depth_of_allFive _ _ (fin_five_reached hS hR O hpl hcut hsh hy hB hLd hP hn hr hq here Q P9 y rL
    cols) (depth_fin (read_written O hy hP hn))

/-- The depth clause in `StaticFits.of_readFits`'s form, from any of the three. -/
theorem depth_ge {i : SwIn} {L : Nat}
    (hd : ∀ t ∈ VerifiableInference.Desc.K2.Honest.Returns.treesOf i,
      ∃ tree, i.book.trees[t]? = some tree ∧ tree.shape.logN = L) :
    ∀ t ∈ VerifiableInference.Desc.K2.Honest.Returns.treesOf i, ∀ tree,
      i.book.trees[t]? = some tree → L ≤ tree.shape.logN := fun t ht tree h => by
  obtain ⟨tree0, h0, hL⟩ := hd t ht
  rw [h0] at h
  cases h
  exact Nat.le_of_eq hL.symm

/-- **The static premises at the switch into group m + 1**, in front of the sending: from
upstream's `ReadFits` there (what upstream's law on a segment's first place asks, `LinkSent.reads`)
at positions of range `logW`, the depth by the plan. Carry it behind the sending with
`StaticFits.older` and `Returns.older_sent`, then `StaticFits.static_ok`, `StaticFits.g16_ok`. -/
theorem link_staticFits (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {m : Nat} (h23 : m < 23) {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp)
    (hn : numsAt Pp (some (m + 1)) = some n) {s : S}
    (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) (14 * (m + 1) + 2) (z, s))
    (L : Params.ReqLink) (Q : ReqGroup) (P9 : Par9) (y : Sent) (rL : Fmt.RoundView)
    (cols : List OpenedColumn) {pos : Positions}
    (R : VerifiableInference.Desc.K2.Honest.Returns.ReadFits
      (inFront P9 (frontAt s L Q) s.book y rL cols) pos) (hpos : pos.logN = logW) :
    StaticFits (inFront P9 (frontAt s L Q) s.book y rL cols) logW :=
  StaticFits.of_readFits R hpos (depth_ge
    (link_depth_reached hS hR O hpl hcut hsh hy hB hLd h23 hP hn hr L Q P9 y rL cols))

/-- **The static premises at the output head's switch**, as `link_staticFits`. -/
theorem head_staticFits (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp)
    (hn : numsAt Pp (some 24) = some n) {s : S}
    (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 339 (z, s)) {a : HeadOwn}
    (here : s.here = .head a) {G : ReqGroup}
    (group : s.check.frame.groups[s.check.frame.link]? = some G) (T : SwitchTarget) (P9 : Par9)
    (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn) {pos : Positions}
    (R : VerifiableInference.Desc.K2.Honest.Returns.ReadFits
      (inFront P9 (headFrontOf s a T) s.book y rL cols) pos) (hpos : pos.logN = logW) :
    StaticFits (inFront P9 (headFrontOf s a T) s.book y rL cols) logW :=
  StaticFits.of_readFits R hpos (depth_ge
    (head_depth_reached hS hR O hpl hcut hsh hy hB hLd hP hn hr here group T P9 y rL cols))

/-- **The static premises behind the last segment**, as `link_staticFits`. -/
theorem fin_staticFits (hS : VerifierAndGoals.InScope P = true)
    (hR : VerifierAndGoals.readFiles P = .ok pp)
    (O : IM.Open OnBytes.secondHashFunction P.pol lay P.KL F Z Bs base c A B)
    (hpl : F.planOk = true) (hcut : cutOf c.blocksInOrder = cutFirstFull) (hsh : Z.first.shape = shW)
    (hy : madeRow Z = true) (hB : sendsAreB Z.made.proof.1 358 (snAt Z Bs.G₀ IM.placesW) = true)
    (hLd : laidAtCodes Z.first.codes Z.made.proof.1 = some LFull)
    {Pp : Prep} {n : Nums} (hP : prepOf Z Bs.G₀ = some Pp) (hn : numsAt Pp none = some n)
    {s t : S} (hr : Reach 0 (c.blocksInOrder.map below) (ProofFile.startS Z) 353 (z, s))
    (hq : finishFrontQ s = .ok t) {a : FinOwn} (here : t.here = .fin a) (Q : ReqGroup)
    (P9 : Par9) (y : Sent) (rL : Fmt.RoundView) (cols : List OpenedColumn) {pos : Positions}
    (R : VerifiableInference.Desc.K2.Honest.Returns.ReadFits
      (inFront P9 (finFrontOf t a Q) t.book y rL cols) pos) (hpos : pos.logN = logW) :
    StaticFits (inFront P9 (finFrontOf t a Q) t.book y rL cols) logW :=
  StaticFits.of_readFits R hpos (depth_ge
    (fin_depth_reached hS hR O hpl hcut hsh hy hB hLd hP hn hr hq here Q P9 y rL cols))

end FlashVerify.Lane.Enc.ReadOld.BookTie.AtPlan
