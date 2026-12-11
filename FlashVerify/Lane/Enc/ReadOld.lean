import Johnson.Top.H0.Tw.K2C.AsksWhole
import FlashVerify.Transcript.Positions
import OnBytes.Chain.Draws
import Fmt.Rules6Laws

/-!
# SW-3: reading the old rows of a switch (`readOld`): open the old trees at the positions, book update

Upstream `Johnson/Top/H0/Tw/K2/Switch.lean` `readOld i pos` (G8–G16), at `pos = Positions.ofDraws L
ds` (SW-1/SW-2). `readOld` does no arithmetic before G16: G8–G15 are look-ups in public data (the
plan's), the book update, and a layout of the opened columns. So the work splits in three:

* **Static** (`staticOk i L`, a Bool on the **live** switch input `i.book`/`i.st`/`i.old`; no stored
  file holds it, so it is NOT decided at the stored files (soundness audit, 9 Nov): it comes from
  SW-3d's circuit check or SW-3t's `BookTie.StaticFits.static_ok`): G13 (places), G14, G8–G11 at every opened tree (`openS`,
  which also makes the book update), every opened tree at the positions' range `L` (the only case
  supported: then a tree's own list is `pos.all`, no `% 2^logN` re-sort, no `idxOf?`), and the
  look-ups of G15.
* **The columns' layout** (no constraint): the old copies' columns `i.opened` are, tree after tree
  (`treesOf`, increasing), one column a used slot `k`: key = the tree's, position = slot value
  `a_k`, words `w t k` (cells; the tree's width). G12 then holds by construction.
* **The positions' list** `pos.all = listOfT ds` (sorted, each once) IS used inside (G12 positions,
  G15 indexing, G16 size), so it gets a gadget, `PosList.circuit m` (section 4): `m` slot cells with
  use flags, checked against the `m` draw cells (prefix of used slots, increasing, set-equal by two
  product chains). Sound for any cells, complete (`spec_exists`: honest slots exist).

Theorems:
* `readOld_eq` (soundness against upstream): `staticOk`, the columns' layout `ho`, and G16's
  `rowsSymbols i.old (openedOf …) c = some y` give `readOld i (ofDraws L ds) = .ok (bookOf i L, left,
  y)`. `readOld_of_slots` is the same in slot form (`(List.range c).map av = listOfT ds`, which is
  `PosList.ListSpec`'s last clause).
* `readOld_inv_cells` (completeness against upstream): under `staticOk`, every yes has that shape.
* Parts: `openOne_step`/`open_fold` (G8–G12, the book update), `symbolsAt_eq`/`symbols_mapM` (G15),
  `openOne_inv`/`open_fold_inv` (backwards), `PosList.spec_of_facts`/`facts_of_spec`.

**Not done here: G16** (`rowsSymbols`, the only arithmetic: lay each position's member columns into
the main/mask tables and fold them at `gamma`). It is the hypothesis `hy`. Proposed gadget (SW-3b):
`EqTable` of `gamma` once per switch, then per slot one degree-2 sum `Σ_b eqW_b · table_b` per output
coordinate (upstream `OnBytes.Slice.readV_foldLowB_of`: `foldLow v g` entry 0 = that sum), with the
table entries a static selection of column cells (`OnBytes.mainTable`/`maskTable`,
`singleRowsSymbols_inv`, and `Returns.rowsSymbols_returns` for the yes).
No hash here: upstream `readOld` checks no opening against a root (the strict reader did). Binding
the column words to the old trees' leaves (`forestChannelP` with the slot positions and a leaf hash
taken as a parameter, CutHashI rule) is the caller's (K2-2 / K2-C).
-/

namespace FlashVerify.Lane.Enc.ReadOld
open OnBytes
open _root_.Tw.K2 (SwIn Col openOne readOld)
open VerifiableInference.Desc.Own (colsStand symbolsAt rowsSymbols whereOpened Opened)

/-! ## 1. The opening loop (G8–G12) and the book update, on values -/

/-- [G9] on a tree: openOne's test on what shares a leaf. -/
def g9 (S : Statement) (tree : Tree) : Bool :=
  match tree.parts.toList.filterMap fun o =>
      (S.oracles[o]?).bind fun x => if x.shape.answers == 0 then none else some x.groups with
  | [] => true
  | a :: l => l.all (· == a) && (!tree.oneList || decide (a.length ≤ 1))

/-- **The book update** of one opening: the tree's count of lists goes up by one. -/
def bump (B : TreeBook) (t : Nat) : TreeBook :=
  { B with trees := B.trees.modify t fun x => { x with lists := x.lists + 1 } }

/-- **The opening loop without columns**: G8–G11 at each tree, with the book updated as it goes.
The positions' range `L` must be every tree's own (the only case of this gadget: the tree's own list
is the positions' list). -/
def openS (S : Statement) (B0 : TreeBook) (L : Nat) : List Nat → TreeBook → Option TreeBook
  | [], B => some B
  | t :: ts, B =>
    match B.trees[t]?, B0.trees[t]? with
    | some tree, some tree0 =>
      if (g9 S tree && (!tree.oneList || tree.lists == 0) && tree0.shape.logN == L) = true then
        openS S B0 L ts (bump B t)
      else none
    | _, _ => none

/-- A tree's width (words a column). -/
def width (tree : Tree) : Nat := tree.shape.mainWidth + tree.shape.maskWidth

/-- The width of the tree at place `t` of the book. -/
def widthAt (B : TreeBook) (t : Nat) : Nat := ((B.trees[t]?).map width).getD 0

/-- The key of the tree at place `t` (its number less the chain's first tree). -/
def keyAt (ft : Nat) (B : TreeBook) (t : Nat) : Nat := ((B.trees[t]?).map fun x => x.number - ft).getD 0

/-- The columns of one tree: key, position, words. -/
def colsAt (key : Nat) (xs : List Nat) (ws : List (List UInt64)) : List Col :=
  (xs.zip ws).map fun p => (key, p.1, p.2)

theorem colsAt_length {key : Nat} {xs : List Nat} {ws : List (List UInt64)}
    (h : ws.length = xs.length) : (colsAt key xs ws).length = xs.length := by
  simp [colsAt, h]

theorem colsAt_words {key : Nat} {xs : List Nat} {ws : List (List UInt64)}
    (h : ws.length = xs.length) : (colsAt key xs ws).map (fun y => y.2.2) = ws := by
  induction xs generalizing ws with
  | nil => cases ws with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih => cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have := ih h
      simp only [colsAt] at this ⊢
      simp only [List.zip_cons_cons, List.map_cons, this]

theorem colsAt_stand {key W : Nat} {xs : List Nat} {ws : List (List UInt64)}
    (h : ws.length = xs.length) (hw : ∀ v ∈ ws, v.length = W) :
    colsStand key W (colsAt key xs ws) xs = true := by
  induction xs generalizing ws with
  | nil => cases ws <;> simp [colsStand, colsAt]
  | cons x xs ih => cases ws with
    | nil => simp at h
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih h (fun v hv => hw v (List.mem_cons_of_mem _ hv))
      simp only [colsStand, colsAt, List.zip_cons_cons, List.map_cons, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true, beq_iff_eq] at ih' ⊢
      exact ⟨⟨⟨trivial, trivial⟩, hw w List.mem_cons_self⟩, ih'⟩

/-- **One opening** (`openOne`, G8–G12): at a tree whose range is the positions', the next
`all.size` columns are this tree's, and the book's count goes up. -/
theorem openOne_step {S : Statement} {ft : Nat} {pos : Positions} {B0 B : TreeBook} {t : Nat}
    {cs rest : List Col} {acc : Array (Nat × Array Nat × Array (Array F))} {tree tree0 : Tree}
    (hB : B.trees[t]? = some tree) (hB0 : B0.trees[t]? = some tree0)
    (hok : (g9 S tree && (!tree.oneList || tree.lists == 0) && tree0.shape.logN == pos.logN) = true)
    (hlen : cs.length = pos.all.size)
    (hst : colsStand (tree0.number - ft) (width tree0) cs pos.all.toList = true) :
    openOne S ft pos B0 t (B, cs ++ rest, acc) =
      .ok (bump B t, rest, acc.push (t, pos.all, (cs.map fun y => y.2.2.toArray).toArray)) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨h9, h10⟩, hL⟩ := hok
  unfold g9 at h9
  have hxs : Blk.ownList tree0 pos = pos.all := by simp [Blk.ownList, hL]
  have htake : (cs ++ rest).take pos.all.size = cs := by
    rw [← hlen]; exact List.take_left' rfl
  have hdrop : (cs ++ rest).drop pos.all.size = rest := by
    rw [← hlen]; exact List.drop_left' rfl
  unfold openOne
  simp only [hB, hB0]
  rw [if_neg (by simpa using h9), if_neg (by simp [h10]), if_neg (by simp [hL])]
  simp only [hxs, htake, hdrop]
  rw [if_pos (by simp [hlen]; exact hst)]
  rfl

/-- The columns of the trees `ts`, one tree after the other, at the list `xs`; tree `t`'s words are
`ws t` (one list a position). -/
def colsOf (ft : Nat) (B0 : TreeBook) (xs : List Nat) (ws : Nat → List (List UInt64))
    (ts : List Nat) : List Col :=
  ts.flatMap fun t => colsAt (keyAt ft B0 t) xs (ws t)

/-- What the loop hands on for tree `t`: its place, the list, its columns' words. -/
def outOf (pos : Positions) (ws : Nat → List (List UInt64)) (t : Nat) :
    Nat × Array Nat × Array (Array F) :=
  (t, pos.all, ((ws t).map List.toArray).toArray)

/-- **The opening loop** (`readOld`'s `foldlM openOne`): where the static loop `openS` says yes and
each tree's words are as many as the list, each of the tree's width, the loop takes each tree's
columns, updates the book as `openS` does, and hands on `outOf` of each tree. -/
theorem open_fold {S : Statement} {ft : Nat} {pos : Positions} {B0 : TreeBook}
    (ws : Nat → List (List UInt64)) :
    ∀ (ts : List Nat) (B B' : TreeBook) (rest : List Col)
      (acc : Array (Nat × Array Nat × Array (Array F))),
    openS S B0 pos.logN ts B = some B' →
    (∀ t ∈ ts, (ws t).length = pos.all.size ∧ ∀ v ∈ ws t, v.length = widthAt B0 t) →
    ts.foldlM (fun s t => openOne S ft pos B0 t s)
        (B, colsOf ft B0 pos.all.toList ws ts ++ rest, acc) =
      .ok (B', rest, acc ++ (ts.map (outOf pos ws)).toArray)
  | [], B, B', rest, acc, h, _ => by
    simp only [openS, Option.some.injEq] at h
    subst h
    simp [colsOf, pure, Except.pure]
  | t :: ts, B, B', rest, acc, h, hw => by
    unfold openS at h
    split at h
    · rename_i tree tree0 hB hB0
      split at h
      · rename_i hok
        obtain ⟨hl, hv⟩ := hw t List.mem_cons_self
        have hw0 : widthAt B0 t = width tree0 := by simp [widthAt, hB0]
        have hk0 : keyAt ft B0 t = tree0.number - ft := by simp [keyAt, hB0]
        have hl' : (ws t).length = pos.all.toList.length := by rw [hl, Array.length_toList]
        rw [List.foldlM_cons]
        simp only [colsOf, List.flatMap_cons, List.append_assoc]
        rw [openOne_step hB hB0 hok (by rw [colsAt_length hl', Array.length_toList])
          (by rw [← hk0, ← hw0]; exact colsAt_stand hl' hv)]
        simp only [bind, Except.bind]
        have ih := open_fold (S := S) (ft := ft) (pos := pos) (B0 := B0) ws ts (bump B t) B' rest
          (acc.push (t, pos.all, ((colsAt (keyAt ft B0 t) pos.all.toList (ws t)).map
            fun y => y.2.2.toArray).toArray)) h (fun t' ht => hw t' (List.mem_cons_of_mem _ ht))
        simp only [colsOf] at ih
        rw [ih]
        have hc : ((colsAt (keyAt ft B0 t) pos.all.toList (ws t)).map fun y => y.2.2.toArray) =
            (ws t).map List.toArray := by
          have e := colsAt_words (key := keyAt ft B0 t) hl'
          calc ((colsAt (keyAt ft B0 t) pos.all.toList (ws t)).map fun y => y.2.2.toArray)
              = ((colsAt (keyAt ft B0 t) pos.all.toList (ws t)).map fun y => y.2.2).map
                  List.toArray := by rw [List.map_map]; rfl
            _ = (ws t).map List.toArray := by rw [e]
        rw [hc]
        simp [outOf]
      · cases h
    · cases h

/-- A member of the static loop's list has a tree in the book at the positions' range. -/
theorem openS_mem {S : Statement} {B0 : TreeBook} {L : Nat} :
    ∀ (ts : List Nat) (B B' : TreeBook), openS S B0 L ts B = some B' →
      ∀ t ∈ ts, ∃ tree0, B0.trees[t]? = some tree0 ∧ tree0.shape.logN = L
  | [], _, _, _, t, ht => by simp at ht
  | t :: ts, B, B', h, t', ht => by
    unfold openS at h
    split at h
    · rename_i tree tree0 hB hB0
      split at h
      · rename_i hok
        rcases List.mem_cons.1 ht with rfl | ht
        · simp only [Bool.and_eq_true, beq_iff_eq] at hok
          exact ⟨tree0, hB0, hok.2⟩
        · exact openS_mem ts _ _ h t' ht
      · cases h
    · cases h

/-! ## 2. Reading the symbols (G15), on values -/

/-- The words skipped in a leaf before part `j`'s main symbols. -/
def mainSkip (tree : Tree) (j : Nat) : Nat := (tree.shape.mainSymbols.extract 0 j).foldl (· + ·) 0

/-- The words skipped in a leaf before part `j`'s mask symbols. -/
def maskSkip (tree : Tree) (j : Nat) : Nat :=
  tree.shape.mainWidth + (tree.shape.maskSymbols.extract 0 j).foldl (· + ·) 0

theorem find_outOf {pos : Positions} {ws : Nat → List (List UInt64)} :
    ∀ {ts : List Nat} {x : Nat}, x ∈ ts →
      (ts.map (outOf pos ws)).find? (·.1 == x) = some (outOf pos ws x)
  | [], _, hx => by simp at hx
  | t :: ts, x, hx => by
    simp only [List.map_cons, List.find?_cons]
    by_cases h : t = x
    · subst h; simp [outOf]
    · have hx' : x ∈ ts := by
        rcases List.mem_cons.1 hx with h' | h'
        · exact absurd h'.symm h
        · exact h'
      have hb : ((outOf pos ws t).1 == x) = false := by simp [outOf, h]
      rw [hb]
      exact find_outOf hx'

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a List.mem_cons_self,
      mapM_some f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

/-- The symbols of the oracle message read from a tree's words. -/
def symsOf (x : Oracle) (tree : Tree) (j : Nat) (vs : List (List UInt64)) : Array Column :=
  (vs.map fun v => Blk.columnOf x (mainSkip tree j) (maskSkip tree j) v.toArray).toArray

/-- **`symbolsAt`** (G15) at the loop's output: the message's symbols at each position are read from
its tree's words at that position. -/
theorem symbolsAt_eq {S : Statement} {B : TreeBook} {pos : Positions}
    {ws : Nat → List (List UInt64)} {ts : List Nat} {o : Nat} {p : Nat × Nat} {tree : Tree}
    {x : Oracle} (hp : p.1 ∈ ts) (hB : B.trees[p.1]? = some tree) (hx : S.oracles[o]? = some x)
    (hL : tree.shape.logN = pos.logN) (hl : (ws p.1).length = pos.all.size) :
    symbolsAt S B pos (ts.map (outOf pos ws)) o p = some (symsOf x tree p.2 (ws p.1)) := by
  unfold symbolsAt
  rw [hB, hx, find_outOf hp]
  simp only [outOf, whereOpened, hL, beq_self_eq_true, if_true, Option.bind_some]
  rw [mapM_some _ (fun i => Blk.columnOf x (mainSkip tree p.2) (maskSkip tree p.2)
      (((ws p.1).map List.toArray).toArray[i]!)) _ (fun i hi => by
    have hi' : i < (ws p.1).length := by rw [hl]; exact List.mem_range.1 hi
    simp [hi', mainSkip, maskSkip])]
  simp only [Option.map_some, symsOf]
  apply congrArg some
  apply congrArg List.toArray
  apply List.ext_getElem
  · simp [hl]
  · intro n h1 h2
    have hn : n < (ws p.1).length := by simpa using h2
    simp [hn]

/-! ## 3. The whole reading against upstream -/

/-- The oracle messages read (the carried rows' members, and the fresh mask). -/
def idsOf (i : SwIn) : Array Nat := singleRowsOracles i.old

/-- [G13] their places in the book. -/
def placesOf (i : SwIn) : Option (Array (Nat × Nat)) := (idsOf i).mapM fun o => i.book.place[o]?

/-- The trees opened: the places' trees, each once, increasing. -/
def treesOf (pl : Array (Nat × Nat)) : List Nat := listOfT (pl.map (·.1)).toList

/-- **The static part of `readOld`** (reads the live switch input; checked by SW-3d's circuit or
derived via SW-3t, never decided at the stored files):
G13, G14, G8–G11 with every opened tree at the positions' range `L`, and the look-ups of G15. -/
def staticOk (i : SwIn) (L : Nat) : Bool :=
  match placesOf i with
  | none => false
  | some pl =>
    ((treesOf pl).all fun t =>
        ((i.book.trees[t]?).map (·.parts)).getD #[] |>.all (singleRowsOracles i.old).contains) &&
      (openS i.st i.book L (treesOf pl) i.book).isSome &&
      (((idsOf i).zip pl).all fun y => (i.st.oracles[y.1]?).isSome)

/-- **The book after the reading** (the update): each opened tree's count of lists up by one. -/
def bookOf (i : SwIn) (L : Nat) : TreeBook :=
  match placesOf i with
  | none => i.book
  | some pl => (openS i.st i.book L (treesOf pl) i.book).getD i.book

/-- What the reading hands to `rowsSymbols`: each read message's symbols at the positions. -/
def openedOf (i : SwIn) (pl : Array (Nat × Nat)) (ws : Nat → List (List UInt64)) :
    Array (Array Column) :=
  ((idsOf i).zip pl).map fun y =>
    match i.book.trees[y.2.1]?, i.st.oracles[y.1]? with
    | some tree, some x => symsOf x tree y.2.2 (ws y.2.1)
    | _, _ => #[]

theorem mem_treesOf {pl : Array (Nat × Nat)} {y : Nat × Nat} (h : y ∈ pl.toList) :
    y.1 ∈ treesOf pl := by
  rw [treesOf, listOfT_eq, Fmt.listOf_mem]
  simp only [Array.toList_map, List.mem_map]
  exact ⟨y, h, rfl⟩

theorem mem_zip_right {α β : Type} {a : Array α} {b : Array β} {y : α × β}
    (h : y ∈ (a.zip b).toList) : y.2 ∈ b.toList := by
  rw [Array.toList_zip] at h
  exact (List.of_mem_zip h).2

/-- The static facts unpacked. -/
theorem static_parts {i : SwIn} {L : Nat} {pl : Array (Nat × Nat)} (hpl : placesOf i = some pl)
    (hS : staticOk i L = true) :
    ((treesOf pl).all fun t =>
        ((i.book.trees[t]?).map (·.parts)).getD #[] |>.all (singleRowsOracles i.old).contains) = true ∧
      openS i.st i.book L (treesOf pl) i.book = some (bookOf i L) ∧
      (((idsOf i).zip pl).all fun y => (i.st.oracles[y.1]?).isSome) = true := by
  have hS' := hS
  simp only [staticOk, hpl, Bool.and_eq_true] at hS'
  obtain ⟨⟨hAll, hOpenS⟩, hOr⟩ := hS'
  obtain ⟨B', hB'⟩ := Option.isSome_iff_exists.1 hOpenS
  have hbook : bookOf i L = B' := by simp [bookOf, hpl, hB']
  exact ⟨hAll, by rw [hbook]; exact hB', hOr⟩

/-- **The symbols' reading (G15) at the loop's output**: `readOld`'s `mapM symbolsAt` gives
`openedOf`. -/
theorem symbols_mapM {i : SwIn} {L : Nat} {ds : List Nat} {pl : Array (Nat × Nat)}
    (ws : Nat → List (List UInt64)) (hpl : placesOf i = some pl) (hS : staticOk i L = true)
    (hw : ∀ t ∈ treesOf pl, (ws t).length = (listOfT ds).length) :
    ((singleRowsOracles i.old).zip pl).mapM (fun y =>
        symbolsAt i.st i.book (Positions.ofDraws L ds)
          ((treesOf pl).map (outOf (Positions.ofDraws L ds) ws)).toArray.toList y.1 y.2) =
      some (openedOf i pl ws) := by
  obtain ⟨-, hB', hOr⟩ := static_parts hpl hS
  rw [Array.mapM_eq_mapM_toList]
  have hm : ((singleRowsOracles i.old).zip pl).toList.mapM (fun y =>
      symbolsAt i.st i.book (Positions.ofDraws L ds)
        ((treesOf pl).map (outOf (Positions.ofDraws L ds) ws)).toArray.toList y.1 y.2) =
      some (((singleRowsOracles i.old).zip pl).toList.map fun y =>
        match i.book.trees[y.2.1]?, i.st.oracles[y.1]? with
        | some tree, some x => symsOf x tree y.2.2 (ws y.2.1)
        | _, _ => #[]) := by
    apply mapM_some
    intro y hy
    have hy2 := mem_zip_right hy
    have hT := mem_treesOf hy2
    obtain ⟨tree, hBt, hLt⟩ := openS_mem _ _ _ hB' y.2.1 hT
    have hx : (i.st.oracles[y.1]?).isSome = true :=
      Array.all_eq_true_iff_forall_mem.1 hOr y (Array.mem_toList_iff.1 hy)
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 hx
    rw [hBt, hx']
    exact symbolsAt_eq (ws := ws) hT hBt hx' (by rw [hLt]; rfl)
      (by rw [hw _ hT]; simp [Positions.ofDraws])
  rw [hm]
  simp only [openedOf, idsOf, Functor.map, Option.map_some]
  apply congrArg some
  apply Array.ext'
  simp [Array.toList_zip]

/-- **`readOld` from the cells' facts** (soundness against upstream). Static: `staticOk` (decided).
Data: the positions are `ofDraws L ds`; the old copies' columns `i.opened` are, tree after tree, the
columns at the list `listOfT ds` with the words `ws t` (as many as the list, each of the tree's
width), followed by `left`; and the rows' symbols of what is read are `y` (G16). Then `readOld`
says yes, with the updated book `bookOf i L`, the columns left and `y`. -/
theorem readOld_eq {i : SwIn} {L : Nat} {ds : List Nat} {pl : Array (Nat × Nat)}
    (ws : Nat → List (List UInt64)) (left : List Col) (y : Array E)
    (hpl : placesOf i = some pl) (hS : staticOk i L = true)
    (hw : ∀ t ∈ treesOf pl, (ws t).length = (listOfT ds).length ∧
      ∀ v ∈ ws t, v.length = widthAt i.book t)
    (ho : i.opened = colsOf i.firstTree i.book (listOfT ds) ws (treesOf pl) ++ left)
    (hy : rowsSymbols i.old (openedOf i pl ws) (listOfT ds).length = some y) :
    readOld i (Positions.ofDraws L ds) = .ok (bookOf i L, left, y) := by
  obtain ⟨hAll, hB', -⟩ := static_parts hpl hS
  have hsize : (Positions.ofDraws L ds).all.size = (listOfT ds).length := by
    simp [Positions.ofDraws]
  have hall : (Positions.ofDraws L ds).all.toList = listOfT ds := by simp [Positions.ofDraws]
  have hw' : ∀ t ∈ treesOf pl, (ws t).length = (Positions.ofDraws L ds).all.size ∧
      ∀ v ∈ ws t, v.length = widthAt i.book t := by
    intro t ht; rw [hsize]; exact hw t ht
  have hF := open_fold (S := i.st) (ft := i.firstTree) (pos := Positions.ofDraws L ds)
    (B0 := i.book) ws (treesOf pl) i.book (bookOf i L) left #[] hB' hw'
  rw [hall] at hF
  refine VerifiableInference.Desc.First.K2.readOld_of
    (places := pl) (cols := ((treesOf pl).map (outOf (Positions.ofDraws L ds) ws)).toArray)
    (opened := openedOf i pl ws) ⟨hpl, hAll, ?_, symbols_mapM ws hpl hS (fun t ht => (hw t ht).1),
      by rw [hsize]; exact hy⟩
  rw [ho]; simpa [treesOf] using hF

/-! ### The converse (completeness against upstream): a yes has this shape -/

theorem colsStand_inv {key W : Nat} : ∀ {xs : List Nat} {cs : List Col},
    cs.length = xs.length → colsStand key W cs xs = true →
      cs = colsAt key xs (cs.map fun y => y.2.2) ∧ ∀ v ∈ cs.map (fun y => y.2.2), v.length = W
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, c :: cs, h, hs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [colsStand, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨hk, hx⟩, hw⟩, hs⟩ := hs
    obtain ⟨ih1, ih2⟩ := colsStand_inv (key := key) (W := W) h hs
    refine ⟨?_, ?_⟩
    · simp only [colsAt, List.map_cons, List.zip_cons_cons] at ih1 ⊢
      rw [← ih1]
      obtain ⟨c1, c2, c3⟩ := c
      simp only at hk hx
      rw [hk, hx]
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hw
      · exact ih2 v hv

/-- **One opening, backwards**: a yes of `openOne` at a tree of the positions' range takes the next
`all.size` columns, which stand at the list with the tree's key and width. -/
theorem openOne_inv {S : Statement} {ft : Nat} {pos : Positions} {B0 B : TreeBook} {t : Nat}
    {cols : List Col} {acc : Array (Nat × Array Nat × Array (Array F))} {tree tree0 : Tree}
    {r : TreeBook × List Col × Array (Nat × Array Nat × Array (Array F))}
    (hB : B.trees[t]? = some tree) (hB0 : B0.trees[t]? = some tree0)
    (hL : tree0.shape.logN = pos.logN) (h : openOne S ft pos B0 t (B, cols, acc) = .ok r) :
    ∃ ws : List (List UInt64), ws.length = pos.all.size ∧ (∀ v ∈ ws, v.length = width tree0) ∧
      cols = colsAt (tree0.number - ft) pos.all.toList ws ++ r.2.1 ∧
      r = (bump B t, r.2.1, acc.push (t, pos.all, (ws.map List.toArray).toArray)) := by
  have hxs : Blk.ownList tree0 pos = pos.all := by simp [Blk.ownList, hL]
  unfold openOne at h
  simp only [hB, hB0, hxs] at h
  split_ifs at h with h1 h2 h3 hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hlen, hst⟩ := hc
  cases h
  obtain ⟨e1, e2⟩ := colsStand_inv (by rw [hlen, Array.length_toList]) hst
  refine ⟨(cols.take pos.all.size).map fun y => y.2.2, by rw [List.length_map]; exact hlen, e2,
    ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop pos.all.size cols]
    exact congrArg (· ++ _) e1
  · simp only [List.map_map]; rfl

/-- **The opening loop, backwards** (distinct trees): a yes of the loop, where the static loop says
yes, has columns of `colsOf` shape for some words, and hands on `outOf`. -/
theorem open_fold_inv {S : Statement} {ft : Nat} {pos : Positions} {B0 : TreeBook} :
    ∀ (ts : List Nat) (B B' : TreeBook) (cols : List Col)
      (acc : Array (Nat × Array Nat × Array (Array F)))
      (r : TreeBook × List Col × Array (Nat × Array Nat × Array (Array F))),
    ts.Nodup → openS S B0 pos.logN ts B = some B' →
    ts.foldlM (fun s t => openOne S ft pos B0 t s) (B, cols, acc) = .ok r →
    ∃ ws : Nat → List (List UInt64),
      (∀ t ∈ ts, (ws t).length = pos.all.size ∧ ∀ v ∈ ws t, v.length = widthAt B0 t) ∧
      cols = colsOf ft B0 pos.all.toList ws ts ++ r.2.1 ∧
      r = (B', r.2.1, acc ++ (ts.map (outOf pos ws)).toArray)
  | [], B, B', cols, acc, r, _, h, hf => by
    simp only [openS, Option.some.injEq] at h
    subst h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hf
    subst hf
    exact ⟨fun _ => [], by simp, by simp [colsOf], by simp⟩
  | t :: ts, B, B', cols, acc, r, hnd, h, hf => by
    have hnd' := List.nodup_cons.1 hnd
    unfold openS at h
    split at h
    · rename_i tree tree0 hB hB0
      split at h
      · rename_i hok
        have hL : tree0.shape.logN = pos.logN := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.2
        rw [List.foldlM_cons] at hf
        cases hs : openOne S ft pos B0 t (B, cols, acc) with
        | error e => rw [hs] at hf; cases hf
        | ok r1 =>
          rw [hs] at hf
          simp only [bind, Except.bind] at hf
          obtain ⟨w1, hl1, hv1, hc1, hr1⟩ := openOne_inv hB hB0 hL hs
          rw [hr1] at hf
          obtain ⟨wr, hwr, hcr, hrr⟩ := open_fold_inv ts _ _ _ _ _ hnd'.2 h hf
          have hw0 : widthAt B0 t = width tree0 := by simp [widthAt, hB0]
          have hk0 : keyAt ft B0 t = tree0.number - ft := by simp [keyAt, hB0]
          refine ⟨fun x => if x = t then w1 else wr x, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · simp only [if_true]; exact ⟨hl1, fun v hv => by rw [hw0]; exact hv1 v hv⟩
            · have hne : x ≠ t := fun e => hnd'.1 (e ▸ hx)
              simp only [hne, if_false]; exact hwr x hx
          · have hcong : colsOf ft B0 pos.all.toList (fun x => if x = t then w1 else wr x) ts =
                colsOf ft B0 pos.all.toList wr ts := by
              apply List.flatMap_congr
              intro x hx
              have hne : x ≠ t := fun e => hnd'.1 (e ▸ hx)
              simp [hne]
            simp only [colsOf, List.flatMap_cons, if_true, List.append_assoc] at hcong ⊢
            rw [hcong, hc1, ← hk0, hcr]; rfl
          · have hcong : ts.map (outOf pos fun x => if x = t then w1 else wr x) =
                ts.map (outOf pos wr) := by
              apply List.map_congr_left
              intro x hx
              have hne : x ≠ t := fun e => hnd'.1 (e ▸ hx)
              simp [outOf, hne]
            rw [hrr, List.map_cons, hcong]
            simp [outOf]
      · cases h
    · cases h

theorem nodup_treesOf (pl : Array (Nat × Nat)) : (treesOf pl).Nodup :=
  (by rw [treesOf, listOfT_eq]; exact Fmt.listOf_incr _ : (treesOf pl).Pairwise (· < ·)).imp
    (fun h => Nat.ne_of_lt h)

/-- **Completeness against upstream**: where the static part holds, every yes of `readOld` at the
positions `ofDraws L ds` has the shape `readOld_eq` asks for: words `ws`, the book `bookOf i L`,
and `y` the rows' symbols of `openedOf`. -/
theorem readOld_inv_cells {i : SwIn} {L : Nat} {ds : List Nat} {pl : Array (Nat × Nat)}
    {B : TreeBook} {left : List Col} {y : Array E}
    (hpl : placesOf i = some pl) (hS : staticOk i L = true)
    (h : readOld i (Positions.ofDraws L ds) = .ok (B, left, y)) :
    ∃ ws : Nat → List (List UInt64),
      (∀ t ∈ treesOf pl, (ws t).length = (listOfT ds).length ∧
        ∀ v ∈ ws t, v.length = widthAt i.book t) ∧
      i.opened = colsOf i.firstTree i.book (listOfT ds) ws (treesOf pl) ++ left ∧
      B = bookOf i L ∧ rowsSymbols i.old (openedOf i pl ws) (listOfT ds).length = some y := by
  obtain ⟨-, hB', -⟩ := static_parts hpl hS
  obtain ⟨places, cols, opened, R⟩ := VerifiableInference.Desc.First.K2.readOld_inv h
  have hp : places = pl := by
    have := R.hPlaces
    rw [show (singleRowsOracles i.old).mapM (fun o => i.book.place[o]?) = placesOf i from rfl,
      hpl] at this
    exact (Option.some.inj this).symm
  subst hp
  have hsize : (Positions.ofDraws L ds).all.size = (listOfT ds).length := by
    simp [Positions.ofDraws]
  have hall : (Positions.ofDraws L ds).all.toList = listOfT ds := by simp [Positions.ofDraws]
  have hO := R.hOpen
  obtain ⟨ws, hw, hc, hr⟩ := open_fold_inv (S := i.st) (ft := i.firstTree)
    (pos := Positions.ofDraws L ds) (B0 := i.book) (treesOf places) i.book (bookOf i L) i.opened #[]
    (B, left, cols) (nodup_treesOf places) hB' hO
  simp only [Prod.mk.injEq] at hr
  obtain ⟨hB, -, hcols⟩ := hr
  have hw' : ∀ t ∈ treesOf places, (ws t).length = (listOfT ds).length ∧
      ∀ v ∈ ws t, v.length = widthAt i.book t := by
    intro t ht; rw [← hsize]; exact hw t ht
  refine ⟨ws, hw', by rw [← hall]; exact hc, hB, ?_⟩
  have hsym := R.hSymbols
  rw [hcols, Array.empty_append, symbols_mapM ws hpl hS (fun t ht => (hw' t ht).1)] at hsym
  · have ho : opened = openedOf i places ws := by
      have := hsym; simp at this; exact this.symm
    rw [← ho, ← hsize]; exact R.hLayout

theorem zip_map_same {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map fun x => (f x, g x)
  | [] => rfl
  | x :: l => by simp [zip_map_same f g l]

/-- **`readOld` from slots** (the form the cells have): the list gadget (`PosList`) gives `c` slots
whose values `av k` are `listOfT ds`; tree `t`'s column at slot `k` has the words `w t k`, at the
position `av k`, with the tree's key. -/
theorem readOld_of_slots {i : SwIn} {L : Nat} {ds : List Nat} {pl : Array (Nat × Nat)} {c : Nat}
    (av : Nat → Nat) (w : Nat → Nat → List UInt64) (left : List Col) (y : Array E)
    (hc : (List.range c).map av = listOfT ds)
    (hpl : placesOf i = some pl) (hS : staticOk i L = true)
    (hw : ∀ t ∈ treesOf pl, ∀ k, k < c → (w t k).length = widthAt i.book t)
    (ho : i.opened = (treesOf pl).flatMap (fun t =>
      (List.range c).map fun k => (keyAt i.firstTree i.book t, av k, w t k)) ++ left)
    (hy : rowsSymbols i.old (openedOf i pl fun t => (List.range c).map (w t)) c = some y) :
    readOld i (Positions.ofDraws L ds) = .ok (bookOf i L, left, y) := by
  have hlen : (listOfT ds).length = c := by rw [← hc, List.length_map, List.length_range]
  refine readOld_eq (fun t => (List.range c).map (w t)) left y hpl hS (fun t ht => ?_) ?_
    (by rw [hlen]; exact hy)
  · refine ⟨by rw [List.length_map, List.length_range, hlen], fun v hv => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
    exact hw t ht k (List.mem_range.1 hk)
  · rw [ho, colsOf, ← hc]
    congr 1
    apply List.flatMap_congr
    intro t _
    rw [colsAt, zip_map_same, List.map_map]
    rfl

end FlashVerify.Lane.Enc.ReadOld

/-! ## 4. The positions' list gadget (`PosList`): each position once, increasing

`readOld` opens the trees at `pos.all = listOfT draws` (sorted, each once), so the gadget checks a
list of `m` slot cells `a` with use flags `u` against the `m` draw cells `d`: a prefix of `c` slots
is used, the rest repeat the last; used slots increase (`a_k < a_{k+1}`: `a_{k+1} − a_k − 1` has 32
bits); every draw is a slot and every slot a draw (product chains `∏ (x − v_l) = 0`, `m` cells
each). Then the used slots are `listOfT` of the draws (`spec_of_facts`, by upstream `eq_of_incr`).
Cost: `32 m + 33 (m − 1) + 2 m²` cells (m = 219: about 110k). -/

namespace FlashVerify.Lane.Enc.ReadOld.PosList
open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)

/-! ### Membership: a product chain -/

/-- One step of a product chain: `acc · (x − a)`. -/
structure StepIn (F : Type) where
  acc : F
  x : F
  a : F
deriving ProvableStruct

def stepMain (i : Var StepIn (F P)) : Circuit (F P) (Expression (F P)) := do
  let p : Expression (F P) ← witness (Witgen.FExpr.expr (i.acc * (i.x - i.a)) : field (Witgen.FExpr (F P)))
  assertZero (p - i.acc * (i.x - i.a))
  return p

instance stepElaborated : ElaboratedCircuit (F P) StepIn field stepMain := by elaborate_circuit

def stepSpec (i : StepIn (F P)) (p : F P) : Prop := p = i.acc * (i.x - i.a)

theorem step_soundness : Soundness (F P) (Input := StepIn) (Output := field) stepMain (fun _ => True) stepSpec := by
  circuit_proof_start [stepMain]
  exact sub_eq_zero.mp h_holds

theorem step_completeness : Completeness (F P) (Input := StepIn) (Output := field) stepMain (fun _ => True) := by
  circuit_proof_start [stepMain]
  rw [h_env]; ring

def Step : FormalCircuit (F P) StepIn field where
  main := stepMain
  Spec := stepSpec
  soundness := step_soundness
  completeness := step_completeness

structure MemIn (m : ℕ) (F : Type) where
  x : F
  v : Vector F m
deriving ProvableStruct

def memMain (m : ℕ) (i : Var (MemIn m) (F P)) : Circuit (F P) Unit := do
  let p ← Circuit.foldl i.v (1 : Expression (F P)) fun acc a => Step ⟨acc, i.x, a⟩
  assertZero p

instance memElaborated (m : ℕ) : ElaboratedCircuit (F P) (MemIn m) unit (memMain m) := by
  elaborate_circuit

/-- The chain's values are the prefix products; the last is zero only at a member. -/
theorem chain_mem {m : ℕ} (hm : 0 < m) (x : F P) (v : ℕ → F P) (p : ℕ → F P)
    (h0 : p 0 = 1 * (x - v 0)) (hs : ∀ k, k + 1 < m → p (k + 1) = p k * (x - v (k + 1)))
    (hz : p (m - 1) = 0) : ∃ k, k < m ∧ x = v k := by
  have hp : ∀ k, k < m → p k = ∏ l ∈ Finset.range (k + 1), (x - v l) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; simp
    | succ k ih =>
      intro hk
      rw [hs k hk, ih (by omega)]
      exact (Finset.prod_range_succ _ (k + 1)).symm
  rw [hp (m - 1) (by omega)] at hz
  obtain ⟨l, hl, h⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨l, by simp at hl; omega, sub_eq_zero.1 h⟩

/-! ### The list's math -/

theorem val_lt_of {a b : F P} (ha : a.val < 2 ^ 32) (hd : (b - a - 1).val < 2 ^ 32) :
    a.val < b.val := by
  have e : b = ((a.val + 1 + (b - a - 1).val : ℕ) : F P) := by
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]; ring
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

theorem val_sub_lt {a b : F P} (hab : a.val < b.val) (hb : b.val ≤ 2 ^ 32) :
    (b - a - 1).val < 2 ^ 32 := by
  have e : b - a - 1 = ((b.val - a.val - 1 : ℕ) : F P) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp [ZMod.natCast_val, ZMod.cast_id']
  have hP := P_eq
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- What the list's cells must say: `c` slots used (a prefix), the rest repeat the last, and the
used slots are the draws each once, increasing (`listOfT`). -/
def ListSpec (m : ℕ) (d a u : ℕ → F P) : Prop :=
  ∃ c, 0 < c ∧ c ≤ m ∧ (∀ k, k < m → u k = if k < c then 1 else 0) ∧
    (∀ k, k < m → c ≤ k → a k = a (c - 1)) ∧
    (List.range c).map (fun k => (a k).val) = OnBytes.listOfT ((List.range m).map fun j => (d j).val)

/-- The facts the constraints give. -/
structure Facts (m : ℕ) (d a u : ℕ → F P) : Prop where
  hb : ∀ k, k < m → u k * (u k - 1) = 0
  h0 : u 0 = 1
  hpre : ∀ k, k + 1 < m → u (k + 1) * (1 - u k) = 0
  hpad : ∀ k, k + 1 < m → (1 - u (k + 1)) * (a (k + 1) - a k) = 0
  ha : ∀ k, k < m → (a k).val < 2 ^ 32
  hlt : ∀ k, k + 1 < m → (u (k + 1) * (a (k + 1) - a k - 1)).val < 2 ^ 32
  hM1 : ∀ j, j < m → ∃ k, k < m ∧ d j = a k
  hM2 : ∀ k, k < m → ∃ j, j < m ∧ a k = d j

theorem mem_listOfT {m : ℕ} {d : ℕ → F P} {z : ℕ} :
    z ∈ OnBytes.listOfT ((List.range m).map fun j => (d j).val) ↔ ∃ j, j < m ∧ (d j).val = z := by
  rw [OnBytes.listOfT_eq, Fmt.listOf_mem]
  simp [List.mem_map, List.mem_range]

theorem incr_listOfT (l : List ℕ) : (OnBytes.listOfT l).Pairwise (· < ·) := by
  rw [OnBytes.listOfT_eq]; exact Fmt.listOf_incr l

/-- **Soundness math**: the constraints' facts give `ListSpec`. -/
theorem spec_of_facts {m : ℕ} (hm : 0 < m) {d a u : ℕ → F P} (f : Facts m d a u) :
    ListSpec m d a u := by
  classical
  have hbool : ∀ k, k < m → u k = 0 ∨ u k = 1 := by
    intro k hk
    rcases mul_eq_zero.1 (f.hb k hk) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  let c : ℕ := if h : ∃ k, k < m ∧ u k = 0 then Nat.find h else m
  have hcm : c ≤ m := by
    by_cases h : ∃ k, k < m ∧ u k = 0
    · have hc : c = Nat.find h := dif_pos h
      rw [hc]; exact le_of_lt (Nat.find_spec h).1
    · have hc : c = m := dif_neg h
      rw [hc]
  have hcu : ∀ k, k < c → u k = 1 := by
    intro k hk
    by_cases h : ∃ k, k < m ∧ u k = 0
    · have hc : c = Nat.find h := dif_pos h
      rw [hc] at hk
      have hmin := Nat.find_min h hk
      have hkm : k < m := lt_trans hk (Nat.find_spec h).1
      rcases hbool k hkm with h' | h'
      · exact absurd ⟨hkm, h'⟩ hmin
      · exact h'
    · have hc : c = m := dif_neg h
      rw [hc] at hk
      rcases hbool k hk with h' | h'
      · exact absurd ⟨k, hk, h'⟩ h
      · exact h'
  have hcz : ∀ k, c ≤ k → k < m → u k = 0 := by
    by_cases h : ∃ k, k < m ∧ u k = 0
    · have hc : c = Nat.find h := dif_pos h
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; rw [hc]; exact (Nat.find_spec h).2
      | succ k hk ih =>
        intro hk1
        have e := f.hpre k hk1
        rw [ih (by omega), sub_zero, mul_one] at e
        exact e
    · have hc : c = m := dif_neg h
      intro k hk hkm; omega
  have hc0 : 0 < c := by
    by_contra h
    have := hcz 0 (by omega) hm
    rw [f.h0] at this
    exact one_ne_zero this
  have hpadk : ∀ k, c - 1 ≤ k → k < m → a k = a (c - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hk1
      have e := f.hpad k hk1
      rw [hcz (k + 1) (by omega) hk1, sub_zero, one_mul] at e
      rw [sub_eq_zero.1 e, ih (by omega)]
  have hstep : ∀ k, k + 1 < c → (a k).val < (a (k + 1)).val := by
    intro k hk
    have e := f.hlt k (by omega)
    rw [hcu (k + 1) hk, one_mul] at e
    exact val_lt_of (f.ha k (by omega)) e
  have hmono : ∀ i j, i < j → j < c → (a i).val < (a j).val := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; exact hstep i hj
    | succ j hj ih => intro hj1; exact lt_trans (ih (by omega)) (hstep j hj1)
  refine ⟨c, hc0, hcm, fun k hk => ?_, fun k hk hck => hpadk k (by omega) hk, ?_⟩
  · by_cases h : k < c
    · rw [if_pos h, hcu k h]
    · rw [if_neg h, hcz k (by omega) hk]
  · apply OnBytes.eq_of_incr _ _ _ (incr_listOfT _)
    · intro z
      rw [mem_listOfT]
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨j, hj, e⟩ := f.hM2 k (by omega)
        exact ⟨j, hj, by rw [e]⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨k, hk, e⟩ := f.hM1 j hj
        by_cases hkc : k < c
        · exact ⟨k, hkc, by rw [e]⟩
        · exact ⟨c - 1, by omega, by rw [e, hpadk k (by omega) hk]⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp_of_mem fun ha hb hab =>
        hmono _ _ hab (List.mem_range.1 hb)

/-- **Completeness math**: `ListSpec` (with draws below `2^32`) gives the constraints' facts. -/
theorem facts_of_spec {m : ℕ} {d a u : ℕ → F P} (hd : ∀ j, j < m → (d j).val < 2 ^ 32)
    (h : ListSpec m d a u) : Facts m d a u := by
  obtain ⟨c, hc0, hcm, hu, hpad, hl⟩ := h
  have hA : ∀ k, k < c → ∃ j, j < m ∧ (d j).val = (a k).val := by
    intro k hk
    have : (a k).val ∈ (List.range c).map (fun k => (a k).val) :=
      List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
    rw [hl, mem_listOfT] at this
    exact this
  have hAll : ∀ k, k < m → ∃ j, j < m ∧ a k = d j := by
    intro k hk
    have : ∃ k', k' < c ∧ a k = a k' := by
      by_cases hkc : k < c
      · exact ⟨k, hkc, rfl⟩
      · exact ⟨c - 1, by omega, hpad k hk (by omega)⟩
    obtain ⟨k', hk', e⟩ := this
    obtain ⟨j, hj, e'⟩ := hA k' hk'
    exact ⟨j, hj, by rw [e]; exact (ZMod.val_injective _ e').symm⟩
  have hinc := incr_listOfT ((List.range m).map fun j => (d j).val)
  rw [← hl] at hinc
  have hstep : ∀ k, k + 1 < c → (a k).val < (a (k + 1)).val := by
    intro k hk
    have := List.pairwise_iff_getElem.1 hinc k (k + 1) (by simp; omega) (by simp; omega)
      (by omega)
    simpa using this
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun j hj => ?_, hAll⟩
  · rw [hu k hk]; split <;> ring
  · rw [hu 0 (by omega), if_pos hc0]
  · rw [hu (k + 1) hk, hu k (by omega)]
    by_cases h1 : k + 1 < c
    · rw [if_pos h1, if_pos (by omega)]; ring
    · rw [if_neg h1]; ring
  · rw [hu (k + 1) hk]
    by_cases h1 : k + 1 < c
    · rw [if_pos h1]; ring
    · rw [if_neg h1, hpad (k + 1) hk (by omega)]
      by_cases h2 : c ≤ k
      · rw [hpad k (by omega) h2]; ring
      · rw [show k = c - 1 by omega]; ring
  · obtain ⟨j, hj, e⟩ := hAll k hk
    rw [e]; exact hd j hj
  · rw [hu (k + 1) hk]
    by_cases h1 : k + 1 < c
    · rw [if_pos h1, one_mul]
      obtain ⟨j, hj, e⟩ := hAll (k + 1) hk
      have hb : (a (k + 1)).val < 2 ^ 32 := by rw [e]; exact hd j hj
      exact val_sub_lt (hstep k h1) (le_of_lt hb)
    · rw [if_neg h1, zero_mul, ZMod.val_zero]; norm_num
  · have : (d j).val ∈ (List.range c).map (fun k => (a k).val) := by
      rw [hl, mem_listOfT]; exact ⟨j, hj, rfl⟩
    obtain ⟨k, hk, e⟩ := List.mem_map.1 this
    exact ⟨k, by simp at hk; omega, (ZMod.val_injective _ e).symm⟩

/-- An honest list exists for any draws. -/
theorem spec_exists {m : ℕ} (hm : 0 < m) (d : ℕ → F P) :
    ∃ a u : ℕ → F P, ListSpec m d a u := by
  let L := OnBytes.listOfT ((List.range m).map fun j => (d j).val)
  have hnd : L.Nodup := (incr_listOfT _).imp (fun h => Nat.ne_of_lt h)
  have hsub : L ⊆ (List.range m).map fun j => (d j).val := fun z hz => by
    rw [mem_listOfT] at hz
    obtain ⟨j, hj, rfl⟩ := hz
    exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
  have hlen : L.length ≤ m := by
    have := (hnd.subperm hsub).length_le
    simpa using this
  have hpos : 0 < L.length := by
    have : (d 0).val ∈ L := by rw [mem_listOfT]; exact ⟨0, hm, rfl⟩
    exact List.length_pos_of_mem this
  let c := L.length
  refine ⟨fun k => ((L.getD (min k (c - 1)) 0 : ℕ) : F P), fun k => if k < c then 1 else 0,
    c, hpos, hlen, fun k _ => rfl, fun k _ hk => ?_, ?_⟩
  · simp only [show min k (c - 1) = c - 1 by omega, show min (c - 1) (c - 1) = c - 1 by omega]
  · have hv : ∀ z ∈ L, z < P := by
      intro z hz
      rw [mem_listOfT] at hz
      obtain ⟨j, -, rfl⟩ := hz
      exact ZMod.val_lt _
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]; rfl
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hn : n < c := by simpa using h1
      rw [show min n (c - 1) = n by omega, List.getD_eq_getElem _ _ hn,
        ZMod.val_natCast_of_lt (hv _ (List.getElem_mem hn))]

theorem mem_soundness (m : ℕ) [NeZero m] :
    GeneralFormalCircuit.Soundness (Input := MemIn m) (Output := unit) (F P) (memMain m)
      (fun _ _ => True) (fun i _ _ => ∃ k : Fin m, i.x = i.v[k]) := by
  circuit_proof_start [memMain, Step, stepSpec]
  obtain ⟨hx, hv⟩ := h_input
  obtain ⟨⟨h_init, h_succ⟩, h_fin⟩ := h_holds
  have hve : ∀ k (hk : k < m), Expression.eval env input_var_v[k] = input_v[k] := by
    intro k hk; rw [← hv, Vector.getElem_map]
  have h0 : env.get (i₀ + 0 * 1) = 1 * (input_x - (if h : 0 < m then input_v[0] else 0)) := by
    rw [dif_pos (NeZero.pos m)]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.cast_one, one_mul]
    rw [h_init, hve 0 (NeZero.pos m)]
  have hs : ∀ k, k + 1 < m → env.get (i₀ + (k + 1) * 1) =
      env.get (i₀ + k * 1) * (input_x - (if h : k + 1 < m then input_v[k + 1] else 0)) := by
    intro k hk
    rw [dif_pos hk, h_succ k hk, hve (k + 1) hk]
  obtain ⟨k, hk, e⟩ := chain_mem (NeZero.pos m) input_x
    (fun k => if h : k < m then input_v[k] else 0) (fun k => env.get (i₀ + k * 1)) h0 hs h_fin
  exact ⟨⟨k, hk⟩, by simpa [hk] using e⟩

/-- The chain ends at zero where `x` is a member. -/
theorem chain_zero {m : ℕ} (hm : 0 < m) (x : F P) (v : ℕ → F P) (p : ℕ → F P)
    (h0 : p 0 = 1 * (x - v 0)) (hs : ∀ k, k + 1 < m → p (k + 1) = p k * (x - v (k + 1)))
    (hx : ∃ k, k < m ∧ x = v k) : p (m - 1) = 0 := by
  have hp : ∀ k, k < m → p k = ∏ l ∈ Finset.range (k + 1), (x - v l) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; simp
    | succ k ih =>
      intro hk
      rw [hs k hk, ih (by omega)]
      exact (Finset.prod_range_succ _ (k + 1)).symm
  obtain ⟨k, hk, e⟩ := hx
  rw [hp (m - 1) (by omega)]
  exact Finset.prod_eq_zero (i := k) (Finset.mem_range.2 (by omega)) (by rw [e, sub_self])

theorem mem_completeness (m : ℕ) [NeZero m] :
    GeneralFormalCircuit.Completeness (Input := MemIn m) (Output := unit) (F P) (memMain m)
      (fun i _ _ => ∃ k : Fin m, i.x = i.v[k]) (fun i _ _ => ∃ k : Fin m, i.x = i.v[k]) := by
  circuit_proof_start [memMain, Step, stepSpec]
  obtain ⟨hx, hv⟩ := h_input
  obtain ⟨h_init, h_succ⟩ := h_env
  have hve : ∀ k (hk : k < m), Expression.eval env.toEnvironment input_var_v[k] = input_v[k] := by
    intro k hk; rw [← hv, Vector.getElem_map]
  refine ⟨?_, h_assumptions⟩
  obtain ⟨k, hk⟩ := h_assumptions
  refine chain_zero (NeZero.pos m) input_x (fun k => if h : k < m then input_v[k] else 0)
    (fun k => env.get (i₀ + k * 1)) ?_ ?_ ⟨k.val, k.isLt, by simp [hk]⟩
  · show env.get (i₀ + 0 * 1) = 1 * (input_x - (if h : 0 < m then input_v[0] else 0))
    rw [dif_pos (NeZero.pos m)]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.cast_one, one_mul]
    rw [h_init, hve 0 (NeZero.pos m)]
  · intro k hk
    show env.get (i₀ + (k + 1) * 1) =
      env.get (i₀ + k * 1) * (input_x - (if h : k + 1 < m then input_v[k + 1] else 0))
    rw [dif_pos hk, h_succ k hk, hve (k + 1) hk]

/-- **`x` is one of the `m` cells `v`** (`m` cells: the prefix products of `x − v_k`). -/
def Mem (m : ℕ) [NeZero m] : GeneralFormalCircuit (F P) (MemIn m) unit where
  main := memMain m
  elaborated := memElaborated m
  Assumptions _ _ := True
  Spec i _ _ := ∃ k : Fin m, i.x = i.v[k]
  ProverAssumptions i _ _ := ∃ k : Fin m, i.x = i.v[k]
  ProverSpec i _ _ := ∃ k : Fin m, i.x = i.v[k]
  soundness := mem_soundness m
  completeness := mem_completeness m

/-! ### The circuit -/

/-- One slot: the flag is a bit, the slot's value has 32 bits. -/
structure SlotIn (F : Type) where
  u : F
  a : F
deriving ProvableStruct

def slotMain (x : Var SlotIn (F P)) : Circuit (F P) Unit := do
  assertZero (x.u * (x.u - 1))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) x.a

instance slotElaborated : ElaboratedCircuit (F P) SlotIn unit slotMain := by elaborate_circuit

/-- Two neighbouring slots: a used slot follows a used one; an unused slot repeats the one before;
a used slot is above the one before (`δ = a₁ − a₀ − 1` has 32 bits). -/
structure AdjIn (F : Type) where
  u0 : F
  u1 : F
  a0 : F
  a1 : F
deriving ProvableStruct

def adjMain (x : Var AdjIn (F P)) : Circuit (F P) Unit := do
  assertZero (x.u1 * (1 - x.u0))
  assertZero ((1 - x.u1) * (x.a1 - x.a0))
  let δ : Expression (F P) ←
    witness (Witgen.FExpr.expr (x.u1 * (x.a1 - x.a0 - 1)) : field (Witgen.FExpr (F P)))
  Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) δ
  assertZero (x.u1 * (x.a1 - x.a0 - 1) - δ)

instance adjElaborated : ElaboratedCircuit (F P) AdjIn unit adjMain := by elaborate_circuit

theorem slot_soundness :
    GeneralFormalCircuit.Soundness (Input := SlotIn) (Output := unit) (F P) slotMain
      (fun _ _ => True) (fun x _ _ => x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32) := by
  circuit_proof_start [slotMain, Gadgets.ToBits.rangeCheck]
  exact h_holds

theorem slot_completeness :
    GeneralFormalCircuit.Completeness (Input := SlotIn) (Output := unit) (F P) slotMain
      (fun x _ _ => x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32)
      (fun x _ _ => x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32) := by
  circuit_proof_start [slotMain, Gadgets.ToBits.rangeCheck]
  simp_all

def Slot : GeneralFormalCircuit (F P) SlotIn unit where
  main := slotMain
  elaborated := slotElaborated
  Assumptions _ _ := True
  Spec x _ _ := x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32
  ProverAssumptions x _ _ := x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32
  ProverSpec x _ _ := x.u * (x.u - 1) = 0 ∧ x.a.val < 2 ^ 32
  soundness := slot_soundness
  completeness := slot_completeness

def AdjSpec (x : AdjIn (F P)) : Prop :=
  x.u1 * (1 - x.u0) = 0 ∧ (1 - x.u1) * (x.a1 - x.a0) = 0 ∧ (x.u1 * (x.a1 - x.a0 - 1)).val < 2 ^ 32

theorem adj_soundness :
    GeneralFormalCircuit.Soundness (Input := AdjIn) (Output := unit) (F P) adjMain
      (fun _ _ => True) (fun x _ _ => AdjSpec x) := by
  circuit_proof_start [adjMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨h1, h2, h3, h4⟩ := h_holds
  refine ⟨h1, h2, ?_⟩
  rw [sub_eq_zero.1 h4]; exact h3

theorem adj_completeness :
    GeneralFormalCircuit.Completeness (Input := AdjIn) (Output := unit) (F P) adjMain
      (fun x _ _ => AdjSpec x) (fun x _ _ => AdjSpec x) := by
  circuit_proof_start [adjMain, Gadgets.ToBits.rangeCheck]
  obtain ⟨h1, h2, h3⟩ := h_assumptions
  rw [h_env]
  exact ⟨⟨h1, h2, h3, sub_self _⟩, h1, h2, h3⟩

def Adj : GeneralFormalCircuit (F P) AdjIn unit where
  main := adjMain
  elaborated := adjElaborated
  Assumptions _ _ := True
  Spec x _ _ := AdjSpec x
  ProverAssumptions x _ _ := AdjSpec x
  ProverSpec x _ _ := AdjSpec x
  soundness := adj_soundness
  completeness := adj_completeness

/-- The cells: the `m` draws, the list's `m` slots and their flags. -/
structure ListIn (m : ℕ) (F : Type) where
  d : Vector F m
  a : Vector F m
  u : Vector F m
deriving ProvableStruct

instance : Inhabited (Var SlotIn (F P)) := ⟨⟨0, 0⟩⟩
instance : Inhabited (Var AdjIn (F P)) := ⟨⟨0, 0, 0, 0⟩⟩

def listMain (m : ℕ) [NeZero m] (x : Var (ListIn m) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun k : Fin m => (⟨x.u[k], x.a[k]⟩ : Var SlotIn (F P))) fun s => Slot s
  assertZero (x.u[0]'(NeZero.pos m) - 1)
  Circuit.forEach (Vector.ofFn fun k : Fin (m - 1) =>
    (⟨x.u[k.val]'(by omega), x.u[k.val + 1]'(by omega), x.a[k.val]'(by omega),
      x.a[k.val + 1]'(by omega)⟩ : Var AdjIn (F P))) fun s => Adj s
  Circuit.forEach x.d fun z => Mem m ⟨z, x.a⟩
  Circuit.forEach x.a fun z => Mem m ⟨z, x.d⟩

instance listElaborated (m : ℕ) [NeZero m] :
    ElaboratedCircuit (F P) (ListIn m) unit (listMain m) := by
  elaborate_circuit

/-- A vector of cells as a function (0 past the end). -/
def fn {m : ℕ} (v : Vector (F P) m) (k : ℕ) : F P := if h : k < m then v[k] else 0

theorem list_soundness (m : ℕ) [NeZero m] :
    GeneralFormalCircuit.Soundness (Input := ListIn m) (Output := unit) (F P) (listMain m)
      (fun _ _ => True) (fun x _ _ => ListSpec m (fn x.d) (fn x.a) (fn x.u)) := by
  circuit_proof_start [listMain, Slot, Adj, Mem, AdjSpec]
  obtain ⟨hD, hA, hU⟩ := h_input
  have eD : ∀ k (hk : k < m), Expression.eval env input_var_d[k] = fn input_d k := by
    intro k hk; rw [fn, dif_pos hk, ← hD, Vector.getElem_map]
  have eA : ∀ k (hk : k < m), Expression.eval env input_var_a[k] = fn input_a k := by
    intro k hk; rw [fn, dif_pos hk, ← hA, Vector.getElem_map]
  have eU : ∀ k (hk : k < m), Expression.eval env input_var_u[k] = fn input_u k := by
    intro k hk; rw [fn, dif_pos hk, ← hU, Vector.getElem_map]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
  apply spec_of_facts (NeZero.pos m)
  refine ⟨fun k hk => ?_, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun j hj => ?_, fun k hk => ?_⟩
  · have := (h1 ⟨k, hk⟩).1; dsimp only at this; rwa [eU k hk] at this
  · have := h2; rw [eU 0 (NeZero.pos m)] at this; exact sub_eq_zero.1 this
  · have := (h3 ⟨k, by omega⟩).1; dsimp only at this
    rwa [eU (k + 1) hk, eU k (by omega)] at this
  · have := (h3 ⟨k, by omega⟩).2.1; dsimp only at this
    rwa [eU (k + 1) hk, eA (k + 1) hk, eA k (by omega)] at this
  · have := (h1 ⟨k, hk⟩).2; dsimp only at this; rwa [eA k hk] at this
  · have := (h3 ⟨k, by omega⟩).2.2; dsimp only at this
    rwa [eU (k + 1) hk, eA (k + 1) hk, eA k (by omega)] at this
  · obtain ⟨k, hk⟩ := h4 ⟨j, hj⟩
    dsimp only at hk
    refine ⟨k.val, k.isLt, ?_⟩
    rw [← eD j hj, hk, fn, dif_pos k.isLt]
  · obtain ⟨j, hj⟩ := h5 ⟨k, hk⟩
    dsimp only at hj
    refine ⟨j.val, j.isLt, ?_⟩
    rw [← eA k hk, hj, fn, dif_pos j.isLt]

theorem list_completeness (m : ℕ) [NeZero m] :
    GeneralFormalCircuit.Completeness (Input := ListIn m) (Output := unit) (F P) (listMain m)
      (fun x _ _ => ListSpec m (fn x.d) (fn x.a) (fn x.u) ∧ ∀ j : Fin m, x.d[j].val < 2 ^ 32)
      (fun x _ _ => ListSpec m (fn x.d) (fn x.a) (fn x.u)) := by
  circuit_proof_start [listMain, Slot, Adj, Mem, AdjSpec]
  obtain ⟨hD, hA, hU⟩ := h_input
  obtain ⟨hS, hr⟩ := h_assumptions
  have eD : ∀ k (hk : k < m), Expression.eval env.toEnvironment input_var_d[k] = fn input_d k := by
    intro k hk; rw [fn, dif_pos hk, ← hD, Vector.getElem_map]
  have eA : ∀ k (hk : k < m), Expression.eval env.toEnvironment input_var_a[k] = fn input_a k := by
    intro k hk; rw [fn, dif_pos hk, ← hA, Vector.getElem_map]
  have eU : ∀ k (hk : k < m), Expression.eval env.toEnvironment input_var_u[k] = fn input_u k := by
    intro k hk; rw [fn, dif_pos hk, ← hU, Vector.getElem_map]
  have f := facts_of_spec (fun j hj => by rw [fn, dif_pos hj]; exact hr ⟨j, hj⟩) hS
  refine ⟨⟨fun i => ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, hS⟩
  · rw [eU i i.isLt, eA i i.isLt]; exact ⟨f.hb i i.isLt, f.ha i i.isLt⟩
  · rw [eU 0 (NeZero.pos m), f.h0, sub_self]
  · have hi : i.val + 1 < m := by omega
    rw [eU (i.val + 1) hi, eU i.val (by omega), eA (i.val + 1) hi, eA i.val (by omega)]
    exact ⟨f.hpre i hi, f.hpad i hi, f.hlt i hi⟩
  · obtain ⟨k, hk, e⟩ := f.hM1 i i.isLt
    refine ⟨⟨k, hk⟩, (eD i i.isLt).trans (e.trans ?_)⟩
    show fn input_a k = input_a[k]
    rw [fn, dif_pos hk]
  · obtain ⟨j, hj, e⟩ := f.hM2 i i.isLt
    refine ⟨⟨j, hj⟩, (eA i i.isLt).trans (e.trans ?_)⟩
    show fn input_d j = input_d[j]
    rw [fn, dif_pos hj]

/-- **The positions' list gadget** (`m ≥ 1` draws `d`, slots `a`, flags `u`). Sound for any cells
(`ListSpec`: the used slots are `listOfT` of the draws); complete for cells meeting the spec with
draws below `2^32` (`spec_exists`: such slot cells exist for any draws). -/
def circuit (m : ℕ) [NeZero m] : GeneralFormalCircuit (F P) (ListIn m) unit where
  main := listMain m
  elaborated := listElaborated m
  Assumptions _ _ := True
  Spec x _ _ := ListSpec m (fn x.d) (fn x.a) (fn x.u)
  ProverAssumptions x _ _ := ListSpec m (fn x.d) (fn x.a) (fn x.u) ∧ ∀ j : Fin m, x.d[j].val < 2 ^ 32
  ProverSpec x _ _ := ListSpec m (fn x.d) (fn x.a) (fn x.u)
  soundness := list_soundness m
  completeness := list_completeness m

/-- The draws as SW-1 lists them (`Positions.drawsOf`: `List.ofFn` of the cells' values) are the
list the spec reads. -/
theorem ofFn_eq {m : ℕ} (v : Vector (F P) m) :
    List.ofFn (fun j : Fin m => v[j].val) = (List.range m).map fun j => (fn v j).val := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    have hn : n < m := by simpa using h1
    simp [fn, hn]

end FlashVerify.Lane.Enc.ReadOld.PosList
