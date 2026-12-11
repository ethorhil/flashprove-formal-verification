import FlashVerify.Arm.OpenContent
import FlashVerify.Arm.TreeLift
import FlashVerify.Arm.Checks

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties, W-HCHK-4a: a whole-file opening at a tree want is the arm's leaf

`forestsBX_whole` (TreeLift.lean) says every own check of h3's forests is made from the opening
`π.opens Q = some op` at the file's own position `Q` of the tree want `.tree n j`
(`ownPosOf … (.tree n j) = some Q`). Here:

* **Piece 1 (`openAt_of_opens`, `openAt_row`).** That whole-file opening is chain `i`'s stretch
  opening `opᵢ π q` (through the `OSym` casts of `opensL`/`opensR`: `op₁_of_opens`,
  `op₂_of_opens`, `op₃_of_opens`) at the stretch position `q` with `baseᵢ + treeAt q = n` and
  `leafAt q = j`; so on the witnesses' file (`tabsOf f trees`) `atTT` picked the row of a leaf `l`
  of tree **`n`** with `l.pos = j` (not just "some row of some tree"), with `op`'s salt and path
  `l`'s.
* **Piece 2 (`armLeaf_of_opens`, `slotOK_of_opens`, `checks_open_at`).** With the trees made from
  the arm's (want, leaf) pairs (`trees = treesOf T ps`), that leaf answers a tree want of tree `n`
  in `ps`; with `ps = wants.zip ls` it passes that want's slot (`slotOK_of_zip`), and where leaves
  sit at their wants' places (`hpos`) the want is exactly `.tree n j`.

Premises (marked at each theorem):
* `hπ : toBPrfW … (tabsOf f trees) … = some π` — **(b)**, the file equation (`pi_of_file`).
* `h : forestsBX … = some A` — **(b)**, h3's value: the forests of the file `π` (`forestsOfX_split`).
* `hW : Forall₂ (SlotTo X slotFor) wants plan` — **(c)** at the stored plan by `wants_slots` (from
  `RoundSlots`, the plan fact); a named hypothesis at an abstract plan.
* `hL : Forall₂ (slotOK X · · = true) plan ls` — **(a)**, the arm step's `opensOK` (`opensOK_spec`).
* `hpos` (only in the `_at` forms) — **(a)**, as View.lean marks it: each leaf sits at its want's
  place.
-/

namespace FlashVerify.Arm
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker OnBytes.Maker.Page
open OnBytes.Prover.Print (op₁ op₂ op₃)
open FlashVerify.Contract (OpenedLeaf)

namespace OpenAt

section
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-! ## Piece 1a: the whole-file opening is a stretch's opening (the `OSym` casts) -/

/-- **Chain 1.** The whole file's opening at `i₁ q` is chain 1's opening `op₁ π q`, its symbol read
back through `OSym.ofLeft`, same salt and path. -/
theorem op₁_of_opens (q : OPos (uLT C D.ds₁))
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₁ q)))
    (h : π.opens ((chainsOf C D tF tJ t3).i₁ q) = some op) :
    op₁ C D tF tJ t3 silent run π q =
      some ⟨OSym.ofLeft (s := (chainsOf C D tF tJ t3).c₁)
        (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃) (.inr q) op.sym,
        op.salt, op.path⟩ := by
  unfold OnBytes.Prover.Print.op₁
  rw [opensL_eq]
  have h' : π.opens (OPos.left (s := (chainsOf C D tF tJ t3).c₁)
      (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃) (.inr q)) = some op := h
  rw [h']
  rfl

/-- **Chain 2.** The whole file's opening at `i₂ q` is chain 2's opening `op₂ π q`. -/
theorem op₂_of_opens (q : OPos (uLT C D.ds₂))
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₂ q)))
    (h : π.opens ((chainsOf C D tF tJ t3).i₂ q) = some op) :
    op₂ C D tF tJ t3 silent run π q =
      some ⟨OSym.ofLeft (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q)
        (OSym.ofRight (s := (chainsOf C D tF tJ t3).c₁)
          (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
          (OPos.left (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))
          op.sym),
        op.salt, op.path⟩ := by
  unfold OnBytes.Prover.Print.op₂
  rw [opensL_eq, opensR_eq]
  have h' : π.opens (OPos.right (s := (chainsOf C D tF tJ t3).c₁)
      (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
      (OPos.left (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))) =
      some op := h
  rw [h']
  rfl

/-- **Chain 3.** The whole file's opening at `i₃ q` is chain 3's opening `op₃ π q`. -/
theorem op₃_of_opens (q : OPos (uLT C D.ds₃))
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh ((chainsOf C D tF tJ t3).i₃ q)))
    (h : π.opens ((chainsOf C D tF tJ t3).i₃ q) = some op) :
    op₃ C D tF tJ t3 silent run π q =
      some ⟨OSym.ofRight (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q)
        (OSym.ofRight (s := (chainsOf C D tF tJ t3).c₁)
          (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
          (OPos.right (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))
          op.sym),
        op.salt, op.path⟩ := by
  unfold OnBytes.Prover.Print.op₃
  rw [opensR_eq, opensR_eq]
  have h' : π.opens (OPos.right (s := (chainsOf C D tF tJ t3).c₁)
      (t := (chainsOf C D tF tJ t3).c₂ ++ (chainsOf C D tF tJ t3).c₃)
      (OPos.right (s := (chainsOf C D tF tJ t3).c₂) (t := (chainsOf C D tF tJ t3).c₃) (.inr q))) =
      some op := h
  rw [h']
  rfl

/-! ## Piece 1b: at the tree want's position, the row of tree `n`, leaf `j` -/

/-- **Where a whole-file own opening at the tree want `.tree n j` sits**: for one chain `i`, the
position is `iᵢ q` for a stretch position `q` with tree `baseᵢ + treeAt q = n` and leaf
`leafAt q = j`; the chain's opening `opᵢ π q = some op'` has `op`'s salt and path, and is the row
of a leaf of tree `n` at place `j` of `trees` (`OpenRow`). -/
def OpenAt (f : ℕ → ByteArray) (trees : List (ℕ × List OpenedLeaf)) (n j : ℕ)
    (Q : OPos (chainsOf C D tF tJ t3).sh) (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q)) :
    Prop :=
  (∃ q, Q = (chainsOf C D tF tJ t3).i₁ q ∧ n = treeAt C D.ds₁ q ∧ j = leafAt C D.ds₁ q ∧
    ∃ op' : Opening 256 (OSym (uLT C D.ds₁) q), op₁ C D tF tJ t3 silent run π q = some op' ∧
      op'.salt = op.salt ∧ op'.path = op.path ∧ OpenRow C D.ds₁ 0 f trees q op') ∨
  (∃ q, Q = (chainsOf C D tF tJ t3).i₂ q ∧ n = D.t₁ + treeAt C D.ds₂ q ∧ j = leafAt C D.ds₂ q ∧
    ∃ op' : Opening 256 (OSym (uLT C D.ds₂) q), op₂ C D tF tJ t3 silent run π q = some op' ∧
      op'.salt = op.salt ∧ op'.path = op.path ∧ OpenRow C D.ds₂ D.t₁ f trees q op') ∨
  (∃ q, Q = (chainsOf C D tF tJ t3).i₃ q ∧ n = D.t₁ + D.t₂ + treeAt C D.ds₃ q ∧
    j = leafAt C D.ds₃ q ∧
    ∃ op' : Opening 256 (OSym (uLT C D.ds₃) q), op₃ C D tF tJ t3 silent run π q = some op' ∧
      op'.salt = op.salt ∧ op'.path = op.path ∧ OpenRow C D.ds₃ (D.t₁ + D.t₂) f trees q op')

/-- **Piece 1: a whole-file opening at a tree want is that tree's row.** On the witnesses' file
(`hπ`, (b) the file equation), the opening `π.opens Q = some op` at the file's own position `Q` of
the tree want `.tree n j` (`hQ`, `ho`: the forest check's data, `forestsBX_whole`) is, for one chain,
the stretch opening at `q` with `baseᵢ + treeAt q = n`, `leafAt q = j`, and the row of a leaf of
tree `n` at place `j` (`OpenAt`). -/
theorem openAt_of_opens (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (trees : List (ℕ × List OpenedLeaf))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf f trees) ext salt path r = some π)
    (n j : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (hQ : ownPosOf C D tF tJ t3 (.tree n j) = some Q) (ho : π.opens Q = some op) :
    OpenAt C D tF tJ t3 silent run π f trees n j Q op := by
  obtain ⟨h₁, h₂, h₃⟩ := ops_tabsOf C D tF tJ t3 silent run pF pJ p3 f trees ext salt path r π hπ
  have hQ0 := hQ
  rw [ownPosOf_tree] at hQ
  split_ifs at hQ with c1 c2
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hQ
    obtain ⟨e1, e2⟩ := (ownPos₁ C D tF tJ t3 n j q).1 hQ0
    have e := op₁_of_opens C D tF tJ t3 silent run π q op ho
    exact Or.inl ⟨q, rfl, e1, e2, _, e, rfl, rfl, h₁ q _ e⟩
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hQ
    obtain ⟨e1, e2⟩ := (ownPos₂ C D tF tJ t3 n j q).1 hQ0
    have e := op₂_of_opens C D tF tJ t3 silent run π q op ho
    exact Or.inr (Or.inl ⟨q, rfl, e1, e2, _, e, rfl, rfl, h₂ q _ e⟩)
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 hQ
    obtain ⟨e1, e2⟩ := (ownPos₃ C D tF tJ t3 n j q).1 hQ0
    have e := op₃_of_opens C D tF tJ t3 silent run π q op ho
    exact Or.inr (Or.inr ⟨q, rfl, e1, e2, _, e, rfl, rfl, h₃ q _ e⟩)

end

/-- An `OpenRow` at a position with tree `base + treeAt q = n` and leaf `leafAt q = j` is a row of
tree `n` at place `j`. -/
theorem row_of_openRow (C : CK) (ds : List RDT) (base : ℕ) (f : ℕ → ByteArray)
    (trees : List (ℕ × List OpenedLeaf)) (q : OPos (uLT C ds))
    (op' : Opening 256 (OSym (uLT C ds) q)) (n j : ℕ) (s : Bits) (pa : List (Dig 256))
    (hr : OpenRow C ds base f trees q op') (hn : n = base + treeAt C ds q)
    (hj : j = leafAt C ds q) (hs : op'.salt = s) (hp : op'.path = pa) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = j ∧ s = leafSalt (f n) l.salt ∧
      pa = l.path.map bytesToDig := by
  obtain ⟨t, ht, h1, l, hl, h2, -, -, h3, h4⟩ := hr
  have e1 : t.1 = n := h1.trans hn.symm
  refine ⟨t, ht, e1, l, hl, h2.trans hj.symm, ?_, ?_⟩
  · rw [← hs, h3, e1]
  · rw [← hp, h4]

section
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **`OpenAt` names the row of tree `n`, place `j`**: a leaf `l` of tree `n` of `trees` with
`l.pos = j`, whose salt and path are the opening's. -/
theorem row_of_openAt (f : ℕ → ByteArray) (trees : List (ℕ × List OpenedLeaf)) (n j : ℕ)
    (Q : OPos (chainsOf C D tF tJ t3).sh) (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (h : OpenAt C D tF tJ t3 silent run π f trees n j Q op) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧
      op.path = l.path.map bytesToDig := by
  rcases h with ⟨q, -, hn, hj, op', -, hs, hp, hr⟩ | ⟨q, -, hn, hj, op', -, hs, hp, hr⟩ |
    ⟨q, -, hn, hj, op', -, hs, hp, hr⟩
  -- stretch 1's base is `0`, and `0 + treeAt …` is not syntactically `treeAt …`
  · exact row_of_openRow C D.ds₁ 0 f trees q op' n j _ _ hr (by simpa using hn) hj hs hp
  · exact row_of_openRow C D.ds₂ D.t₁ f trees q op' n j _ _ hr hn hj hs hp
  · exact row_of_openRow C D.ds₃ (D.t₁ + D.t₂) f trees q op' n j _ _ hr hn hj hs hp

/-- **Piece 1, the row form.** On the witnesses' file (`hπ`, (b)), the opening at the file's own
position of `.tree n j` is the row of a leaf `l` of tree **`n`** with **`l.pos = j`**: its salt
`leafSalt (f n) l.salt`, its path `l.path.map bytesToDig`. -/
theorem openAt_row (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (trees : List (ℕ × List OpenedLeaf))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf f trees) ext salt path r = some π)
    (n j : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (hQ : ownPosOf C D tF tJ t3 (.tree n j) = some Q) (ho : π.opens Q = some op) :
    ∃ t ∈ trees, t.1 = n ∧ ∃ l ∈ t.2, l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧
      op.path = l.path.map bytesToDig :=
  row_of_openAt C D tF tJ t3 silent run π f trees n j Q op
    (openAt_of_opens C D tF tJ t3 silent run π pF pJ p3 f trees ext salt path r hπ n j Q op hQ ho)

end

/-! ## Piece 2: that row is the arm's opened leaf -/

/-- A leaf of tree `n` of `treesOf T ps` answers a tree want of tree `n` in `ps`. -/
theorem want_of_treesOf (T : ℕ) (ps : List (Want × OpenedLeaf)) (t : ℕ × List OpenedLeaf)
    (n : ℕ) (l : OpenedLeaf) (ht : t ∈ FlashVerify.Arm.treesOf T ps) (hn : t.1 = n)
    (hl : l ∈ t.2) : ∃ x, (Want.tree n x, l) ∈ ps := by
  unfold FlashVerify.Arm.treesOf at ht
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
  subst hn
  exact mem_leavesAt.1 hl

section
variable (C : CK) (D : WholeD) (tF : FrontMsg (List OnBytes.E))
  (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray) {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **Piece 2, the leaf.** On the witnesses' file made from the arm's (want, leaf) pairs `ps`
(`hπ`, (b): the tables are `tabsOf f (treesOf T ps)`), the opening at the file's own position of
`.tree n j` is the row of an arm leaf `l` answering a tree want `.tree n x` of `ps`, with
`l.pos = j`, its salt and path. -/
theorem armLeaf_of_opens (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (T : ℕ) (ps : List (Want × OpenedLeaf))
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 (tabsOf f (FlashVerify.Arm.treesOf T ps)) ext
      salt path r = some π)
    (n j : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (hQ : ownPosOf C D tF tJ t3 (.tree n j) = some Q) (ho : π.opens Q = some op) :
    ∃ x l, (Want.tree n x, l) ∈ ps ∧ l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧
      op.path = l.path.map bytesToDig := by
  obtain ⟨t, ht, hn, l, hl, hj, hs, hp⟩ :=
    openAt_row C D tF tJ t3 silent run π pF pJ p3 f _ ext salt path r hπ n j Q op hQ ho
  obtain ⟨x, hx⟩ := want_of_treesOf T ps t n l ht hn hl
  exact ⟨x, l, hx, hj, hs, hp⟩

/-- **Piece 2, the slot.** With `ps = wants.zip ls`, the arm leaf of `armLeaf_of_opens` passes the
slot of its want `.tree n x` (`slotOK_of_zip`). `hW`: (c) at the stored plan by `wants_slots`; a
named hypothesis at an abstract plan. `hL`: (a) the arm step's `opensOK` (`opensOK_spec`). -/
theorem slotOK_of_opens (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (T : ℕ) (X : BCtx) (slotFor : Want → Slot)
    (wants : List Want) (plan : List Slot) (ls : List OpenedLeaf)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3
      (tabsOf f (FlashVerify.Arm.treesOf T (wants.zip ls))) ext salt path r = some π)
    (n j : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (hQ : ownPosOf C D tF tJ t3 (.tree n j) = some Q) (ho : π.opens Q = some op) :
    ∃ x l, (Want.tree n x, l) ∈ wants.zip ls ∧ slotOK X (slotFor (.tree n x)) l = true ∧
      l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧ op.path = l.path.map bytesToDig := by
  obtain ⟨x, l, hx, hj, hs, hp⟩ :=
    armLeaf_of_opens C D tF tJ t3 silent run π pF pJ p3 f T _ ext salt path r hπ n j Q op hQ ho
  exact ⟨x, l, hx, Checks.slotOK_of_zip hW hL _ hx, hj, hs, hp⟩

/-- **Piece 2 at the want `.tree n j` itself**: where every leaf sits at its want's place (`hpos`,
(a) as View.lean marks it), the arm leaf answers exactly `.tree n j` and passes its slot. -/
theorem slotOK_of_opens_at (pF : FrontMsg (List OnBytes.E))
    (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (T : ℕ) (X : BCtx) (slotFor : Want → Slot)
    (wants : List Want) (plan : List Slot) (ls : List OpenedLeaf)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (hpos : ∀ j x l, (Want.tree j x, l) ∈ wants.zip ls → l.pos = x)
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3
      (tabsOf f (FlashVerify.Arm.treesOf T (wants.zip ls))) ext salt path r = some π)
    (n j : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
    (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q))
    (hQ : ownPosOf C D tF tJ t3 (.tree n j) = some Q) (ho : π.opens Q = some op) :
    ∃ l, (Want.tree n j, l) ∈ wants.zip ls ∧ slotOK X (slotFor (.tree n j)) l = true ∧
      l.pos = j ∧ op.salt = leafSalt (f n) l.salt ∧ op.path = l.path.map bytesToDig := by
  obtain ⟨x, l, hx, hok, hj, hs, hp⟩ :=
    slotOK_of_opens C D tF tJ t3 silent run π pF pJ p3 f T X slotFor wants plan ls hW hL ext salt
      path r hπ n j Q op hQ ho
  have e : x = j := (hpos n x l hx).symm.trans hj
  subst e
  exact ⟨l, hx, hok, hj, hs, hp⟩

end

/-! ## Both pieces at h3's own checks -/

section Checks
variable {K : ℕ} (C : CK) (chal : ∀ e k, (Fin K → Dig 256) → C.Ch e k) (D : WholeD)
  (tF : FrontMsg (List OnBytes.E)) (tJ : JoinMsg (List OnBytes.E) ByteArray) (t3 : ByteArray)
  {Xi : Type}
  (silent : Xi → FrontMsg (List OnBytes.E) → JoinMsg (List OnBytes.E) ByteArray → ByteArray → Bool)
  (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **Every own check of h3's forests, at the arm's leaf.** For the forests `forestsBX` builds from
the witnesses' file `π` (`h`, (b) h3's value; `hπ`, (b) the file equation, tables from the arm's
pairs `wants.zip ls`): every check `e` has tree number `0`, and for a file tree number `n` it is
made from the opening `op` at the file's own position `Q` of `.tree n e.2.j`, which sits as
`OpenAt` says (chain, stretch position, `OSym` cast); and an arm leaf `l` answering a want
`.tree n x` of the zip passes that want's slot, with `l.pos = e.2.j`, the check's path `l`'s path
and its leaf salt `l`'s. `hW`: (c) at the stored plan by `wants_slots`; a named hypothesis at an
abstract plan. `hL`: (a) `opensOK`. -/
theorem checks_open_at {I X' : Type} {L : BatchProtocolWithLeafBody I X'}
    (emb : (p : OPos (chainsOf C D tF tJ t3).sh) → OSym (chainsOf C D tF tJ t3).sh p → Body L)
    (rts : RootsOfChain 256 (chainsOf C D tF tJ t3).sh) (rd : Leaves) (A : List (Forest 256 L))
    (h : forestsBX (chainsOf C D tF tJ t3).sh (lessWhole C K chal D tF tJ t3) emb rts π.opens rd =
      some A)
    (pF : FrontMsg (List OnBytes.E)) (pJ : JoinMsg (List OnBytes.E) ByteArray)
    (p3 : ByteArray) (f : ℕ → ByteArray) (T : ℕ) (X : BCtx) (slotFor : Want → Slot)
    (wants : List Want) (plan : List Slot) (ls : List OpenedLeaf)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (ext : (oneExternalString (2 ^ D.a) SgX).Pos → Option (Opening 256 SgX)) (salt : ByteArray)
    (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3
      (tabsOf f (FlashVerify.Arm.treesOf T (wants.zip ls))) ext salt path r = some π) :
    ∀ F ∈ A, ∀ e ∈ F.cs, e.1 = 0 ∧ ∃ (n : ℕ) (Q : OPos (chainsOf C D tF tJ t3).sh)
      (op : Opening 256 (OSym (chainsOf C D tF tJ t3).sh Q)),
      ownPosOf C D tF tJ t3 (.tree n e.2.j) = some Q ∧ π.opens Q = some op ∧
        e.2.inp = ⟨emb Q op.sym, op.salt⟩ ∧ e.2.root = F.treeRoot 0 ∧ e.2.depth = F.depth ∧
        OpenAt C D tF tJ t3 silent run π f (FlashVerify.Arm.treesOf T (wants.zip ls)) n e.2.j Q op ∧
        ∃ x l, (Want.tree n x, l) ∈ wants.zip ls ∧ slotOK X (slotFor (.tree n x)) l = true ∧
          l.pos = e.2.j ∧ e.2.path = l.path.map bytesToDig ∧
          e.2.inp.salt = leafSalt (f n) l.salt := by
  intro F hF e he
  obtain ⟨h0, n, Q, op, hQ, ho, hpa, hin, hrt, hd⟩ :=
    TreeLift.forestsBX_whole C chal D tF tJ t3 emb rts π.opens rd A h F hF e he
  obtain ⟨x, l, hx, hok, hj, hs, hp⟩ :=
    slotOK_of_opens C D tF tJ t3 silent run π pF pJ p3 f T X slotFor wants plan ls hW hL ext salt
      path r hπ n e.2.j Q op hQ ho
  refine ⟨h0, n, Q, op, hQ, ho, hin, hrt, hd,
    openAt_of_opens C D tF tJ t3 silent run π pF pJ p3 f _ ext salt path r hπ n e.2.j Q op hQ ho,
    x, l, hx, hok, hj, hpa.trans hp, ?_⟩
  rw [hin]
  exact hs

end Checks

end OpenAt

end FlashVerify.Arm
