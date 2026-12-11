import FlashVerify.Arm.StepRun
import FlashVerify.Lane.Head.MerkleGrid.Facts
import OnBytes.Maker.Page.LeafInputs
import FlashVerify.Contract.Statement

/-!
# The arm's binding lemmas (CompStark style)

Two openings that pass the arm's checks at one slot and one position open the same leaf. Each
lemma takes "no collision" as a **premise** (`¬ VertexCollision cfg`, `¬ Blake2bCollision`) and
returns a plain fact; the caller does one `by_cases` on the collision at the top
(docs/lane-notes/compstark-for-arm-ties.md, section 2).

1. `foldPath_bind`, `pathOK_bind`: one root, one depth, one position ⇒ one leaf digest, one path
   (induction on the path with `MerkleGrid.vtx_inj`, as CompStark's node-collision step).
2. `leaf_bind`: one leaf digest (same shape, start, position), equal widths and salt sizes ⇒ equal
   columns and salts (the label is then the same, so unequal bytes would be a `Blake2bCollision`;
   then upstream's `leafBytes_inj`).
3. `slot_bind`: two leaves that pass `slotOK` at one slot and one position, with equal widths, have
   equal columns, salts and paths.
4. `roots_getElem?_of_readRounds`: the carry's roots are append-only, so a root once sent is read
   the same in every later round (`readRounds_roots` with `List.getElem?_append_left`).

Note: `slotOK` does not check `l.column.length = p.sh.W`; the width sits in the leaf's label
(`leafPlace`), so leaves of different widths hash under different labels and an equal digest is no
`Blake2bCollision`. Hence `slot_bind`'s width premise.
-/

set_option autoImplicit false

namespace FlashVerify.Arm

open FlashVerify.Contract (ChainCarry OpenedLeaf Blake2bCollision)
open FlashVerify.Lane.Head.RoundChannel (readRounds rootsOf)
open FlashVerify.Lane.Head.MerkleGrid (foldPath VertexCollision vtx_inj nm_of_size size_vtx vhSized)

/-- **A fold binds its leaf and path.** Two folds under the vertex hash at `cfg`, from one
position, of 32-byte leaves along equally long paths of 32-byte digests, with one result: without
a vertex collision, the leaves and the paths are equal. -/
theorem foldPath_bind {cfg : ByteArray} (hnc : ¬ VertexCollision cfg) :
    ∀ (p₁ p₂ : List ByteArray) (j : ℕ) (x₁ x₂ : ByteArray),
    x₁.size = 32 → x₂.size = 32 → (∀ s ∈ p₁, s.size = 32) → (∀ s ∈ p₂, s.size = 32) →
    p₁.length = p₂.length →
    foldPath (Merkle.GridRowT.vhT cfg) j x₁ p₁ = foldPath (Merkle.GridRowT.vhT cfg) j x₂ p₂ →
    x₁ = x₂ ∧ p₁ = p₂
  | [], [], _, x₁, x₂, _, _, _, _, _, h => ⟨h, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, hl, _ => by simp at hl
  | s₁ :: p₁, s₂ :: p₂, j, x₁, x₂, h₁, h₂, hp₁, hp₂, hl, h => by
    simp only [foldPath] at h
    have hs₁ : s₁.size = 32 := hp₁ s₁ (by simp)
    have hs₂ : s₂.size = 32 := hp₂ s₂ (by simp)
    obtain ⟨hx, hp⟩ := foldPath_bind hnc p₁ p₂ (j / 2) _ _
      (by split <;> exact size_vtx (vhSized cfg) _ _)
      (by split <;> exact size_vtx (vhSized cfg) _ _)
      (fun s hs => hp₁ s (List.mem_cons_of_mem _ hs))
      (fun s hs => hp₂ s (List.mem_cons_of_mem _ hs))
      (by simpa using hl) h
    subst hp
    refine ⟨?_, ?_⟩ <;>
    · split at hx
      · obtain ⟨e1, e2⟩ := vtx_inj hnc hx
        rw [nm_of_size h₁, nm_of_size h₂] at e1
        rw [nm_of_size hs₁, nm_of_size hs₂] at e2
        first | exact e1 | rw [e2]
      · obtain ⟨e1, e2⟩ := vtx_inj hnc hx
        rw [nm_of_size hs₁, nm_of_size hs₂] at e1
        rw [nm_of_size h₁, nm_of_size h₂] at e2
        first | exact e2 | rw [e1]

/-- **`pathOK_bind`**: two path checks that pass at one root, depth and position have one leaf
digest and one path, without a vertex collision. -/
theorem pathOK_bind {cfg root : ByteArray} {d pos : ℕ} {lf₁ lf₂ : ByteArray}
    {p₁ p₂ : List ByteArray} (hnc : ¬ VertexCollision cfg)
    (h₁ : pathOKB cfg root d pos lf₁ p₁ = true) (h₂ : pathOKB cfg root d pos lf₂ p₂ = true) :
    lf₁ = lf₂ ∧ p₁ = p₂ := by
  obtain ⟨s₁, l₁, a₁, -, f₁⟩ := pathOKB_spec h₁
  obtain ⟨s₂, l₂, a₂, -, f₂⟩ := pathOKB_spec h₂
  exact foldPath_bind hnc p₁ p₂ pos lf₁ lf₂ s₁ s₂ a₁ a₂ (l₁.trans l₂.symm) (f₁.trans f₂.symm)

/-- **`leaf_bind`**: one leaf digest (same shape, start and position), equal widths and salt sizes:
without a BLAKE2b collision, the columns and the salts are equal. Equal widths and salt sizes give
one label (`leafPlace`), so unequal leaf bytes would be a `Blake2bCollision`. -/
theorem leaf_bind {sh : Fmt.Shape} {start : ByteArray} {x : ℕ} {c₁ c₂ : List UInt64}
    {s₁ s₂ : ByteArray} (hnc : ¬ Blake2bCollision) (hW : c₁.length = c₂.length)
    (hs : s₁.size = s₂.size)
    (h : Merkle.leafHash Fmt.formatHash sh start x (c₁, s₁) =
      Merkle.leafHash Fmt.formatHash sh start x (c₂, s₂)) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  unfold Merkle.leafHash at h
  simp only at h
  rw [hW, hs] at h
  have hb : Fmt.leafBytes c₁ s₁ = Fmt.leafBytes c₂ s₂ := by
    by_contra hne
    exact hnc ⟨_, _, _, _, _, _, hne, h⟩
  exact OnBytes.Maker.Page.leafBytes_inj c₁ c₂ s₁ s₂ hW hs hb

/-- **`slot_bind`**: two leaves that pass `slotOK` at one slot and one position, with equal widths,
have equal columns, salts and paths, without a vertex or BLAKE2b collision. -/
theorem slot_bind {X : BCtx} {p : Slot} {l₁ l₂ : OpenedLeaf} (hnv : ¬ VertexCollision X.cfg)
    (hnb : ¬ Blake2bCollision) (hpos : l₁.pos = l₂.pos)
    (hW : l₁.column.length = l₂.column.length)
    (h₁ : slotOK X p l₁ = true) (h₂ : slotOK X p l₂ = true) :
    l₁.column = l₂.column ∧ l₁.salt = l₂.salt ∧ l₁.path = l₂.path := by
  unfold slotOK at h₁ h₂
  cases hr : p.root with
  | none => rw [hr] at h₁; exact absurd h₁ (by simp)
  | some root =>
    rw [hr] at h₁ h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
    rw [hpos] at h₁
    obtain ⟨hlf, hpa⟩ := pathOK_bind hnv h₁.2 h₂.2
    obtain ⟨hc, hs⟩ := leaf_bind hnb hW (h₁.1.trans h₂.1.symm) hlf
    exact ⟨hc, hs, hpa⟩

/-- **A sent root stays put**: after the reader reads rounds, the roots sent before are read at the
same index (`readRounds_roots`: the carry's roots are append-only). -/
theorem roots_getElem?_of_readRounds {lab : ℕ} {c c' : ChainCarry} {ds : List Fmt.DeclaredRound}
    {ws : List (List Fmt.ItemValue × ℕ)} {vs : List Fmt.RoundView}
    (h : readRounds lab c ds ws = some (vs, c')) {n : ℕ} (hn : n < c.roots.length) :
    c'.roots[n]? = c.roots[n]? := by
  rw [readRounds_roots lab c c' ds ws vs h, List.getElem?_append_left hn]

/-- The same for the list that `slotPlan` grows: a root at an index below the old length is read
the same after more roots are appended. -/
theorem getElem?_roots_append {roots more : List ByteArray} {n : ℕ} (hn : n < roots.length) :
    (roots ++ more)[n]? = roots[n]? :=
  List.getElem?_append_left hn

end FlashVerify.Arm
