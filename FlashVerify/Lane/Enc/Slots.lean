import FlashVerify.Lane.Enc.K1Plain
import FlashVerify.Contract.State

/-!
# K1-6: K1 reads no openings; the root slots it lays are the carry's

* **No openings.** `sendOwn`'s decide ignores the opened columns (`sendOwn_reads_no_openings`), and
  the seat at S hands it a record with none (`stateOf_opened`). The gadget leaves the record's
  `opened` as it found it (`spec_slots`).
* **Slots.** From the send gadget's spec (either `own`): the trees are laid (`treesMade = some lay`),
  the root counter grows by `lay.shapes.size`, the book's trees grow by as many, old trees keep their
  root source, and new tree `i` takes its root from the chain's own root `d.roots + i`
  (`spec_slots`). The sample loop touches neither book, roots nor opened (`sampleLoop_slots`).
* **Carry.** A chain row's carry appends the round's roots (`Contract/Chunking.lean` §3, step 1);
  the forest pull reads `carry.roots` at a tree's own root number (step 2;
  `Contract.forestChannel`). Where the carry holds as many roots as the record counts, the slot that
  new tree `i` names is the round's root `i` (`carry_reads_new_root`, `spec_carry`).
-/

namespace FlashVerify.Lane.Enc.Slots
open OnBytes OnBytes.Slice Desc.Plain
open FlashVerify.Lane.Enc.Send (Spec)

variable {L : Type}

/-! ## No openings -/

theorem sendOwn_reads_no_openings {Cl : Type} (P : VerifiableInference.Desc.K1.Par)
    (s : VerifiableInference.Desc.K1.Owing (DState (Array Nat))) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    (VerifiableInference.Desc.K1.sendOwn (Cl := Cl) P).decide s rs gs =
      (VerifiableInference.Desc.K1.sendOwn (Cl := Cl) P).decide s rs [] := rfl

theorem stateOf_opened (s : VerifiableInference.Desc.First.S) (l : L) :
    (VerifiableInference.Desc.K1.stateOf s l).opened = [] := rfl

/-! ## The tree slots -/

/-- The source of a tree's root. -/
def srcOf (t : Tree) : Fmt.Src := t.src

theorem treesSent_size (first : Nat) :
    ∀ (l : List TreeShape) (roots : Nat) (A : Array Tree),
      (treesSent first l roots A).size = A.size + l.length
  | [], _, _ => rfl
  | s :: l, roots, A => by
    simp only [treesSent, treesSent_size first l, Array.size_push, List.length_cons]; omega

theorem treesSent_old (first : Nat) :
    ∀ (l : List TreeShape) (roots : Nat) (A : Array Tree) (j : Nat), j < A.size →
      (treesSent first l roots A)[j]? = A[j]?
  | [], _, _, _, _ => rfl
  | s :: l, roots, A, j, hj => by
    simp only [treesSent]
    rw [treesSent_old first l _ _ j (by simp; omega)]
    simp [Array.getElem?_push, Nat.ne_of_lt hj, hj]

theorem treesSent_new (first : Nat) :
    ∀ (l : List TreeShape) (roots : Nat) (A : Array Tree) (i : Nat), i < l.length →
      ((treesSent first l roots A)[A.size + i]?).map srcOf = some (.own (roots + i))
  | [], _, _, _, h => by simp at h
  | s :: l, roots, A, 0, _ => by
    simp only [treesSent]
    rw [treesSent_old first l _ _ _ (by simp)]
    simp [srcOf]
  | s :: l, roots, A, i + 1, h => by
    simp only [treesSent]
    have := treesSent_new first l (roots + 1)
      (A.push { shape := s, number := first + roots, src := .own roots }) i (by simp at h; omega)
    simp only [Array.size_push] at this
    rw [show A.size + (i + 1) = A.size + 1 + i by omega, this,
      show roots + 1 + i = roots + (i + 1) by omega]

theorem modify_src (A : Array Tree) (k : Nat) (f : Tree → Tree) (hf : ∀ t, (f t).src = t.src)
    (j : Nat) : ((A.modify k f)[j]?).map srcOf = (A[j]?).map srcOf := by
  rw [Array.getElem?_modify]
  by_cases h : k = j
  · subst h; cases A[k]? <;> simp [srcOf, hf]
  · simp [h]

theorem partsLaid_size (sent : Array OracleNotice) (lay : TreeLay) (n0 base : Nat) (A : Array Tree) :
    (partsLaid sent lay n0 base A).size = A.size := by
  unfold partsLaid
  generalize List.range sent.size = l
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons]; rw [ih]; simp

theorem partsLaid_src (sent : Array OracleNotice) (lay : TreeLay) (n0 base : Nat) (A : Array Tree)
    (j : Nat) : ((partsLaid sent lay n0 base A)[j]?).map srcOf = (A[j]?).map srcOf := by
  unfold partsLaid
  generalize List.range sent.size = l
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]; rw [ih]; exact modify_src A _ _ (by intro t; rfl) j

/-! ## The sample loop keeps the slots -/

theorem admitP_slots (d d' : DState L) (o : Nat) (rows : Array Row)
    (h : VerifiableInference.Desc.Ground.admitP d o rows = some d') :
    d'.book = d.book ∧ d'.roots = d.roots ∧ d'.opened = d.opened := by
  unfold VerifiableInference.Desc.Ground.admitP at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, pl, -, h⟩ := h
    cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem sampleLoop_slots (p : GPar) (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) (d d' : DState L) (left : List E),
      sampleLoop groundG p codes seeds l ys d = some (d', left) →
        d'.book = d.book ∧ d'.roots = d.roots ∧ d'.opened = d.opened
  | [], ys, d, d', left, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | (o, s) :: l, ys, d, d', left, h => by
    rw [sampleLoop] at h
    split at h
    · cases h
    · rename_i rows ys' _
      split at h
      · cases h
      · rename_i d1 had
        obtain ⟨b1, r1, o1⟩ := sampleLoop_slots p codes seeds l ys' d1 d' left h
        obtain ⟨b2, r2, o2⟩ := admitP_slots d d1 o rows had
        exact ⟨b1.trans b2, r1.trans r2, o1.trans o2⟩

/-! ## The slots one sending lays -/

/-- **The slots of one sending.** -/
theorem spec_slots (p : GPar) (own : Bool) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (out : Array Nat × List E × List E × Nat × DState L)
    (hs : Spec groundG p own d sent r₁ r₂ out) :
    ∃ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay ∧
      out.2.2.2.2.roots = d.roots + lay.shapes.size ∧
      out.2.2.2.2.opened = d.opened ∧
      out.2.2.2.2.book.trees.size = d.book.trees.size + lay.shapes.size ∧
      (∀ j, j < d.book.trees.size →
        (out.2.2.2.2.book.trees[j]?).map srcOf = (d.book.trees[j]?).map srcOf) ∧
      (∀ i, i < lay.shapes.size →
        (out.2.2.2.2.book.trees[d.book.trees.size + i]?).map srcOf = some (.own (d.roots + i))) := by
  obtain ⟨b, r, o⟩ := sampleLoop_slots _ _ _ _ _ _ _ _ hs.loop
  have hr := hs.recv
  have ho := hs.out_eq
  generalize hd₁ : hs.d₁ = d₁ at hr b r o
  generalize hd₂ : hs.d₂ = d₂ at b r o ho
  rw [ho]
  simp only [groundG, VerifiableInference.Desc.Ground.recvP] at hr
  split at hr
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hr
    obtain ⟨lay, hlay, -, rfl⟩ := hr
    refine ⟨lay, hlay, r, o, ?_, ?_, ?_⟩
    · rw [b, partsLaid_size, treesSent_size, Array.length_toList]
    · intro j hj
      rw [b, partsLaid_src, treesSent_old _ _ _ _ _ hj]
    · intro i hi
      rw [b, partsLaid_src, treesSent_new _ _ _ _ _ (by simpa using hi)]
  · cases hr

/-! ## The carry reads the same slots -/

/-- Where the carry holds as many roots as the record counts, the carry with the round's roots
appended, read at own root `d.roots + i`, is the round's root `i`. -/
theorem carry_reads_new_root (old new : List ByteArray) (n i : Nat) (hn : old.length = n) :
    (old ++ new)[n + i]? = new[i]? := by
  subst hn; rw [List.getElem?_append_right (by omega)]; simp

/-- **K1's slots are the carry's.** After one sending, new tree `i`'s root source is `.own k` with
`k = d.roots + i`, and the carry (holding `d.roots` roots before, the round's roots appended) has
the round's root `i` at `k`: what the forest pull reads for that tree. -/
theorem spec_carry (p : GPar) (own : Bool) (d : DState L) (sent : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (out : Array Nat × List E × List E × Nat × DState L)
    (hs : Spec groundG p own d sent r₁ r₂ out) (c : FlashVerify.Contract.ChainCarry)
    (hc : c.roots.length = d.roots) (new : List ByteArray) :
    ∃ lay, VerifiableInference.Desc.Own.treesMade d.st.codes sent = some lay ∧
      ∀ i, i < lay.shapes.size → ∃ k,
        (out.2.2.2.2.book.trees[d.book.trees.size + i]?).map srcOf = some (.own k) ∧
        (c.roots ++ new)[k]? = new[i]? := by
  obtain ⟨lay, hlay, -, -, -, -, hnew⟩ := spec_slots p own d sent r₁ r₂ out hs
  exact ⟨lay, hlay, fun i hi => ⟨d.roots + i, hnew i hi, carry_reads_new_root _ _ _ _ hc⟩⟩

end FlashVerify.Lane.Enc.Slots
