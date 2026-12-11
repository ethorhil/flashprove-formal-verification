import OnBytes.Prover.Print.Bytes
import Johnson.PV.EntryInOf

/-!
# Step 4.4: a writer for the parsed leaf file, and its round trip

Upstream writes key and proof carriers and the seeds' file (`OnBytes.Prover.Print.wrFile`,
`wrSeeds`, with `read_wrFile`, `readSeeds_wrSeeds`), but has no writer for the parsed leaf file
(`leaf-k.parsed.bin`, magic `FPENTC01`) that `PV.EntryInOf.rdLeaf` reads
(Johnson/PV/EntryInOf.lean:93). This file adds it, in the frame of the format's own readers
(`Fmt.Undoes`, Fmt/Rules1Laws.lean:146):

* `wrLeaf L`: the magic, then the nine fields in the reader's order; a tree's chain number, which
  the reader drops, is written as 0.
* `LeafOk L`: what the reader takes (numbers and lengths below 2^64, digests of 32 bytes, round
  items of the three kinds the leaf reader knows: root, element, answer).
* **`rdLeaf_wrLeaf`**: `LeafOk L → rdLeaf (wrLeaf L) = some L`.
-/

namespace FlashVerify.Witness

open _root_.Fmt (Rd Undoes ItemValue u64 u64n text list cat pair rdWord rdPair rdDigest rdText
  rdList)
open OnBytes.Prover.Print (At at_whole size_u64n)
open PV.EntryInOf

/-! ## The frame -/

theorem undoes_map {α β : Type} {r : Rd α} {sp : α → ByteArray} {ok : α → Prop}
    (h : Undoes r sp ok) (f : α → β) (g : β → α) (okB : β → Prop) (hg : ∀ y, okB y → ok (g y))
    (hfg : ∀ y, okB y → f (g y) = y) : Undoes (rdMap f r) (fun y => sp (g y)) okB := by
  intro y hy pre post
  unfold rdMap
  rw [h (g y) (hg y hy) pre post]
  simp [hfg y hy]

theorem undoes_mono {α : Type} {r : Rd α} {sp : α → ByteArray} {ok ok' : α → Prop}
    (h : Undoes r sp ok) (hm : ∀ x, ok' x → ok x) : Undoes r sp ok' :=
  fun x hx pre post => h x (hm x hx) pre post

/-- A digest, with the spelling written as a lambda (so sizes read `d.size`, not `(id d).size`). -/
theorem undoes_digest' : Undoes rdDigest (fun d => d) fun d => d.size = 32 := _root_.Fmt.undoes_digest

theorem undoes_nat : Undoes rdNat u64n fun n => n < 2 ^ 64 := by
  have h := undoes_map _root_.Fmt.undoes_word UInt64.toNat UInt64.ofNat (fun n => n < 2 ^ 64)
    (fun _ _ => trivial) (fun n hn => by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn)
  exact h

/-! ## The small parts -/

/-- Three words. -/
def wrT3 (x : UInt64 × UInt64 × UInt64) : ByteArray := pair u64 (pair u64 u64) x

theorem undoes_t3 : Undoes rdT3 wrT3 fun _ => True :=
  undoes_mono (_root_.Fmt.undoes_pair _root_.Fmt.undoes_word
    (_root_.Fmt.undoes_pair _root_.Fmt.undoes_word _root_.Fmt.undoes_word))
    fun _ _ => ⟨trivial, trivial, trivial⟩

theorem size_wrT3 (x : UInt64 × UInt64 × UInt64) : (wrT3 x).size = 24 := by
  simp only [wrT3, pair, ByteArray.size_append, _root_.Fmt.size_u64]

/-- An item of a leaf file's round: kind, then value. Kinds 1 and 2 (`f`, `word`) are refused by
the leaf reader; they are written as a bare kind word and are never `ItemOkL`. -/
def wrItemL : ItemValue → ByteArray
  | .root d => u64n 0 ++ d
  | .e x => u64n 3 ++ wrT3 x
  | .answer x => u64n 4 ++ wrT3 x
  | .f _ => u64n 1
  | .word _ => u64n 2

/-- What the leaf reader takes of an item. -/
def ItemOkL : ItemValue → Prop
  | .root d => d.size = 32
  | .e _ => True
  | .answer _ => True
  | .f _ => False
  | .word _ => False

theorem undoes_itemL : Undoes rdItem wrItemL ItemOkL := by
  intro x hx pre post
  cases x with
  | root d =>
    have hb : At (pre ++ wrItemL (.root d) ++ post) pre.size (u64n 0 ++ d) := ⟨pre, post, rfl, rfl⟩
    have h1 := OnBytes.Prover.Print.Undoes.at _root_.Fmt.undoes_word (x := UInt64.ofNat 0) trivial
      hb.head
    have h2 := OnBytes.Prover.Print.Undoes.at undoes_digest' (x := d) hx hb.tail
    simp only [rdItem, h1, rdMap]
    simp [wrItemL, _root_.Fmt.size_u64, size_u64n, ByteArray.size_append]
    simp only [wrItemL, size_u64n] at h2
    rw [h2, Nat.add_assoc]
  | e y =>
    have hb : At (pre ++ wrItemL (.e y) ++ post) pre.size (u64n 3 ++ wrT3 y) := ⟨pre, post, rfl, rfl⟩
    have h1 := OnBytes.Prover.Print.Undoes.at _root_.Fmt.undoes_word (x := UInt64.ofNat 3) trivial
      hb.head
    have h2 := OnBytes.Prover.Print.Undoes.at undoes_t3 (x := y) trivial hb.tail
    simp only [rdItem, h1, rdMap]
    simp [wrItemL, _root_.Fmt.size_u64, size_u64n, ByteArray.size_append]
    simp only [wrItemL, size_u64n] at h2
    rw [h2, Nat.add_assoc]
  | answer y =>
    have hb : At (pre ++ wrItemL (.answer y) ++ post) pre.size (u64n 4 ++ wrT3 y) :=
      ⟨pre, post, rfl, rfl⟩
    have h1 := OnBytes.Prover.Print.Undoes.at _root_.Fmt.undoes_word (x := UInt64.ofNat 4) trivial
      hb.head
    have h2 := OnBytes.Prover.Print.Undoes.at undoes_t3 (x := y) trivial hb.tail
    simp only [rdItem, h1, rdMap]
    simp [wrItemL, _root_.Fmt.size_u64, size_u64n, ByteArray.size_append]
    simp only [wrItemL, size_u64n] at h2
    rw [h2, Nat.add_assoc]
  | f _ => exact absurd hx id
  | word _ => exact absurd hx id

theorem one_le_wrItemL (x : ItemValue) : 1 ≤ (wrItemL x).size := by
  cases x <;> simp [wrItemL, ByteArray.size_append, size_u64n] <;> omega

/-- A row: leaf, column, salt, path. -/
def wrRowL (r : RowP) : ByteArray := u64n r.leaf ++ (list u64 r.col ++ (text r.salt ++ list (fun d => d) r.path))

/-- What the leaf reader takes of a row. -/
def RowOkL (r : RowP) : Prop :=
  r.leaf < 2 ^ 64 ∧ r.col.length < 2 ^ 64 ∧ r.salt.size < 2 ^ 64 ∧ r.path.length < 2 ^ 64 ∧
    ∀ d ∈ r.path, d.size = 32

theorem undoes_rowL : Undoes rdRow wrRowL RowOkL := by
  have hw : Undoes (rdList rdWord) (list u64) fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, True :=
    _root_.Fmt.undoes_list _root_.Fmt.undoes_word fun x _ => by rw [_root_.Fmt.size_u64]; omega
  have hd : Undoes (rdList rdDigest) (list fun d => d)
      fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, x.size = 32 :=
    _root_.Fmt.undoes_list undoes_digest' fun x hx => by rw [hx]; omega
  have h := undoes_map (_root_.Fmt.undoes_pair undoes_nat (_root_.Fmt.undoes_pair hw
      (_root_.Fmt.undoes_pair _root_.Fmt.undoes_text hd)))
    (fun x => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : RowP)) (fun r => (r.leaf, r.col, r.salt, r.path))
    RowOkL (fun r hr => ⟨hr.1, ⟨hr.2.1, fun _ _ => trivial⟩, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩)
    (fun r _ => rfl)
  exact h

theorem one_le_wrRowL (r : RowP) : 1 ≤ (wrRowL r).size := by
  simp [wrRowL, ByteArray.size_append, size_u64n]
  omega

/-- A tree's rows: tree, chain (written 0; the leaf reader drops it), rows. -/
def wrTreeL (t : ℕ × List RowP) : ByteArray := u64n t.1 ++ (u64n 0 ++ list wrRowL t.2)

def TreeOkL (t : ℕ × List RowP) : Prop := t.1 < 2 ^ 64 ∧ t.2.length < 2 ^ 64 ∧ ∀ r ∈ t.2, RowOkL r

theorem undoes_treeL : Undoes rdTree wrTreeL TreeOkL := by
  have hr : Undoes (rdList rdRow) (list wrRowL) fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, RowOkL x :=
    _root_.Fmt.undoes_list undoes_rowL fun x _ => one_le_wrRowL x
  have h := undoes_map (_root_.Fmt.undoes_pair undoes_nat (_root_.Fmt.undoes_pair undoes_nat hr))
    (fun x => (x.1, x.2.2)) (fun t => (t.1, 0, t.2)) TreeOkL
    (fun t ht => ⟨ht.1, by simp, ht.2.1, ht.2.2⟩) (fun t _ => rfl)
  exact h

theorem one_le_wrTreeL (t : ℕ × List RowP) : 1 ≤ (wrTreeL t).size := by
  simp [wrTreeL, ByteArray.size_append, size_u64n]
  omega

/-- A round of the leaf file's chain: its items, then its nonce. -/
def wrRoundL (r : List ItemValue × ℕ) : ByteArray := pair (list wrItemL) u64n r

def RoundOkL (r : List ItemValue × ℕ) : Prop :=
  (r.1.length < 2 ^ 64 ∧ ∀ x ∈ r.1, ItemOkL x) ∧ r.2 < 2 ^ 64

theorem undoes_roundL : Undoes (rdPair (rdList rdItem) rdNat) wrRoundL RoundOkL :=
  _root_.Fmt.undoes_pair (_root_.Fmt.undoes_list undoes_itemL fun x _ => one_le_wrItemL x) undoes_nat

theorem one_le_wrRoundL (r : List ItemValue × ℕ) : 1 ≤ (wrRoundL r).size := by
  simp [wrRoundL, pair, list, ByteArray.size_append, size_u64n]

/-! ## The whole leaf file -/

/-- **The parsed leaf file's bytes.** -/
def wrLeaf (L : LeafP) : ByteArray :=
  magicLeaf ++ (L.root0 ++ (list wrT3 L.answers0 ++ (L.root ++ (list wrT3 L.answers ++
    (L.run ++ (list wrRoundL L.rounds ++ (list wrTreeL L.trees ++
    (list wrRowL L.stored0 ++ list wrRowL L.stored1))))))))

/-- **What the leaf reader takes**, field by field. -/
structure LeafOk (L : LeafP) : Prop where
  root0 : L.root0.size = 32
  answers0 : L.answers0.length < 2 ^ 64
  root : L.root.size = 32
  answers : L.answers.length < 2 ^ 64
  run : L.run.size = 32
  roundsCount : L.rounds.length < 2 ^ 64
  rounds : ∀ r ∈ L.rounds, RoundOkL r
  treesCount : L.trees.length < 2 ^ 64
  trees : ∀ t ∈ L.trees, TreeOkL t
  stored0Count : L.stored0.length < 2 ^ 64
  stored0 : ∀ r ∈ L.stored0, RowOkL r
  stored1Count : L.stored1.length < 2 ^ 64
  stored1 : ∀ r ∈ L.stored1, RowOkL r

theorem size_magicLeaf : magicLeaf.size = 8 := by decide

theorem magic_extract (rest : ByteArray) : (magicLeaf ++ rest).extract 0 8 = magicLeaf := by
  have h := _root_.Fmt.extract_mid ByteArray.empty magicLeaf rest
  rw [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add, size_magicLeaf] at h
  exact h

/-- **The leaf reader gives back what was written.** -/
theorem rdLeaf_wrLeaf (L : LeafP) (hL : LeafOk L) : rdLeaf (wrLeaf L) = some L := by
  have ht3 : Undoes (rdList rdT3) (list wrT3) fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, True :=
    _root_.Fmt.undoes_list undoes_t3 fun x _ => by rw [size_wrT3]; omega
  have hrd : Undoes (rdList (rdPair (rdList rdItem) rdNat)) (list wrRoundL)
      fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, RoundOkL x :=
    _root_.Fmt.undoes_list undoes_roundL fun x _ => one_le_wrRoundL x
  have htr : Undoes (rdList rdTree) (list wrTreeL) fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, TreeOkL x :=
    _root_.Fmt.undoes_list undoes_treeL fun x _ => one_le_wrTreeL x
  have hrw : Undoes (rdList rdRow) (list wrRowL) fun l => l.length < 2 ^ 64 ∧ ∀ x ∈ l, RowOkL x :=
    _root_.Fmt.undoes_list undoes_rowL fun x _ => one_le_wrRowL x
  have t0 : At (wrLeaf L) 8 (L.root0 ++ (list wrT3 L.answers0 ++ (L.root ++ (list wrT3 L.answers ++
      (L.run ++ (list wrRoundL L.rounds ++ (list wrTreeL L.trees ++
      (list wrRowL L.stored0 ++ list wrRowL L.stored1)))))))) :=
    ⟨magicLeaf, ByteArray.empty, by rw [ByteArray.append_empty]; rfl, size_magicLeaf.symm⟩
  have t1 := t0.tail
  have t2 := t1.tail
  have t3 := t2.tail
  have t4 := t3.tail
  have t5 := t4.tail
  have t6 := t5.tail
  have t7 := t6.tail
  have t8 := t7.tail
  have h1 := OnBytes.Prover.Print.Undoes.at undoes_digest' hL.root0 t0.head
  have h2 := OnBytes.Prover.Print.Undoes.at ht3 (x := L.answers0) ⟨hL.answers0, fun _ _ => trivial⟩
    t1.head
  have h3 := OnBytes.Prover.Print.Undoes.at undoes_digest' hL.root t2.head
  have h4 := OnBytes.Prover.Print.Undoes.at ht3 (x := L.answers) ⟨hL.answers, fun _ _ => trivial⟩
    t3.head
  have h5 := OnBytes.Prover.Print.Undoes.at undoes_digest' hL.run t4.head
  have h6 := OnBytes.Prover.Print.Undoes.at hrd (x := L.rounds) ⟨hL.roundsCount, hL.rounds⟩ t5.head
  have h7 := OnBytes.Prover.Print.Undoes.at htr (x := L.trees) ⟨hL.treesCount, hL.trees⟩ t6.head
  have h8 := OnBytes.Prover.Print.Undoes.at hrw (x := L.stored0) ⟨hL.stored0Count, hL.stored0⟩
    t7.head
  have h9 := OnBytes.Prover.Print.Undoes.at hrw (x := L.stored1) ⟨hL.stored1Count, hL.stored1⟩
    t8
  have hend : 8 + L.root0.size + (list wrT3 L.answers0).size + L.root.size +
      (list wrT3 L.answers).size + L.run.size + (list wrRoundL L.rounds).size +
      (list wrTreeL L.trees).size + (list wrRowL L.stored0).size + (list wrRowL L.stored1).size =
      (wrLeaf L).size := by
    simp only [wrLeaf, ByteArray.size_append, size_magicLeaf]
    omega
  unfold rdLeaf
  have hm : (wrLeaf L).extract 0 8 = magicLeaf := magic_extract _
  rw [hm, if_pos (_root_.Fmt.bytes_beq_self _)]
  simp only [bind, Option.bind, h1, h2, h3, h4, h5, h6, h7, h8, h9, hend, beq_self_eq_true,
    if_true]

end FlashVerify.Witness
