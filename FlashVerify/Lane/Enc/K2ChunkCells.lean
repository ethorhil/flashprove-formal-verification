import FlashVerify.Lane.Enc.K2ChunkSeq
import FlashVerify.Contract.BlobParts
import FlashVerify.Transcript.Draws

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 2: chunk A's cut cells and their relation

The cut cells between two positions of `K2ChunkSeq.seq` (contract 16.2: "the carried state is a
cursor and the partial sample rows", here the gathered columns as a log):
* `tag`: the stage (0 before the rounds, 1 between positions, 2 after the close);
* `rec`: the **record handle**, the hash of the record (and, once opened, its rounds) under a
  one-to-one byte form (`encS`, `encO`, parameters: the record's serializer is the carried-state
  layout's, not this lane's);
* `frH`: the **forest-roots handle** (K2-Cf), carried by every row;
* `log`: the **column log**, a hash chain over the positions' cells (`logOf`), each link the hash of
  the previous digest's 32 bytes (as cells) and the position's cells. The cursor is the log's length.

The hash is the swappable interface `H : CutHashI` (PLAN decision 12); `hH : H.InStatement` turns
its collisions into `HashCollision`. `rel` is the `StateRelR`; `logOf_inj` and `rel.unique` are the
glue.
-/

namespace FlashVerify.Lane.Enc.K2ChunkCells

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Contract.Ledger (cellListBytes cellListBytes_inj cellListBytes_size)
open FlashVerify.Lane.Enc.K2ChunkSeq (St)

/-- **Chunk A's cut cells**: stage, record handle, column log, forest-roots handle (97 cells).

`frH` (K2-Cf) is the handle of the old trees' roots the block's openings are checked against
(`H` of the `T` roots' 32 byte cells each). Every row of chunk A copies it; the position step
opens it (the roots as hint cells) and binds each opened column's leaf to those roots through
`forestChannelP` (`K2ChunkStep.step`, `K2ChunkLeaf`). In an opened state `Rel` asks `frH = fr s`, the
handle of the record's root cells (K2-Cr); the rounds row computes it from the record. -/
structure Cut (F : Type) where
  tag : F
  recH : Digest32 F
  logH : Digest32 F
  frH : Digest32 F
deriving ProvableStruct

-- `byteCells` (a digest's bytes as cells), `Binds`, `RecForm` now live in `Contract/BlobParts.lean`;
-- re-exported here so the names `K2ChunkCells.*` stay valid.
export FlashVerify.Contract.Ledger (byteCells byteCells_length byteCells_inj)
export FlashVerify.Contract (Binds binds_of_inj RecForm)

theorem p32 : 2 ^ 32 < P := FlashVerify.Transcript.Draws.fact32.out

variable (H : CutHashI)

/-- The column log over positions, newest first. -/
def logR : List (List (F P)) → ByteArray
  | [] => H.hash ByteArray.empty
  | c :: t => H.hash (cellListBytes (byteCells (logR t) ++ c))

/-- **The column log** of the positions read so far (oldest first). -/
def logOf (acc : List (List (F P))) : ByteArray := logR H acc.reverse

theorem logR_size (l : List (List (F P))) : (logR H l).size = 32 := by
  cases l <;> exact H.size _

theorem logOf_append (acc : List (List (F P))) (c : List (F P)) :
    logOf H (acc ++ [c]) = H.hash (cellListBytes (byteCells (logOf H acc) ++ c)) := by
  simp [logOf, logR]

theorem logR_inj : ∀ (a b : List (List (F P))), logR H a = logR H b → a = b ∨ H.Collision
  | [], [], _ => Or.inl rfl
  | [], c :: t, h => Or.inr (H.collide _ _ (fun he => by
      have := congrArg ByteArray.size he
      rw [cellListBytes_size, List.length_append, byteCells_length, logR_size] at this
      simp at this) h)
  | c :: t, [], h => Or.inr (H.collide _ _ (fun he => by
      have := congrArg ByteArray.size he
      rw [cellListBytes_size, List.length_append, byteCells_length, logR_size] at this
      simp at this) h)
  | c :: t, c' :: t', h => by
    by_cases he : cellListBytes (byteCells (logR H t) ++ c) = cellListBytes (byteCells (logR H t') ++ c')
    · have hl := cellListBytes_inj he
      have hlen : (byteCells (logR H t)).length = (byteCells (logR H t')).length := by
        rw [byteCells_length, byteCells_length, logR_size, logR_size]
      obtain ⟨h1, h2⟩ := List.append_inj hl hlen
      rcases logR_inj t t' (byteCells_inj h1) with ht | hc
      · exact Or.inl (by rw [ht, h2])
      · exact Or.inr hc
    · exact Or.inr (H.collide _ _ he h)

/-- **The log is one to one**, or the hash collides. -/
theorem logOf_inj {a b : List (List (F P))} (h : logOf H a = logOf H b) : a = b ∨ H.Collision := by
  rcases logR_inj H _ _ h with he | hc
  · exact Or.inl (List.reverse_injective he)
  · exact Or.inr hc

variable {S : Type} (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray)
  (fr : S → ByteArray)

/-- **The cut cells stand for a state of the split block.** In an opened state the forest-roots
handle `frH` is `fr s`, the handle of the record's forest roots (K2-Cr: the rounds row hashes the
record's root cells into it; on K2's record those cells are the opened trees' roots,
`K2RecordSplit`). -/
def Rel (x : Cut (F P)) : St S → Prop
  | .pre s => x.tag = 0 ∧ digestOf x.recH = H.hash (encS s)
  | .opened s rs acc => x.tag = 1 ∧ digestOf x.recH = H.hash (encO (s, rs)) ∧
      digestOf x.logH = logOf H acc ∧ digestOf x.frH = fr s
  | .post s => x.tag = 2 ∧ digestOf x.recH = H.hash (encS s)

theorem two_ne : (2 : F P) ≠ 0 ∧ (2 : F P) ≠ 1 ∧ (1 : F P) ≠ 0 := by
  have h2 : ((2 : ℕ) : F P).val = 2 := ZMod.val_cast_of_lt (by have := p32; omega)
  have h1 : ((1 : ℕ) : F P).val = 1 := ZMod.val_cast_of_lt (by have := p32; omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg ZMod.val h; simp only [ZMod.val_zero] at this
    rw [show (2 : F P) = ((2 : ℕ) : F P) by norm_num, h2] at this; omega
  · have := congrArg ZMod.val h
    rw [show (2 : F P) = ((2 : ℕ) : F P) by norm_num, show (1 : F P) = ((1 : ℕ) : F P) by norm_num,
      h2, h1] at this; omega
  · have := congrArg ZMod.val h; simp only [ZMod.val_zero] at this
    rw [show (1 : F P) = ((1 : ℕ) : F P) by norm_num, h1] at this; omega

variable {H encS encO fr}

theorem rel_unique (hH : H.InStatement) (hS : Binds H encS)
    (hO : Binds H encO) (x : Cut (F P)) (s s' : St S)
    (h : Rel H encS encO fr x s) (h' : Rel H encS encO fr x s') : s = s' ∨ HashCollision := by
  obtain ⟨t2, t21, t10⟩ := two_ne
  cases s with
  | pre a =>
    cases s' with
    | pre b =>
      rcases hS _ _ (h.2.symm.trans h'.2) with e | c
      · exact Or.inl (by rw [e])
      · exact Or.inr (hH c)
    | opened b rb acc' => exact absurd (h.1.symm.trans h'.1) (Ne.symm t10)
    | post b => exact absurd (h.1.symm.trans h'.1) (Ne.symm t2)
  | opened a ra acc =>
    cases s' with
    | pre b => exact absurd (h.1.symm.trans h'.1) t10
    | opened b rb acc' =>
      rcases hO _ _ (h.2.1.symm.trans h'.2.1) with e | c
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        rcases logOf_inj H (h.2.2.1.symm.trans h'.2.2.1) with e2 | c2
        · exact Or.inl (by rw [e2])
        · exact Or.inr (hH c2)
      · exact Or.inr (hH c)
    | post b => exact absurd (h.1.symm.trans h'.1) (Ne.symm t21)
  | post a =>
    cases s' with
    | pre b => exact absurd (h.1.symm.trans h'.1) t2
    | opened b rb acc' => exact absurd (h.1.symm.trans h'.1) t21
    | post b =>
      rcases hS _ _ (h.2.symm.trans h'.2) with e | c
      · exact Or.inl (by rw [e])
      · exact Or.inr (hH c)

variable (H encS encO fr)

/-- **Chunk A's state relation** on `Cut` (any binding record forms, any hash in the statement):
`unique` from the forms' binding (`eq_or_collision` per blob, inside the form) and the log. -/
def rel (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO) :
    StateRelR (St S) where
  Cells := Cut
  Rel := Rel H encS encO fr
  unique := rel_unique hH hS hO

end FlashVerify.Lane.Enc.K2ChunkCells
