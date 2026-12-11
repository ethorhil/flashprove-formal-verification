import FlashVerify.Contract.Ledger
import Fmt.Rules1Laws

/-!
# Step 4.3: the canonical byte form of carried cells (Ledger `StateBytesFor`)

`Ledger.stateBytesCanon R x` writes every cell of `x` (in `toElements` order) as its `ZMod.val`
in 8 little-endian bytes (`Fmt.u64n`). This file proves the two facts the composition needs, for
**every** `StateRel` (any cell type, any size):

* `stateBytesCanon_size`: `8 × size` bytes;
* `stateBytesCanon_inj`: injective (each value is below `P < 2^64`, the 8-byte spelling is
  one-to-one, fixed-width concatenation is one-to-one, `toElements` is one-to-one);

and so **`stateBytesFor R : Ledger.StateBytesFor R (8 * size R.Cells)`**, the Ledger's [4.3] entry,
inhabited for every carried-cell type the layout may choose.
-/

namespace FlashVerify.Compose

open FlashVerify.Contract FlashVerify.Contract.Ledger

/-- The format's spelling of a word is one to one (as upstream's `OnBytes.Tie.IdKey.u64_inj`). -/
theorem u64_inj {x y : UInt64} (h : Fmt.u64 x = Fmt.u64 y) : x = y := by
  have hx := Fmt.undoes_word x trivial ByteArray.empty ByteArray.empty
  have hy := Fmt.undoes_word y trivial ByteArray.empty ByteArray.empty
  rw [h, hy] at hx
  exact (congrArg (·.1) (Option.some.inj hx)).symm

theorem u64n_inj {x y : ℕ} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : Fmt.u64n x = Fmt.u64n y) :
    x = y := by
  have e := congrArg UInt64.toNat (u64_inj h)
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at e
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
  exact e

theorem size_u64n (x : ℕ) : (Fmt.u64n x).size = 8 := rfl

theorem foldl_append_acc (acc : ByteArray) : ∀ l : List ByteArray,
    l.foldl (· ++ ·) acc = acc ++ l.foldl (· ++ ·) ByteArray.empty
  | [] => by simp
  | b :: l => by
    simp only [List.foldl_cons]
    rw [foldl_append_acc (acc ++ b) l, foldl_append_acc (ByteArray.empty ++ b) l,
      ByteArray.empty_append, ByteArray.append_assoc]

theorem cat_cons (a : ByteArray) (l : List ByteArray) : Fmt.cat (a :: l) = a ++ Fmt.cat l := by
  unfold Fmt.cat
  rw [List.foldl_cons, foldl_append_acc, ByteArray.empty_append]

theorem cat_nil : Fmt.cat [] = ByteArray.empty := rfl

/-- The spelled words of a list, one after another, have 8 bytes per word. -/
theorem size_cat_u64n : ∀ l : List ℕ, (Fmt.cat (l.map Fmt.u64n)).size = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, cat_cons, ByteArray.size_append, size_u64n, size_cat_u64n l,
      List.length_cons]
    ring

theorem append_cancel8 {a b x y : ByteArray} (ha : a.size = 8) (hb : b.size = 8)
    (h : a ++ x = b ++ y) : a = b ∧ x = y := by
  have hd := congrArg (fun z => z.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at hd
  have hl : a.data.toList.length = b.data.toList.length := by
    simp only [Array.length_toList]
    exact ha.trans hb.symm
  obtain ⟨h1, h2⟩ := List.append_inj hd hl
  exact ⟨ByteArray.ext (Array.ext' h1), ByteArray.ext (Array.ext' h2)⟩

/-- **Fixed-width spelling is one to one** on words below `2^64`. -/
theorem cat_u64n_inj : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
    (∀ x ∈ l₁, x < 2 ^ 64) → (∀ x ∈ l₂, x < 2 ^ 64) →
    Fmt.cat (l₁.map Fmt.u64n) = Fmt.cat (l₂.map Fmt.u64n) → l₁ = l₂
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l₁, b :: l₂, hl, h1, h2, h => by
    rw [List.map_cons, List.map_cons, cat_cons, cat_cons] at h
    obtain ⟨hab, hrest⟩ := append_cancel8 (size_u64n a) (size_u64n b) h
    have ha := u64n_inj (h1 a (by simp)) (h2 b (by simp)) hab
    subst ha
    rw [cat_u64n_inj l₁ l₂ (by simpa using hl) (fun x hx => h1 x (by simp [hx]))
      (fun x hx => h2 x (by simp [hx])) hrest]

theorem P_lt : P < 2 ^ 64 := by
  show Code.pGold < 2 ^ 64
  rw [Code.pGold_eq]; norm_num

theorem map_val_u64n (l : List (F P)) :
    l.map (fun c => Fmt.u64n c.val) = (l.map ZMod.val).map Fmt.u64n := by
  rw [List.map_map]; rfl

variable {S : Type} (R : StateRel S)

theorem stateBytesCanon_size (x : R.Cells (F P)) :
    (stateBytesCanon R x).size = 8 * ProvableType.size R.Cells := by
  unfold stateBytesCanon
  rw [map_val_u64n, size_cat_u64n]
  simp

theorem stateBytesCanon_inj : Function.Injective (stateBytesCanon R) := by
  intro x y h
  unfold stateBytesCanon at h
  rw [map_val_u64n, map_val_u64n] at h
  have hv := cat_u64n_inj _ _ (by simp)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) P_lt)
    (fun v hv => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv
      exact lt_trans (ZMod.val_lt c) P_lt) h
  have he : (ProvableType.toElements x).toList = (ProvableType.toElements y).toList :=
    List.map_injective_iff.2 (ZMod.val_injective P) hv
  have hx : ProvableType.toElements x = ProvableType.toElements y := Vector.toList_inj.1 he
  have := congrArg ProvableType.fromElements hx
  simpa [ProvableType.fromElements_toElements] using this

/-- **The Ledger's `StateBytesFor`, inhabited for every carried-cell type**: the canonical bytes,
`8 × size` of them, injective. -/
def stateBytesFor : StateBytesFor R (8 * ProvableType.size R.Cells) where
  enc := stateBytesCanon R
  size := stateBytesCanon_size R
  inj := stateBytesCanon_inj R
  canon := fun _ => rfl

end FlashVerify.Compose
