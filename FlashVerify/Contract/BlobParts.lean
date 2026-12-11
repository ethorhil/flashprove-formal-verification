import FlashVerify.Contract.Blob

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Contract 16.6 item 1, addendum: a record blob whose cells hold blob handles (K2-Cs, 9 Nov 2026)

`Ledger.BlobFor` asks for a one-to-one cell form. A carried record that keeps its frozen components
behind handles (SW-0b/0c: `d[0]`, generator rows) has cells that are one to one only **up to a
collision** of the cut/blob hash. This file gives that form (moved here from Enc-K12's
`K2ChunkCells`/`K2Record`, which re-export the names):

* **`Binds H f`**: equal `H`-hashes of `f` give equal values or `H.Collision`; `binds_of_inj`.
* **`RecForm H S`**: a cell form one to one up to `H.Collision` (`cells`, `bind`); `RecForm.ofBlob`.
* **`Ledger.byteCells`**: a digest's bytes as cells, one to one (`byteCells_inj`), 32 cells for a
  handle.
* **`Parts H S`**: a record as one `d[0]`-style blob, one blob for the rest of the record, `nG`
  blobs of one type (one per row), and core cells; its cells are the handles (32 byte cells each)
  then the core (handles as 8 limb cells, `Ledger.limbCells`: 4 little-endian bytes a cell,
  every cell below `2^32`, `limbCells_lt`, which the record's `RV` range row checks). **`Parts.bind`**
  (per blob `BlobFor.eq_or_collision`), **`Parts.form : RecForm H S`**, `cells_d0`, `cells_core`.

It is the cells-level counterpart of `PartSplit.ofComponents` (there the handles sit in the cut
cells; here inside a parent blob, hashed once more into one handle). A state relation built on a
`RecForm` keeps `StateRelR.unique`'s collision disjunct (`HashCollision` via `InStatement`).
-/

namespace FlashVerify.Contract

/-! ## Binding forms -/

/-- **A binding byte form**: equal hashes of the form give equal values, or a collision of `H`. -/
def Binds (H : CutHashI) {α : Type} (f : α → ByteArray) : Prop :=
  ∀ a b, H.hash (f a) = H.hash (f b) → a = b ∨ H.Collision

/-- A one-to-one form binds. -/
theorem binds_of_inj (H : CutHashI) {α : Type} {f : α → ByteArray} (hf : Function.Injective f) :
    Binds H f :=
  fun _ _ h => H.eq_or_collision hf h

/-- **A record's cell form, one to one up to a collision of `H`.** -/
structure RecForm (H : CutHashI) (S : Type) where
  cells : S → List (F P)
  bind : ∀ a b, cells a = cells b → a = b ∨ H.Collision

/-- A one-to-one blob as a record form. -/
def RecForm.ofBlob (H : CutHashI) {S : Type} (bf : Ledger.BlobFor S) : RecForm H S :=
  ⟨bf.cells, fun _ _ h => Or.inl (bf.inj h)⟩

/-! ## Handle bytes as cells -/

namespace Ledger

/-- A digest's bytes as cells. -/
def byteCells (b : ByteArray) : List (F P) := b.data.toList.map fun u => ((u.toNat : ℕ) : F P)

theorem byteCells_length (b : ByteArray) : (byteCells b).length = b.size := by
  simp only [byteCells, List.length_map, Array.length_toList]; rfl

theorem two8_lt_P : 2 ^ 8 < P := by
  show 2 ^ 8 < Code.pGold
  rw [Code.pGold_eq]; norm_num

theorem byteCells_inj : Function.Injective byteCells := by
  rintro ⟨a⟩ ⟨b⟩ h
  have hf : Function.Injective fun u : UInt8 => ((u.toNat : ℕ) : F P) := by
    intro u v huv
    have hu : u.toNat < P := lt_trans u.toNat_lt two8_lt_P
    have hv : v.toNat < P := lt_trans v.toNat_lt two8_lt_P
    have := congrArg ZMod.val huv
    simp only [ZMod.val_cast_of_lt hu, ZMod.val_cast_of_lt hv] at this
    exact UInt8.toNat_inj.1 this
  have := List.map_injective_iff.2 hf h
  simp only [Array.toList_inj] at this
  rw [this]

end Ledger

open Ledger (byteCells byteCells_inj byteCells_length)

/-! ## Handle bytes as limb cells (contract 16.6 layout rule: 8 × 32-bit limbs per handle) -/

/-- Bytes four at a time as little-endian 32-bit limbs (a remainder of fewer than four is dropped;
handles are 32 bytes). -/
def limbsOf : List UInt8 → List ℕ
  | a :: b :: c :: d :: r =>
    (a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat) :: limbsOf r
  | _ => []

theorem limbsOf_lt : ∀ (l : List UInt8), ∀ x ∈ limbsOf l, x < 2 ^ 32
  | a :: b :: c :: d :: r, x, hx => by
    simp only [limbsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt; omega
    · exact limbsOf_lt r x hx
  | [], _, hx => by simp [limbsOf] at hx
  | [_], _, hx => by simp [limbsOf] at hx
  | [_, _], _, hx => by simp [limbsOf] at hx
  | [_, _, _], _, hx => by simp [limbsOf] at hx

theorem limbsOf_length : ∀ (l : List UInt8), l.length % 4 = 0 → (limbsOf l).length = l.length / 4
  | _ :: _ :: _ :: _ :: r, hm => by
    simp only [limbsOf, List.length_cons] at hm ⊢
    rw [limbsOf_length r (by omega)]
    omega
  | [], _ => rfl
  | [_], hm => by simp at hm
  | [_, _], hm => by simp at hm
  | [_, _, _], hm => by simp at hm

theorem limbsOf_inj : ∀ (l l' : List UInt8), l.length = l'.length → l.length % 4 = 0 →
    limbsOf l = limbsOf l' → l = l'
  | a :: b :: c :: d :: r, a' :: b' :: c' :: d' :: r', hl, hm, h => by
    simp only [limbsOf, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
    have := a'.toNat_lt; have := b'.toNat_lt; have := c'.toNat_lt; have := d'.toNat_lt
    have ea : a.toNat = a'.toNat := by omega
    have eb : b.toNat = b'.toNat := by omega
    have ec : c.toNat = c'.toNat := by omega
    have ed : d.toNat = d'.toNat := by omega
    simp only [List.length_cons] at hl hm
    rw [UInt8.toNat_inj.1 ea, UInt8.toNat_inj.1 eb, UInt8.toNat_inj.1 ec, UInt8.toNat_inj.1 ed,
      limbsOf_inj r r' (by omega) (by omega) h2]
  | [], [], _, _, _ => rfl
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | [_], _ :: _, _, hm, _ => by simp at hm
  | [_, _], _ :: _, _, hm, _ => by simp at hm
  | [_, _, _], _ :: _, _, hm, _ => by simp at hm
  | _ :: _ :: _ :: _ :: _, [_], hl, _, _ => by
    simp only [List.length_cons, List.length_nil] at hl; omega
  | _ :: _ :: _ :: _ :: _, [_, _], hl, _, _ => by
    simp only [List.length_cons, List.length_nil] at hl; omega
  | _ :: _ :: _ :: _ :: _, [_, _, _], hl, _, _ => by
    simp only [List.length_cons, List.length_nil] at hl; omega

theorem two32_lt_P : 2 ^ 32 < P := by
  show 2 ^ 32 < Code.pGold
  rw [Code.pGold_eq]; norm_num

theorem cast_inj_of_lt : ∀ (l l' : List ℕ), (∀ x ∈ l, x < 2 ^ 32) → (∀ x ∈ l', x < 2 ^ 32) →
    l.map (fun n => ((n : ℕ) : F P)) = l'.map (fun n => ((n : ℕ) : F P)) → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l, y :: l', hl, hl', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hx : x < P := lt_trans (hl x (by simp)) two32_lt_P
    have hy : y < P := lt_trans (hl' y (by simp)) two32_lt_P
    have := congrArg ZMod.val h1
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at this
    rw [this, cast_inj_of_lt l l' (fun z hz => hl z (by simp [hz])) (fun z hz => hl' z (by simp [hz])) h2]

namespace Ledger

/-- **A handle as 8 limb cells** (4 little-endian bytes a limb; every cell below `2^32`). -/
def limbCells (b : ByteArray) : List (F P) := (limbsOf b.data.toList).map fun n => ((n : ℕ) : F P)

theorem limbCells_length {b : ByteArray} (hb : b.size = 32) : (limbCells b).length = 8 := by
  have h : b.data.toList.length = 32 := by rw [Array.length_toList]; exact hb
  rw [limbCells, List.length_map, limbsOf_length _ (by rw [h]), h]

theorem limbCells_lt (b : ByteArray) : ∀ c ∈ limbCells b, c.val < 2 ^ 32 := by
  intro c hc
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
  have := limbsOf_lt _ n hn
  rw [ZMod.val_cast_of_lt (lt_trans this two32_lt_P)]
  exact this

/-- **Limb cells are one to one on handles** (32-byte arrays). -/
theorem limbCells_inj {b b' : ByteArray} (hb : b.size = 32) (hb' : b'.size = 32)
    (h : limbCells b = limbCells b') : b = b' := by
  obtain ⟨a⟩ := b
  obtain ⟨a'⟩ := b'
  have hl : a.toList.length = 32 := by rw [Array.length_toList]; exact hb
  have hl' : a'.toList.length = 32 := by rw [Array.length_toList]; exact hb'
  have e := cast_inj_of_lt _ _ (limbsOf_lt _) (limbsOf_lt _) h
  have := limbsOf_inj _ _ (hl.trans hl'.symm) (by rw [hl]) e
  rw [Array.toList_inj.1 this]

end Ledger

open Ledger (limbCells limbCells_inj limbCells_length)

/-! ## A record with blobs -/

theorem length_flatten_ofFn {c : ℕ} : ∀ {k : ℕ} (f : Fin k → List (F P)), (∀ i, (f i).length = c) →
    (List.ofFn f).flatten.length = k * c
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
      length_flatten_ofFn (fun i => f i.succ) (fun i => hf _), Nat.succ_mul, Nat.add_comm]

theorem flatten_ofFn_inj {c : ℕ} : ∀ {k : ℕ} (f g : Fin k → List (F P)), (∀ i, (f i).length = c) →
    (∀ i, (g i).length = c) → (List.ofFn f).flatten = (List.ofFn g).flatten → f = g
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | k + 1, f, g, hf, hg, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, ht⟩ := List.append_inj h (by rw [hf, hg])
    have := flatten_ofFn_inj (fun i => f i.succ) (fun i => g i.succ) (fun i => hf _) (fun i => hg _) ht
    funext i
    exact Fin.cases h0 (fun j => congrFun this j) i

/-- **A record with blobs**: one blob `d0Blob` over `CanonArr` (K2's `d[0]`: Batch's `d0Blob`,
BX-3 M1), one blob `restBlob` (the rest of the record), `nG` blobs `genBlob` (one per generator
row), the core cells; `inj`: the core and the blobs' values give the record. -/
structure Parts (H : CutHashI) (S : Type) where
  CanonArr : Type
  d0Blob : Ledger.BlobFor CanonArr
  nG : ℕ
  Gen : Type
  genBlob : Ledger.BlobFor Gen
  Rest : Type
  restBlob : Ledger.BlobFor Rest
  coreOf : S → List (F P)
  d0Of : S → CanonArr
  restOf : S → Rest
  genOf : S → Fin nG → Gen
  inj : ∀ s s', coreOf s = coreOf s' → d0Of s = d0Of s' → restOf s = restOf s' →
    genOf s = genOf s' → s = s'

namespace Parts

variable {H : CutHashI} {S : Type} (p : Parts H S)

/-- The `d[0]` blob's handle cells. -/
def d0Cells (s : S) : List (F P) := limbCells (p.d0Blob.handle H (p.d0Of s))

/-- The rest's handle cells. -/
def restCells (s : S) : List (F P) := limbCells (p.restBlob.handle H (p.restOf s))

/-- Row `j`'s handle cells. -/
def genCells (s : S) (j : Fin p.nG) : List (F P) := limbCells (p.genBlob.handle H (p.genOf s j))

/-- **The record's cells**: the `d[0]` handle, the rest's handle, the rows' handles, the core. -/
def cells (s : S) : List (F P) :=
  p.d0Cells s ++ (p.restCells s ++ ((List.ofFn (p.genCells s)).flatten ++ p.coreOf s))

theorem d0Cells_length (s : S) : (p.d0Cells s).length = 8 :=
  limbCells_length (Ledger.BlobFor.handle_size _ _ _)

theorem restCells_length (s : S) : (p.restCells s).length = 8 :=
  limbCells_length (Ledger.BlobFor.handle_size _ _ _)

theorem genCells_length (s : S) (j : Fin p.nG) : (p.genCells s j).length = 8 :=
  limbCells_length (Ledger.BlobFor.handle_size _ _ _)

/-- The record has `16 + 8 · nG + |core|` cells. -/
theorem cells_length (s : S) : (p.cells s).length = 16 + 8 * p.nG + (p.coreOf s).length := by
  rw [cells, List.length_append, List.length_append, List.length_append, p.d0Cells_length,
    p.restCells_length, length_flatten_ofFn _ (p.genCells_length s), Nat.mul_comm]
  omega

/-- **The record's cells bind**: equal cells give the same record, or a collision of `H`. -/
theorem bind : ∀ a b, p.cells a = p.cells b → a = b ∨ H.Collision := by
  intro a b h
  obtain ⟨hd, h1⟩ := List.append_inj h (by rw [p.d0Cells_length, p.d0Cells_length])
  obtain ⟨hr, h2⟩ := List.append_inj h1 (by rw [p.restCells_length, p.restCells_length])
  obtain ⟨hg, hc⟩ := List.append_inj h2 (by
    rw [length_flatten_ofFn _ (p.genCells_length a), length_flatten_ofFn _ (p.genCells_length b)])
  have hf := flatten_ofFn_inj _ _ (p.genCells_length a) (p.genCells_length b) hg
  by_cases hcol : H.Collision
  · exact Or.inr hcol
  · left
    have ed : p.d0Of a = p.d0Of b := by
      rcases p.d0Blob.eq_or_collision H (limbCells_inj (Ledger.BlobFor.handle_size _ _ _) (Ledger.BlobFor.handle_size _ _ _) hd) with e | c
      · exact e
      · exact absurd c hcol
    have eg : p.genOf a = p.genOf b := funext fun j => by
      rcases p.genBlob.eq_or_collision H
        (limbCells_inj (Ledger.BlobFor.handle_size _ _ _) (Ledger.BlobFor.handle_size _ _ _) (congrFun hf j)) with e | c
      · exact e
      · exact absurd c hcol
    have er : p.restOf a = p.restOf b := by
      rcases p.restBlob.eq_or_collision H (limbCells_inj (Ledger.BlobFor.handle_size _ _ _) (Ledger.BlobFor.handle_size _ _ _) hr) with e | c
      · exact e
      · exact absurd c hcol
    exact p.inj a b hc ed er eg

/-- **The record form with blobs.** -/
def form : RecForm H S := ⟨p.cells, p.bind⟩

theorem form_cells (s : S) : p.form.cells s = p.cells s := rfl

/-- `d[0]`'s handle sits first (8 limb cells). -/
theorem cells_d0 (s : S) : (p.cells s).take 8 = limbCells (p.d0Blob.handle H (p.d0Of s)) := by
  unfold cells
  exact List.take_left' (p.d0Cells_length s)

/-- The core sits after the `2 + nG` handles. -/
theorem cells_core (s : S) : (p.cells s).drop (8 + 8 + 8 * p.nG) = p.coreOf s := by
  unfold cells
  rw [← List.drop_drop, ← List.drop_drop, List.drop_left' (p.d0Cells_length s),
    List.drop_left' (p.restCells_length s),
    List.drop_left' (by rw [length_flatten_ofFn _ (p.genCells_length s), Nat.mul_comm])]

end Parts

end FlashVerify.Contract
