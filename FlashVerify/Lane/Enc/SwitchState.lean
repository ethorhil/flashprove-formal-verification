import FlashVerify.Serial.FirstGen
import FlashVerify.Serial.Cells
import Johnson.Desc.First.Borders
import FlashVerify.Lane.Enc.SwitchSizes
import FlashVerify.Contract.State
import FlashVerify.Contract.Blob
import FlashVerify.Log.Split
import FlashVerify.Lane.Enc.K12Recompute

/-!
# SW-0: the state fragment that the last switch (K2) hands to the last proximity test (K12)

Upstream `Johnson/Desc/First/Borders.lean` `backRow` (:500–:508): the last K2 has outs
`[pin n 0, row n carried, row n (sample 0), row n position]`, the last K12 has them as ins. These
items are claims on the witness; the PUBLIC part that they read lies in the record `First.S`:

* `row n carried` / `row n position`: the rows of the group `N.groupAt n` in `s.st.groups`, at the
  places `N.places n .carried` / `N.places n .position` (`Item.holds` → `Mg.row`; `rowsHeld`,
  Borders.lean:1336).
* `row n (sample 0)` and `pin n 0`: the oracle messages of the tenants `N.sent n 0`, found through
  the book (`s.book.place`: oracle ↦ (tree, tenant)); their `sampleRows` (the answers) and their
  `sampled` flag (what `Mg.held` reads).
* the positions where the old rows were read: `Switched.positions` of the finish's `sw`
  (`K2C/Kind.lean` `decideWith`, the `.finish` case writes `here := .fin {a with sw := x.1}`).

So the fragment is CARRIED IN THE STATE (the four items are open items at the border; nothing is
logged). `frag` is the abstraction function (state ↦ fragment); `cells` is the cell layout: the
fragment's injective serialization (`Serial.cellsOf`, each number a cell `≤ 2^32`).
-/

namespace FlashVerify.Lane.Enc.SwitchState
open VerifiableInference.Desc.First
open FlashVerify.Pilot FlashVerify.Serial

/-- The oracle message of a tenant, through the record's book. -/
def oracleOf (s : S) (x : Nat × Nat) : Option Nat := s.book.place.toList.idxOf? x

/-- One sample-0 tenant as K12 reads it: its oracle number, whether the record holds its sample,
and its sample rows (the answers). -/
def tenantView (s : S) (x : Nat × Nat) : Option (Nat × Bool × Array OnBytes.Row) :=
  (oracleOf s x).bind fun o => (s.st.oracles[o]?).map fun O => (o, O.sampled, O.sampleRows)

/-- **The fragment** (public data of the four border items). -/
structure Frag where
  /-- the group's number in the statement -/
  group : Nat
  /-- the group's rows of class `carried`, at their plan places (none: no row there) -/
  carried : List (Option OnBytes.Row)
  /-- the same for class `position` (the generator rows the switch lays) -/
  position : List (Option OnBytes.Row)
  /-- the moment-0 tenants: pins and sample rows -/
  sample0 : List (Option (Nat × Bool × Array OnBytes.Row))
  /-- the last switch's positions (none: the record is not in the finish) -/
  positions : Option OnBytes.Positions

/-- The rows of a class at its plan places. -/
def rowsOf (N : Numbers) (n : Nat) (c : RowClass) (s : S) : List (Option OnBytes.Row) :=
  (N.places n c).map fun j => (s.st.groups[N.groupAt n]?).bind fun G => G.rows[j]?

/-- The finish's positions. -/
def positionsOf (s : S) : Option OnBytes.Positions :=
  match s.here with
  | .fin a => some a.sw.positions
  | _ => none

/-- **The abstraction function**: the fragment of a record. n: the number of segments. -/
def frag (N : Numbers) (n : Nat) (s : S) : Frag :=
  ⟨N.groupAt n, rowsOf N n .carried s, rowsOf N n .position s, (N.sent n 0).map (tenantView s),
    positionsOf s⟩

instance : Ser Frag := Ser.ofEquiv
  (fun f => (f.group, f.carried, f.position, f.sample0, f.positions))
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun f => by cases f; rfl)

/-- **The cell layout**: the fragment as field cells. -/
def cells (f : Frag) : List (F Contract.P) := cellsOf f

/-- The layout is one to one. -/
theorem cells_inj : Function.Injective cells := cellsOf_inj

/-- Equal cells give equal fragments of the two records. -/
theorem frag_of_cells {N : Numbers} {n : Nat} {s t : S}
    (h : cells (frag N n s) = cells (frag N n t)) : frag N n s = frag N n t := cells_inj h

/-- Equal fragments: the two records agree on the group's carried and position rows, the moment-0
tenants' views and the switch's positions (what K12's ins read of the public record). -/
theorem agree_of_frag {N : Numbers} {n : Nat} {s t : S} (h : frag N n s = frag N n t) :
    rowsOf N n .carried s = rowsOf N n .carried t ∧ rowsOf N n .position s = rowsOf N n .position t ∧
      (N.sent n 0).map (tenantView s) = (N.sent n 0).map (tenantView t) ∧
      positionsOf s = positionsOf t := by
  simp only [frag, Frag.mk.injEq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The number of cells (data-dependent: a `Row` has arrays; fixed once the plan fixes every
row's term counts and the number of positions). -/
def cellCount (N : Numbers) (n : Nat) (s : S) : Nat := (cells (frag N n s)).length

/-! ## SW-0b: slots and the fixed-width fragment at the stored files (PLAN decision 2)

The item counts come from `SwitchSizes` (constants of upstream's definitions, tied by `decide` and
`stored_numbers`): `nCarried` carried rows, `nPosRows` position rows, `nSample0` moment-0 tenants,
one positions record of `nPos` draws. An item laid as cells has a SLOT of a fixed number of cells:
its `cellsOf`, padded with `0` (`slotList`, one to one where the item fits: `slotList_inj`). The
positions' slot `posCells` is derived from `nPos` (`posFits`). `FragW` is the fragment with these
counts, `fragW` the record's, `toFrag_fragW` the tie to `frag`. How `FragW` is laid (cells, blobs,
recipes; every width a plan constant) is SW-0e, at the end of this file. -/

open FlashVerify.Lane.Enc.SwitchSizes

/-- `natCells 0` is one cell. -/
theorem natCells_zero : natCells 0 = [0] := by
  simp [natCells, limbs]

theorem flatMap_natCells_zeros (k : ℕ) : (List.replicate k 0).flatMap natCells = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.flatMap_cons, ih, natCells_zero]; rfl

/-- Padding the cells of an encoding with zeros is the cells of the padded encoding. -/
theorem pad_eq (l : List ℕ) (k : ℕ) :
    l.flatMap natCells ++ List.replicate k 0 = (l ++ List.replicate k 0).flatMap natCells := by
  rw [List.flatMap_append, flatMap_natCells_zeros]

/-- The number of cells of a value (the length of its `cellsOf`). -/
def nCells {α : Type} [Ser α] (a : α) : ℕ := ((Ser.enc a).flatMap natCells).length

/-- A cell value (each `≤ 2^32 < P`). -/
def toCell (n : ℕ) : F Contract.P := (n : F Contract.P)

theorem toCells_inj : ∀ l l' : List ℕ, (∀ x ∈ l, x ≤ 2 ^ 32) → (∀ x ∈ l', x ≤ 2 ^ 32) →
    l.map toCell = l'.map toCell → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, b :: l', hl, hl', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [cast_small (hl a (by simp)) (hl' b (by simp)) h.1,
      toCells_inj l l' (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) h.2]

/-- A slot of `w` numbers: the value's cell numbers, then zeros (cut at `w`). -/
def slotNat {α : Type} [Ser α] (w : ℕ) (a : α) : List ℕ :=
  ((Ser.enc a).flatMap natCells ++ List.replicate (w - ((Ser.enc a).flatMap natCells).length) 0).take w

theorem slotNat_le {α : Type} [Ser α] (w : ℕ) (a : α) : ∀ x ∈ slotNat w a, x ≤ 2 ^ 32 := by
  intro x hx
  rcases List.mem_append.1 (List.mem_of_mem_take hx) with h | h
  · exact flatCells_le _ x h
  · rw [List.eq_of_mem_replicate h]; omega

/-- **A slot of `w` cells**: the value's cells, then zeros (cut at `w`). -/
def slotList {α : Type} [Ser α] (w : ℕ) (a : α) : List (F Contract.P) := (slotNat w a).map toCell

theorem slotList_length {α : Type} [Ser α] (w : ℕ) (a : α) : (slotList w a).length = w := by
  simp only [slotList, slotNat, List.length_map, List.length_take, List.length_append,
    List.length_replicate]
  omega

/-- **A slot is one to one** on values whose cells fit it. -/
theorem slotList_inj {α : Type} [Ser α] {w : ℕ} {a b : α} (ha : nCells a ≤ w)
    (hb : nCells b ≤ w) (h : slotList w a = slotList w b) : a = b := by
  have h1 := toCells_inj _ _ (slotNat_le w a) (slotNat_le w b) h
  unfold nCells at ha hb
  unfold slotNat at h1
  rw [List.take_of_length_le (by simp only [List.length_append, List.length_replicate]; omega),
    List.take_of_length_le (by simp only [List.length_append, List.length_replicate]; omega),
    pad_eq, pad_eq] at h1
  exact (enc_append_inj (flatCells_inj _ _ h1)).1

theorem slots_length {α : Type} [Ser α] (w : ℕ) :
    ∀ as : List α, (as.flatMap (slotList w)).length = as.length * w
  | [] => by simp
  | a :: as => by
    rw [List.flatMap_cons, List.length_append, slotList_length, slots_length w as, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- Slots side by side are one to one on lists of one length whose items fit. -/
theorem slots_inj {α : Type} [Ser α] {w : ℕ} : ∀ {as bs : List α}, as.length = bs.length →
    (∀ a ∈ as, nCells a ≤ w) → (∀ b ∈ bs, nCells b ≤ w) →
    as.flatMap (slotList w) = bs.flatMap (slotList w) → as = bs
  | [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, hl, ha, hb, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [slotList_length, slotList_length])
    rw [slotList_inj (ha a (by simp)) (hb b (by simp)) h1,
      slots_inj (by simpa using hl) (fun x hx => ha x (by simp [hx]))
        (fun x hx => hb x (by simp [hx])) h2]

/-- **The fixed-width fragment** at the stored files: the same four items as `Frag`, each class
with its plan count. (The group's number is the constant `nSeg`.) -/
structure FragW where
  carried : Vector (Option OnBytes.Row) nCarried
  position : Vector (Option OnBytes.Row) nPosRows
  sample0 : Vector (Option (ℕ × Bool × Array OnBytes.Row)) nSample0
  positions : Option OnBytes.Positions

instance : Inhabited FragW :=
  ⟨⟨Vector.replicate _ none, Vector.replicate _ none, Vector.replicate _ none, none⟩⟩

/-- The positions' slot: `nPos` draws and at most `nPos` positions in `all`, the range and the two
array lengths, the option's tag; at most two cells a number. -/
def posCells : ℕ := 2 * (2 * nPos + 4)

theorem posCells_eq : posCells = 884 := by rw [posCells, nPos_eq]

/-! ### The positions' slot is derived from `nPos` -/

theorem natCells_length_le {n : ℕ} (h : n < 2 ^ 32) : (natCells n).length ≤ 2 := by
  unfold natCells
  by_cases hn : n = 0
  · subst hn; simp [limbs]
  · rw [limbs, if_neg hn, Nat.div_eq_of_lt h, limbs, if_pos rfl]; simp

theorem flatCells_length_le : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 32) →
    (l.flatMap natCells).length ≤ 2 * l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := natCells_length_le (h x (by simp))
    have := flatCells_length_le l (fun y hy => h y (by simp [hy]))
    omega

/-- A positions record of the stored size: `nPos` draws, at most `nPos` positions, every number
below 2^32 (the switch's range check, G34, gives positions `< 2^logN`). -/
def PosOk (p : OnBytes.Positions) : Prop :=
  p.draws.size = nPos ∧ p.all.size ≤ nPos ∧ p.logN < 2 ^ 32 ∧ (∀ x ∈ p.draws.toList, x < 2 ^ 32) ∧
    ∀ x ∈ p.all.toList, x < 2 ^ 32

theorem enc_some_positions (p : OnBytes.Positions) :
    Ser.enc (some p) = [1, p.logN] ++ (p.draws.toList.length :: p.draws.toList.flatMap fun n => [n]) ++
      (p.all.toList.length :: p.all.toList.flatMap fun n => [n]) := rfl

/-- **The positions fit their slot** (none, or a record of the stored size). -/
theorem posFits {q : Option OnBytes.Positions} (h : ∀ p, q = some p → PosOk p) :
    nCells q ≤ posCells := by
  have h219 : nPos < 2 ^ 32 := by rw [nPos_eq]; norm_num
  unfold nCells
  cases q with
  | none =>
    show ((([0] : List ℕ)).flatMap natCells).length ≤ posCells
    simp [natCells_zero, posCells]
    omega
  | some p =>
    obtain ⟨hd, ha, hl, hdx, hax⟩ := h p rfl
    have hd' : p.draws.toList.length < 2 ^ 32 := by rw [Array.length_toList]; omega
    have ha' : p.all.toList.length < 2 ^ 32 := by rw [Array.length_toList]; omega
    rw [enc_some_positions, List.flatMap_singleton', List.flatMap_singleton']
    refine (flatCells_length_le _ ?_).trans ?_
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | (rfl | hx)) | (rfl | hx) <;>
        first | assumption | exact hdx _ hx | exact hax _ hx | norm_num
    · simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
        posCells]
      omega

/-! ### The abstraction from the record, and the tie to `frag` -/

/-- Row j of the last switch's group. -/
def rowAt (s : S) (j : ℕ) : Option OnBytes.Row := (s.st.groups[nSeg]?).bind fun G => G.rows[j]?

/-- **The fixed-width fragment of a record.** -/
def fragW (s : S) : FragW :=
  ⟨Vector.ofFn fun i => rowAt s i, Vector.ofFn fun i => rowAt s (nCarried + i),
    Vector.ofFn fun i => tenantView s (sent0W[i.1]'i.2), positionsOf s⟩

/-- The fixed-width fragment read as a `Frag`. -/
def toFrag (f : FragW) : Frag :=
  ⟨nSeg, f.carried.toList, f.position.toList, f.sample0.toList, f.positions⟩

/-- **Where the numbers have the stored values, `fragW` is SW-0's `frag`.** -/
theorem toFrag_fragW {N : Numbers} (hg : N.groupAt nSeg = nSeg)
    (hc : N.rowsAt nSeg .carried = (0, nCarried)) (hp : N.rowsAt nSeg .position = (nCarried, nPosRows))
    (hs : N.sent nSeg 0 = sent0W) (s : S) : toFrag (fragW s) = frag N nSeg s := by
  simp only [toFrag, fragW, frag, rowsOf, Numbers.places, hg, hc, hp, hs, Vector.toList_ofFn,
    Frag.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
    (refine List.ext_getElem (by simp [nSample0]) fun i h1 h2 => ?_; simp [rowAt, Nat.add_comm]; try rfl)

/-! ## SW-5: the slot widths narrowed to a per-row shape

A slot asks that each item's CELLS fit it. Here that is reduced to two plain facts per item:
* **numbers below 2^64** (`Small`): then a number takes at most 3 cells (`natCells_length_le3`), so
  `nCells a ≤ 3 · (Ser.enc a).length` (`nCells_le`). The field elements (`E`, `F`: `UInt64`) are
  below 2^64 by type; the `Nat` fields (oracle numbers, indices, run starts and steps, stretch
  bounds, dense variables, tensor offsets, array lengths) are not, so `Small` stays a premise.
* **the shape** (`rowLen`): the number of numbers a row encodes is a closed function of its array
  sizes (`enc_row_length`), so a slot's width is fixed by a table of array sizes, not by cells.

The per-class table at the stored files (`perDraw_eq`, `nPosRows_split`): the class `carried` has
`nCarried = 1` row (the carried claim, no kept copy), the class `position` has `nPos · 3` rows: per
draw one main generator row, no kept row, two mask generator rows (upstream `positionRows`). The
bounds at the stored files are SwitchWidths' (`genLen_eq`, `tenantLen_eq`); since SW-0e only the
tenants, the positions and the carried row's `g` and target are cells (`FitsShape`, `fits_of_shape`). -/

/-! ### Cells per number -/

theorem limbs_length_le2 {n : ℕ} (h : n < 2 ^ 64) : (limbs n).length ≤ 2 := by
  rw [limbs]
  split
  · simp
  · rename_i hn
    have h2 : n / 2 ^ 32 < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; norm_num at h ⊢; omega
    rw [limbs]
    split
    · simp
    · rename_i h3
      rw [limbs, if_pos (by rw [Nat.div_eq_of_lt h2])]
      simp

theorem natCells_length_le3 {n : ℕ} (h : n < 2 ^ 64) : (natCells n).length ≤ 3 := by
  have := limbs_length_le2 h
  simp only [natCells, List.length_append, List.length_map, List.length_singleton]
  omega

theorem flatCells_length_le3 : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ 64) →
    (l.flatMap natCells).length ≤ 3 * l.length
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := natCells_length_le3 (h x (by simp))
    have := flatCells_length_le3 l (fun y hy => h y (by simp [hy]))
    omega

/-- Every number of the encoding is below 2^64. -/
def Small {α : Type} [Ser α] (a : α) : Prop := ∀ x ∈ Ser.enc a, x < 2 ^ 64

/-- **A value of `k` numbers below 2^64 takes at most `3 k` cells.** -/
theorem nCells_le {α : Type} [Ser α] {a : α} (h : Small a) : nCells a ≤ 3 * (Ser.enc a).length :=
  flatCells_length_le3 _ h

/-! ### The number of numbers of a row (the shape) -/

theorem enc_list_length {α : Type} [Ser α] (l : List α) :
    (Ser.enc l).length = 1 + (l.map fun a => (Ser.enc a).length).sum := by
  show (l.length :: l.flatMap Ser.enc).length = _
  rw [List.length_cons, List.length_flatMap, Nat.add_comm]

theorem enc_array_length {α : Type} [Ser α] (a : Array α) :
    (Ser.enc a).length = 1 + (a.toList.map fun a => (Ser.enc a).length).sum :=
  enc_list_length a.toList

theorem enc_E_length (e : OnBytes.E) : (Ser.enc e).length = 3 := by cases e; rfl

theorem enc_part_length (p : OnBytes.Part) : (Ser.enc p).length = 1 := by cases p <;> rfl

theorem enc_nat_length (n : ℕ) : (Ser.enc n).length = 1 := rfl

theorem sum_const_mul {α : Type} (l : List α) (k : ℕ) : (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-- The numbers of a tensor: scalar, pairs, dense variables, written-out values, offset. -/
def tensorLen (t : OnBytes.Tensor) : ℕ :=
  3 + (1 + 6 * t.pairs.length) + (1 + t.denseVars.length) + (1 + 3 * t.values.size) + 1

theorem enc_tensor_length (t : OnBytes.Tensor) : (Ser.enc t).length = tensorLen t := by
  obtain ⟨s, ps, ds, vs, f⟩ := t
  show (Ser.enc s ++ (Ser.enc ps ++ (Ser.enc ds ++ (Ser.enc vs ++ Ser.enc f)))).length = _
  simp only [List.length_append, enc_E_length, enc_list_length, enc_array_length, enc_nat_length,
    tensorLen]
  have e1 : (ps.map fun a : OnBytes.E × OnBytes.E => (Ser.enc a).length).sum = 6 * ps.length := by
    rw [← sum_const_mul ps 6]; congr 1
  rw [e1, sum_const_mul, sum_const_mul]
  simp only [Array.length_toList]
  omega

/-- The numbers of a form: its tensors and its single entries (index, coefficient). -/
def formLen (c : OnBytes.Form) : ℕ :=
  (1 + (c.tensors.map tensorLen).sum) + (1 + 4 * c.entries.length)

theorem enc_form_length (c : OnBytes.Form) : (Ser.enc c).length = formLen c := by
  obtain ⟨ts, es⟩ := c
  show (Ser.enc ts ++ Ser.enc es).length = _
  rw [List.length_append, enc_list_length, enc_list_length,
    List.map_congr_left (fun a _ => enc_tensor_length a)]
  have e : (es.map fun a : ℕ × OnBytes.E => (Ser.enc a).length).sum = 4 * es.length := by
    rw [← sum_const_mul es 4]; congr 1
  rw [e]; rfl

/-- The numbers of a run's coefficients: a written-out vector over E, or a whole base-field vector
with a start and a count (`stretch`: the vector is encoded in full in every run that shares it). -/
def coeffsLen : OnBytes.Coeffs → ℕ
  | .own c => 1 + (1 + 3 * c.size)
  | .stretch v _ _ => 1 + (1 + v.size) + 2

theorem enc_coeffs_length (c : OnBytes.Coeffs) : (Ser.enc c).length = coeffsLen c := by
  cases c with
  | own c =>
    show (0 :: Ser.enc c).length = _
    rw [List.length_cons, enc_array_length,
      List.map_congr_left (fun a _ => enc_E_length a), sum_const_mul, Array.length_toList]
    simp only [coeffsLen]; omega
  | stretch v s n =>
    show (1 :: (Ser.enc v ++ (Ser.enc s ++ Ser.enc n))).length = _
    rw [List.length_cons, List.length_append, List.length_append, enc_array_length, enc_nat_length,
      enc_nat_length]
    have e : (v.toList.map fun a : UInt64 => (Ser.enc a).length).sum = v.size := by
      rw [show (v.toList.map fun a : UInt64 => (Ser.enc a).length) = v.toList.map fun _ => 1 from rfl,
        sum_const_mul, Array.length_toList]; ring
    rw [e]; simp only [coeffsLen]; omega

def termLen (t : OnBytes.Term) : ℕ := 2 + tensorLen t.v
def runLen (r : OnBytes.Run) : ℕ := 4 + coeffsLen r.coeffs
def mainFormLen (m : OnBytes.MainForm) : ℕ := 1 + formLen m.c
def kindLen : OnBytes.RowKind → ℕ
  | .plain => 1
  | _ => 2

/-- **The shape of a row**: how many numbers it encodes, from its array sizes. -/
def rowLen (r : OnBytes.Row) : ℕ :=
  kindLen r.kind + (1 + (r.terms.toList.map termLen).sum) + (1 + 6 * r.units.size) +
    (1 + (r.runs.toList.map runLen).sum) + (1 + (r.forms.toList.map mainFormLen).sum) + 3

theorem enc_row_length (r : OnBytes.Row) : (Ser.enc r).length = rowLen r := by
  obtain ⟨k, ts, us, rs, fs, tg⟩ := r
  show (Ser.enc k ++ (Ser.enc ts ++ (Ser.enc us ++ (Ser.enc rs ++ (Ser.enc fs ++ Ser.enc tg))))).length = _
  simp only [List.length_append, enc_array_length, enc_E_length]
  have ek : (Ser.enc k).length = kindLen k := by cases k <;> rfl
  have et : (ts.toList.map fun a : OnBytes.Term => (Ser.enc a).length) = ts.toList.map termLen := by
    apply List.map_congr_left; intro a _; obtain ⟨o, p, v⟩ := a
    show (Ser.enc o ++ (Ser.enc p ++ Ser.enc v)).length = _
    rw [List.length_append, List.length_append, enc_nat_length, enc_part_length, enc_tensor_length]
    simp only [termLen]; omega
  have eu : (us.toList.map fun a : OnBytes.Single => (Ser.enc a).length).sum = 6 * us.size := by
    rw [← Array.length_toList, ← sum_const_mul]; congr 1; apply List.map_congr_left; intro a _
    obtain ⟨o, p, i, c⟩ := a
    show (Ser.enc o ++ (Ser.enc p ++ (Ser.enc i ++ Ser.enc c))).length = 6
    simp only [List.length_append, enc_nat_length, enc_part_length, enc_E_length]
  have er : (rs.toList.map fun a : OnBytes.Run => (Ser.enc a).length) = rs.toList.map runLen := by
    apply List.map_congr_left; intro a _; obtain ⟨o, p, f, s, c⟩ := a
    show (Ser.enc o ++ (Ser.enc p ++ (Ser.enc f ++ (Ser.enc s ++ Ser.enc c)))).length = _
    simp only [List.length_append, enc_nat_length, enc_part_length, enc_coeffs_length, runLen]
    omega
  have ef : (fs.toList.map fun a : OnBytes.MainForm => (Ser.enc a).length) =
      fs.toList.map mainFormLen := by
    apply List.map_congr_left; intro a _; obtain ⟨o, c⟩ := a
    show (Ser.enc o ++ Ser.enc c).length = _
    rw [List.length_append, enc_nat_length, enc_form_length]; rfl
  rw [ek, et, eu, er, ef]
  simp only [rowLen]; omega

/-- The numbers of a row slot's value (`none`, or `some` row). -/
theorem enc_optRow_length (r : Option OnBytes.Row) :
    (Ser.enc r).length = match r with | none => 1 | some r => 1 + rowLen r := by
  cases r with
  | none => rfl
  | some r =>
    show (1 :: Ser.enc r).length = _
    rw [List.length_cons, enc_row_length, Nat.add_comm]

/-- The numbers of a tenant slot's value: the tag, the oracle, the flag, its sample rows. -/
theorem enc_tenant_length (x : Option (ℕ × Bool × Array OnBytes.Row)) :
    (Ser.enc x).length = match x with
      | none => 1
      | some (_, b, rs) => 1 + 1 + (if b then 1 else 1) + (1 + (rs.toList.map rowLen).sum) := by
  rcases x with _ | ⟨o, b, rs⟩
  · rfl
  · show (1 :: (Ser.enc o ++ (Ser.enc b ++ Ser.enc rs))).length = _
    rw [List.length_cons, List.length_append, List.length_append, enc_nat_length, enc_array_length,
      List.map_congr_left (fun a _ => enc_row_length a)]
    have eb : (Ser.enc b).length = 1 := by cases b <;> rfl
    rw [eb]; simp only [ite_self]; omega

/-! ### The per-class table at the stored files -/

/-- Per draw, the last switch lays one main generator row, no kept row, two mask generator rows
(upstream `positionRows` at the stored request; no kept member there). -/
def perDraw : ℕ :=
  1 + (((OnBytes.reqGroups VerifiableInference.PlanWritten.proofSizedFull.request).getD nSeg
    {}).target.kept.toList.map (·.shape.mainRows)).sum + 2

/-- **The class `position` is `nPos` draws of `perDraw` rows.** -/
theorem nPosRows_split : nPosRows = nPos * perDraw := rfl

theorem perDraw_eq : perDraw = 3 := by
  have h := nPosRows_eq
  rw [nPosRows_split, nPos_eq] at h
  omega

/-! ## SW-0e/SW-0i: the hand-off as cells, handles and recipes (lead decisions of 8 and 9 Nov 2026)

The last K2 and the last K12 do not fit one chunk at a 16k cap, so the fragment crosses a cut. It
goes as contract 16.2 lays carried data, and every width is a plan constant: **`widthB_eq : widthB
= 1413`** cells (SW-0i, contract 17; one cut).

* **cells**: the carried row's message `g` and target (`carriedW`), the moment-0 tenants
  (`tenantW` a slot), the last switch's positions (`posCells`);
* **blobs** (rule 2), one handle each (`handleW = 8` limb cells, `handleOf`; hash `H : CutHashI`):
  the carried row's `d[0]` (Batch's byte form, `BlobFor CanonD`, SW-0f), and the 657 generator
  rows' **targets** together (one `BlobFor (Vector (Option E) nPosRows)`, SW-0i). A generator row
  is a function of the plan, `g`, its draw and its target; the target is the old rows' symbol read
  at the draw (upstream `swRows`' `y`), the one part that the plan and the positions do not give;
* **recipes** (rule 3): the carried row from its parts (`Recipes.carried`), each generator row from
  `g`, the positions, its index and its target (`Recipes.gen`; SwitchWidths' `recipesW`, proved
  `genAt_eq`), and the carried claim's `c` and `d[1]` **from K12, outside the fragment**
  (`K12RecomputeR I`, over K12's own input `I`; contract 17: `c`'s values reach K12 through Batch's
  per-link delta blobs Δ_i and the settle chunks, its shape through the plan). SW-0j: for `c` K12
  gives a validity (`ShapeOk`, `OrderForm`) and a relation `R.rel i` (delta specs), never a value; `d[1]` by value.

`LaidB H bD bT x b`: the cells `x` lay the fragment `b : FragB`; `FragB.expand P c d1 b` is the
`FragW` that `b` stands for at the form `c` and `d[1] = d1`; `FragB.ExpandsR P R i b f`: `b` expands
to `f` at some `c` with `R.rel i c`. **`laidB_inj`**: two fitting fragments laid by the same cells
are equal, or `H` has a collision (the blob analogue of SW-0b's `cellsW_inj`). **`frag_of_cellsW`**
/ **`frag_of_cellsW_stored`**: two records whose fragments expand (`ExpandsR`, same K12 input) from
fragments laid by the same cells have `frag`s that agree up to the carried form (`FragAgreeR`:
equal but for the carried row's `c`, both accepted by `R.rel i`; `agree_of_fragR`), or a collision.

**SW-0f: `d[0]`'s byte form is Batch's `d0Blob`** (lead decision 3; BX-3 M1,
`Lane/Batch/MaskCarry.lean` on lane/batch: dense, 3 cells an element, no length cell, type
`Ledger.BlobFor CanonArr`). K10's writer, K2 and K12 all use those bytes, never `Serial.cellsOf`.
`MaskCarry` is not on this branch, so the layout keeps the byte form as the parameter
`bD : BlobFor CanonD`, and `CanonD` is the same term as `MaskCarry.CanonArr` (`{v : Array E //
∀ e ∈ v.toList, Log.canonE e}`); the carried row's `d[0]` is held as a `CanonD`. **At the call
site** (once lane/batch is on main):
* `bD := MaskCarry.d0Blob` (its type `Ledger.BlobFor MaskCarry.CanonArr` is `BlobFor CanonD` as it
  stands; no cast);
* `v : CanonD` in `SwitchWidths.fragBW` / `expand_stored` := Batch's `CanonArr` of `old.d[0]`
  (`⟨old.d[0], …⟩` with the canonicity from `MaskCarry.d0_canon`, or `MaskCarry.foldD0`), and
  `hv : old.d[0]? = some v.1`, the same hypothesis as in `MaskCarry.Carried`.

**SW-0i (contract 17).** The SW-0g/0h history (`HistB`: closings, earlier positions, SEND seeds,
producer recipes; option A, exact replay) is no longer carried: the earlier positions and seeds go
into Batch's Δ_i blobs, and `c`, `d[1]` reach K12 from outside the fragment. Their size facts stay
proved in the section "size facts (not carried; see contract 17)" at the end of this file (and
SwitchWidths section 9), `HistB` as a standalone type (Prox's K12-C internal cut reuses its
encoding). Not in this fragment either: the last K12's own stage history (Prox's `atBaseCells`, 508
cells at proof_1_2), which K12 makes after the cut. -/

open FlashVerify.Contract (CutHashI)
open FlashVerify.Contract.Ledger (BlobFor)

/-! ### The widths: plan constants -/

/-- **A handle's cells** (the old `Widths.row`): 8 limbs of 32 bits, the hash's 32 bytes. -/
def handleW : ℕ := 8

/-- The carried row's numbers that stay cells: the slot's tag, `g`, the target's three. -/
def carriedB : ℕ := 5

/-- The carried row's slot: three cells a number. -/
def carriedW : ℕ := 3 * carriedB

/-- A tenant's numbers at most (SwitchWidths: `tenantLen_eq`). -/
def tenantB : ℕ := 166

/-- A tenant's slot. -/
def tenantW : ℕ := 3 * tenantB

/-- **The hand-off's cells** (SW-0i): the carried row's slot, the handle of its `d[0]`, the handle
of the generator rows' targets, the tenants' slots, the positions' slot. -/
def widthB : ℕ :=
  carriedW + handleW + handleW + nSample0 * tenantW + posCells

/-- **The price** (SW-0i): 1,413 cells: 15 (carried `g`, target) + 8 (`d[0]` handle) + 8 (the
generator targets' handle) + 498 (the moment-0 tenant) + 884 (the live positions). -/
theorem widthB_eq : widthB = 1413 := by
  rw [widthB, nSample0_eq, posCells_eq]
  simp only [carriedW, carriedB, handleW, tenantW, tenantB]

/-! ### `d[0]` in Batch's byte form (SW-0f, lead decision 3) -/

/-- **`d[0]` as Batch's blob value**: an array of canonical elements (every word below `P`). The
same term as BX-3's `MaskCarry.CanonArr`, so `MaskCarry.d0Blob : Ledger.BlobFor
MaskCarry.CanonArr` is a `BlobFor CanonD` as it stands (plug it in as `bD`). -/
abbrev CanonD : Type := {v : Array OnBytes.E // ∀ e ∈ v.toList, FlashVerify.Log.canonE e}

/-! ### The fragment as laid -/

/-- **The fragment as the hand-off carries it** (SW-0i). -/
structure FragB where
  /-- the carried row's `g` and target (cells) and its `d[0]` (a blob in Batch's byte form, so a
  `CanonD`); none: no carried row -/
  carried : Option (ℕ × OnBytes.E × CanonD)
  /-- the generator rows' targets (one blob); none: no row -/
  gens : Vector (Option OnBytes.E) nPosRows
  /-- the moment-0 tenants (cells) -/
  sample0 : Vector (Option (ℕ × Bool × Array OnBytes.Row)) nSample0
  /-- the last switch's positions (cells) -/
  positions : Option OnBytes.Positions

/-- The carried row's cell part: `g` and the target. -/
def cellPart (c : ℕ × OnBytes.E × CanonD) : ℕ × OnBytes.E := (c.1, c.2.1)

/-- The new group's message `g`, as the carried row's slot holds it. -/
def FragB.g (b : FragB) : ℕ := (b.carried.map (·.1)).getD 0

/-! ### The stretch tail -/

/-- A run's coefficients with the stretch vector set to `t` (written-out coefficients stay). -/
def coeffsSetTail (t : Array OnBytes.F) : OnBytes.Coeffs → OnBytes.Coeffs
  | .own c => .own c
  | .stretch _ s n => .stretch t s n

def runSetTail (t : Array OnBytes.F) (w : OnBytes.Run) : OnBytes.Run :=
  { w with coeffs := coeffsSetTail t w.coeffs }

/-- **A row with every stretch vector set to `t`.** -/
def setTail (t : Array OnBytes.F) (r : OnBytes.Row) : OnBytes.Row :=
  { r with runs := r.runs.map (runSetTail t) }

/-- **A row without its stretch tail** (the vectors emptied; what a generator row's blob holds). -/
def stripTail (r : OnBytes.Row) : OnBytes.Row := setTail #[] r

theorem runSetTail_twice (t t' : Array OnBytes.F) (w : OnBytes.Run) :
    runSetTail t (runSetTail t' w) = runSetTail t w := by
  obtain ⟨o, p, f, s, c⟩ := w
  cases c <;> rfl

/-- Setting the tail twice is setting it once. -/
theorem setTail_twice (t t' : Array OnBytes.F) (r : OnBytes.Row) :
    setTail t (setTail t' r) = setTail t r := by
  obtain ⟨k, ts, us, rs, fs, tg⟩ := r
  simp only [setTail, Array.map_map, Function.comp_def, runSetTail_twice]

/-- A row whose runs keep their coefficients under `t` is kept by `setTail t`. -/
theorem setTail_of_runs {t : Array OnBytes.F} {r : OnBytes.Row}
    (h : ∀ w ∈ r.runs, runSetTail t w = w) : setTail t r = r := by
  obtain ⟨k, ts, us, rs, fs, tg⟩ := r
  simp only at h
  simp only [setTail, OnBytes.Row.mk.injEq, true_and, and_true]
  exact (Array.map_congr_left (g := id) h).trans (Array.map_id rs)


/-! ### The recipes and the K12 interface -/

/-- **The plan's recipes** (contract 16.2 rule 3; the stored instance is SwitchWidths' `recipesW`):
the carried row from `g`, the claim `c`, `d[0]`, `d[1]` and the target; generator row `k` from `g`,
the positions, `k` and its target (SW-0i: the rest of a generator row is the plan's). -/
structure Recipes where
  carried : ℕ → OnBytes.Form → Array OnBytes.E → Array OnBytes.E → OnBytes.E → OnBytes.Row
  gen : ℕ → Option OnBytes.Positions → ℕ → OnBytes.E → OnBytes.Row

-- `K12RecomputeR` and `K12RecomputeR.AtR` live in `FlashVerify/Lane/Enc/K12Recompute.lean` (same namespace),
-- so K12 consumers need not import this file.

/-- The carried rows of a laid carried part `q` (`g`, target, `d[0]`), rebuilt at the form `c` and
`d[1] = d1`. -/
def carriedRows (P : Recipes) (q : Option (ℕ × OnBytes.E × CanonD)) (c : OnBytes.Form)
    (d1 : Array OnBytes.E) : Vector (Option OnBytes.Row) nCarried :=
  Vector.replicate nCarried (q.map fun x => P.carried x.1 c x.2.2.1 d1 x.2.1)

/-- **The fragment that a laid fragment stands for, at the form `c` and `d[1] = d1`**: the carried
row rebuilt from its parts, `c` and `d1`; each generator row rebuilt from `g`, the positions, its
index and its target. Only the carried row depends on `c`. -/
def FragB.expand (P : Recipes) (c : OnBytes.Form) (d1 : Array OnBytes.E) (b : FragB) : FragW :=
  ⟨carriedRows P b.carried c d1,
    Vector.ofFn fun k => (b.gens[k]).map (P.gen b.g b.positions k),
    b.sample0, b.positions⟩

/-- **`b` expands to `f` at some form that K12's relation accepts** (and K12's `d[1]`): `f` is the
expansion of `b` everywhere, and its carried row holds a form `c` with `R.rel i c`. -/
def FragB.ExpandsR {I : Type} (P : Recipes) (R : K12RecomputeR I) (i : I) (b : FragB) (f : FragW) :
    Prop :=
  ∃ c, R.rel i c ∧ b.expand P c (R.d1 i) = f

/-- **Two fragments agree up to the carried claim's form**: equal group, position rows, tenants and
positions; the carried rows are the recipe's at one common laid part `q` (so the same `g`, target,
`d[0]`) and K12's `d[1]`, with forms `c`, `c'` that K12's relation both accepts. -/
def FragAgreeR {I : Type} (P : Recipes) (R : K12RecomputeR I) (i : I) (f f' : Frag) : Prop :=
  f.group = f'.group ∧ f.position = f'.position ∧ f.sample0 = f'.sample0 ∧
    f.positions = f'.positions ∧
    ∃ (q : Option (ℕ × OnBytes.E × CanonD)) (c c' : OnBytes.Form), R.rel i c ∧ R.rel i c' ∧
      f.carried = (carriedRows P q c (R.d1 i)).toList ∧
      f'.carried = (carriedRows P q c' (R.d1 i)).toList

/-- **Agreement up to the carried form, read on the records**: the two records agree on the group's
position rows, the moment-0 tenants' views and the switch's positions; their carried rows are the
recipe's at one laid part and K12's `d[1]`, with forms that K12's relation accepts. -/
theorem agree_of_fragR {I : Type} {P : Recipes} {R : K12RecomputeR I} {i : I} {N : Numbers}
    {n : Nat} {s t : S} (h : FragAgreeR P R i (frag N n s) (frag N n t)) :
    rowsOf N n .position s = rowsOf N n .position t ∧
      (N.sent n 0).map (tenantView s) = (N.sent n 0).map (tenantView t) ∧
      positionsOf s = positionsOf t ∧
      ∃ (q : Option (ℕ × OnBytes.E × CanonD)) (c c' : OnBytes.Form), R.rel i c ∧ R.rel i c' ∧
        rowsOf N n .carried s = (carriedRows P q c (R.d1 i)).toList ∧
        rowsOf N n .carried t = (carriedRows P q c' (R.d1 i)).toList := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-! ### The layout -/

/-- **A handle from its 8 limb cells**: 4 little-endian bytes a limb. (The writer's circuit
range-checks every limb to 32 bits, contract 16.6's layout rule: one digest, one spelling.) -/
def handleOf (v : Vector (F Contract.P) handleW) : ByteArray :=
  ⟨(v.toList.flatMap fun c => (List.range 4).map fun j => UInt8.ofNat (c.val / 256 ^ j)).toArray⟩

/-- **The layout**: the cells `x` lay `b` when they are, in this order, the carried row's slot
(`g` and the target), the handle of its `d[0]` (hash `H`, Batch's byte form `bD`), the handle of
the generator rows' targets (byte form `bT`), the tenants' slots, the positions' slot. -/
def LaidB (H : CutHashI) (bD : BlobFor CanonD) (bT : BlobFor (Vector (Option OnBytes.E) nPosRows))
    (x : fields widthB (F Contract.P)) (b : FragB) : Prop :=
  ∃ (h0 h1 : Vector (F Contract.P) handleW),
    Vector.toList x = slotList carriedW (b.carried.map cellPart) ++ h0.toList ++ h1.toList ++
      b.sample0.toList.flatMap (slotList tenantW) ++ slotList posCells b.positions ∧
    (∀ c, b.carried = some c → handleOf h0 = bD.handle H c.2.2) ∧
    handleOf h1 = bT.handle H b.gens

/-- Every item laid as cells fits its slot. -/
def Fits (b : FragB) : Prop :=
  nCells (b.carried.map cellPart) ≤ carriedW ∧ (∀ x ∈ b.sample0.toList, nCells x ≤ tenantW) ∧
    nCells b.positions ≤ posCells

theorem flatMap_vec_length {α : Type} {n : ℕ} :
    ∀ l : List (Vector α n), (l.flatMap Vector.toList).length = l.length * n
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, Vector.length_toList, flatMap_vec_length l,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem flatMap_vec_inj {α : Type} {n : ℕ} : ∀ {l l' : List (Vector α n)}, l.length = l'.length →
    l.flatMap Vector.toList = l'.flatMap Vector.toList → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l, b :: l', hl, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [Vector.toList_inj.1 h1, flatMap_vec_inj (by simpa using hl) h2]

/-- **The layout is one to one up to a collision** (the blob analogue of SW-0b's `cellsW_inj`): two
fitting fragments laid by the same cells are equal, or `H` has a collision. -/
theorem laidB_inj (H : CutHashI) (bD : BlobFor CanonD)
    (bT : BlobFor (Vector (Option OnBytes.E) nPosRows)) {x : fields widthB (F Contract.P)}
    {b b' : FragB}
    (hb : Fits b) (hb' : Fits b') (h : LaidB H bD bT x b) (h' : LaidB H bD bT x b') :
    b = b' ∨ H.Collision := by
  by_cases hc : H.Collision
  · exact Or.inr hc
  refine Or.inl ?_
  obtain ⟨h0, h1, hx, hd, hg⟩ := h
  obtain ⟨h0', h1', hx', hd', hg'⟩ := h'
  have hl := hx.symm.trans hx'
  obtain ⟨hl, e5⟩ := List.append_inj hl (by simp only [List.length_append, Vector.length_toList,
    slotList_length, slots_length])
  obtain ⟨hl, e4⟩ := List.append_inj hl (by simp only [List.length_append, Vector.length_toList,
    slotList_length])
  obtain ⟨hl, e3⟩ := List.append_inj hl (by simp only [List.length_append, Vector.length_toList,
    slotList_length])
  obtain ⟨e1, e2⟩ := List.append_inj hl (by simp only [slotList_length])
  obtain ⟨ca, ge, sa, po⟩ := b
  obtain ⟨ca', ge', sa', po'⟩ := b'
  obtain ⟨hb1, hb2, hb3⟩ := hb
  obtain ⟨hb1', hb2', hb3'⟩ := hb'
  have k2 : h0 = h0' := Vector.toList_inj.1 e2
  have k3 : h1 = h1' := Vector.toList_inj.1 e3
  have k4 : sa = sa' := Vector.toList_inj.1 (slots_inj (by simp) hb2 hb2' e4)
  have k5 : po = po' := slotList_inj hb3 hb3' e5
  have k1 : ca.map cellPart = ca'.map cellPart := slotList_inj hb1 hb1' e1
  subst k2 k3 k4 k5
  have kc : ca = ca' := by
    cases ca with
    | none =>
      cases ca' with
      | none => rfl
      | some c' => simp at k1
    | some c =>
      cases ca' with
      | none => simp at k1
      | some c' =>
        obtain ⟨g, t, d⟩ := c
        obtain ⟨g', t', d'⟩ := c'
        simp only [Option.map_some, Option.some.injEq, cellPart, Prod.mk.injEq] at k1
        obtain ⟨rfl, rfl⟩ := k1
        rcases bD.eq_or_collision H ((hd _ rfl).symm.trans (hd' _ rfl)) with e | e
        · have e' : d = d' := e
          rw [e']
        · exact absurd e hc
  have kg : ge = ge' := by
    rcases bT.eq_or_collision H (hg.symm.trans hg') with e | e
    · exact e
    · exact absurd e hc
  rw [kc, kg]

/-- **Equal cells give fragments that agree up to the carried form, or a collision** (at numbers
with the stored values; SW-0j): two records whose fixed-width fragments expand, at forms that K12's
relation accepts at the same input `i`, from fitting fragments laid by the same cells. -/
theorem frag_of_cellsW {N : Numbers} (hg : N.groupAt nSeg = nSeg)
    (hc : N.rowsAt nSeg .carried = (0, nCarried)) (hp : N.rowsAt nSeg .position = (nCarried, nPosRows))
    (hs : N.sent nSeg 0 = sent0W) (H : CutHashI) (bD : BlobFor CanonD)
    (bT : BlobFor (Vector (Option OnBytes.E) nPosRows)) {I : Type} (P : Recipes)
    (R : K12RecomputeR I) (i : I)
    {x : fields widthB (F Contract.P)} {b b' : FragB} {s t : S} (hb : Fits b)
    (hb' : Fits b')
    (hx : LaidB H bD bT x b) (hx' : LaidB H bD bT x b') (es : b.ExpandsR P R i (fragW s))
    (et : b'.ExpandsR P R i (fragW t)) :
    FragAgreeR P R i (frag N nSeg s) (frag N nSeg t) ∨ H.Collision := by
  rcases laidB_inj H bD bT hb hb' hx hx' with e | e
  · subst e
    obtain ⟨c, hrc, es⟩ := es
    obtain ⟨c', hrc', et⟩ := et
    left
    rw [← toFrag_fragW hg hc hp hs s, ← toFrag_fragW hg hc hp hs t, ← es, ← et]
    exact ⟨rfl, rfl, rfl, rfl, b.carried, c, c', hrc, hrc', rfl, rfl⟩
  · exact Or.inr e

/-- **At the stored files** (upstream's `AtWritten`, `LaidAt` in scope): equal cells give fragments
at the live numbers `P5J.At.N Zp cF` that agree up to the carried form, or a collision of `H`. -/
theorem frag_of_cellsW_stored {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {r : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : VerifiableInference.Desc.Chain P5J.TS ProofFile.Cl}
    (hW : VerifierAndGoals.InScope Z = true)
    (L : P5J.LaidAt OnBytes.secondHashFunction Z.pol Z.lay Z.KL D r Zp Np cF)
    (A : K2Ties.AtWritten Zp cF) (H : CutHashI) (bD : BlobFor CanonD)
    (bT : BlobFor (Vector (Option OnBytes.E) nPosRows)) {I : Type} (P : Recipes)
    (R : K12RecomputeR I) (i : I)
    {x : fields widthB (F Contract.P)} {b b' : FragB} {s t : S} (hb : Fits b)
    (hb' : Fits b')
    (hx : LaidB H bD bT x b) (hx' : LaidB H bD bT x b') (es : b.ExpandsR P R i (fragW s))
    (et : b'.ExpandsR P R i (fragW t)) :
    FragAgreeR P R i (frag (P5J.At.N Zp cF) nSeg s) (frag (P5J.At.N Zp cF) nSeg t) ∨
      H.Collision :=
  have hn := stored_numbers hW L A
  frag_of_cellsW hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 H bD bT P R i hb hb' hx hx' es et

/-! ### The cell items fit: numbers below 2^64 and the shape -/

/-- **A laid fragment within the table**: `g` below 2^64; every tenant's number below 2^64 and at
most `tenantB` of them; the positions of the stored size. -/
structure FitsShape (b : FragB) : Prop where
  carried : ∀ c, b.carried = some c → c.1 < 2 ^ 64
  small_t : ∀ x ∈ b.sample0.toList, Small x
  tenant : ∀ x ∈ b.sample0.toList, (Ser.enc x).length ≤ tenantB
  pos : ∀ p, b.positions = some p → PosOk p

theorem carried_fits {c : Option (ℕ × OnBytes.E × CanonD)}
    (h : ∀ c', c = some c' → c'.1 < 2 ^ 64) : nCells (c.map cellPart) ≤ carriedW := by
  cases c with
  | none =>
    have e : (([0] : List ℕ).flatMap natCells) = [0] := by
      simp only [List.flatMap_cons, natCells_zero, List.flatMap_nil, List.append_nil]
    show (([0] : List ℕ).flatMap natCells).length ≤ 3 * 5
    rw [e]
    decide
  | some c' =>
    obtain ⟨g, ⟨a, b, d⟩, e⟩ := c'
    have hg : g < 2 ^ 64 := h _ rfl
    have hs : Small (some (g, (⟨a, b, d⟩ : OnBytes.E)) : Option (ℕ × OnBytes.E)) := by
      intro x hx
      change x ∈ [1, g, a.toNat, b.toNat, d.toNat] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · exact hg
      · exact a.toNat_lt
      · exact b.toNat_lt
      · exact d.toNat_lt
    have hl := nCells_le hs
    have e5 : (Ser.enc (some (g, (⟨a, b, d⟩ : OnBytes.E)) : Option (ℕ × OnBytes.E))).length = 5 :=
      rfl
    rw [e5] at hl
    exact hl

/-- **The table's widths fit**: `FitsShape` gives `Fits`. -/
theorem fits_of_shape {b : FragB} (h : FitsShape b) : Fits b :=
  ⟨carried_fits h.carried,
    fun x hx => (nCells_le (h.small_t x hx)).trans (Nat.mul_le_mul_left _ (h.tenant x hx)),
    posFits h.pos⟩

/-! ## Size facts (not carried; see contract 17)

SW-0g/0h's exact-replay history (lead's option A), kept as proved size facts for Batch's Δ_i and
Prox's K12 (contract 17 moved the earlier positions and seeds into Batch's per-link delta blobs, and
`c`, `d[1]` out of the switch fragment). `HistB` stays a standalone type: Prox's K12-C internal cut
reuses its encoding. `widthA sW pW` is option A's hand-off width as SW-0g/0h laid it (the history
plus SW-0e's layout with one handle a generator row), `widthA_eq : widthA sW pW = 13042 + sW + pW`;
SwitchWidths section 9 prices the seeds (`seedW_eq = 6078`, `widthA_seed`). -/

/-- Cells per closing: χ, ε and at most 13 fold challenges γ, three cells an element of E (Batch's
FV-1 `Closing.cells = 3 · (2 + k)`, `cells_le`; the link groups have k ≤ 10). -/
def closingW : ℕ := 3 * (2 + 13)

theorem closingW_eq : closingW = 45 := by decide

/-- **The challenge history's cells**: one closing per link before the last switch. -/
def histW : ℕ := nSeg * closingW

theorem histW_eq : histW = 1125 := by
  show nSeg * closingW = 1125
  rw [nSeg_eq, closingW_eq]

/-- **The earlier switches' positions** (SW-0g, lead's option A: exact replay): switches 1 … 24,
each in draw order with duplicates, one cell a position (below 2^32), padded to `nPos = 219` a link.
(Prox K12-6d `K12Replay`: `24 · 219`.) -/
def prevPosW : ℕ := (nSeg - 1) * nPos

theorem prevPosW_eq : prevPosW = 5256 := by
  rw [prevPosW, nSeg_eq, nPos_eq]

/-- **The bounded part of `c`'s input history**: the closings and the earlier positions. Prox K12-6d
(`K12Replay`) counts the first chain before switch 25 as `6381 = 25 · 45 + 24 · 219`. -/
theorem histPre_eq : histW + prevPosW = 6381 := by
  rw [histW_eq, prevPosW_eq]

/-- **`c`'s input history, as cells** (SW-0g; K12-6c/6d's input table; not carried since SW-0i), in
this order:
* `closings`: χ, ε, γ of every closing before the last switch (`histW`);
* `prevPos`: every earlier switch's positions (`prevPosW`);
* `seeds`: the SEND sample seeds `(z, β)` of every sample row that feeds a batch, kept samples
  included, each distinct shared seed once, `3 · (|z| + 1)` cells a seed (SwitchWidths'
  `seedW_eq : seedW = 6078`);
* `prod`: the producers' row-coefficient recipes and kept forms (open at SW-0h: the door rows'
  coefficients come from the links' own checks, SwitchWidths' `plan_before`). -/
structure HistB (sW pW : ℕ) where
  closings : Vector (F Contract.P) histW
  prevPos : Vector (F Contract.P) prevPosW
  seeds : Vector (F Contract.P) sW
  prod : Vector (F Contract.P) pW

/-- The history's cells, in the order of the fields. -/
def HistB.cells {sW pW : ℕ} (h : HistB sW pW) : List (F Contract.P) :=
  h.closings.toList ++ h.prevPos.toList ++ h.seeds.toList ++ h.prod.toList

theorem HistB.cells_length {sW pW : ℕ} (h : HistB sW pW) :
    h.cells.length = histW + prevPosW + sW + pW := by
  simp only [HistB.cells, List.length_append, Vector.length_toList]

/-- The history's cells are one to one. -/
theorem HistB.cells_inj {sW pW : ℕ} {h h' : HistB sW pW} (e : h.cells = h'.cells) : h = h' := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', c', d'⟩ := h'
  simp only [HistB.cells] at e
  obtain ⟨e, e4⟩ := List.append_inj e (by simp only [List.length_append, Vector.length_toList])
  obtain ⟨e, e3⟩ := List.append_inj e (by simp only [List.length_append, Vector.length_toList])
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [Vector.length_toList])
  rw [Vector.toList_inj.1 e1, Vector.toList_inj.1 e2, Vector.toList_inj.1 e3,
    Vector.toList_inj.1 e4]

/-- **Option A's hand-off width** (SW-0g/0h, not carried): the history, the carried row's slot, its
`d[0]` handle, one handle a generator row, the tenants' slots, the positions' slot. -/
def widthA (sW pW : ℕ) : ℕ :=
  histW + prevPosW + sW + pW + carriedW + handleW + nPosRows * handleW + nSample0 * tenantW +
    posCells

/-- **Option A's price** (SW-0g): `13042 + sW + pW` cells (SW-0e's 7786 plus the earlier
positions' 5256). -/
theorem widthA_eq (sW pW : ℕ) : widthA sW pW = 13042 + sW + pW := by
  rw [widthA, histW_eq, prevPosW_eq, nPosRows_eq, nSample0_eq, posCells_eq]
  simp only [carriedW, carriedB, handleW, tenantW, tenantB] <;> omega

end FlashVerify.Lane.Enc.SwitchState
