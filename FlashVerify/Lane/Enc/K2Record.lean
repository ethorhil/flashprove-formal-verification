import FlashVerify.Lane.Enc.SendCircuit
import FlashVerify.Serial.First
import FlashVerify.Serial.Cells
import FlashVerify.Contract.Blob
import FlashVerify.Lane.Enc.K2ChunkCells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cs: the carried-state record layout of chunk A (the record blob `bf` and its validity row `RV`)

K2-C's rounds and close chunks take the record as a `K2ChunkCells.RecForm H S` (`bf`, cells one to
one up to a collision of `H`, which the rounds row hashes into the cut's record handle) and the
entry takes a validity row `RV` on the record's `Lr` cells whose spec gives a record with those
cells (`hRV`). Sections 1-3: a strict layout (`RecForm.ofBlob` of `Layout.blob`), with `hRV` proved.
Section 4: the record with blobs (SW-0b/0c: `d[0]` and the generator rows behind handles,
`Parts.form`, now in `Contract/BlobParts.lean`, re-exported); chunks after the run's first need no
`hRV` (lead 4.7).

* **`Layout S n`**: a canonical layout of `n` cells — an encoder `enc`, a decoder `dec`, a validity
  predicate `Ok` on the cells, and the round trip `enc (dec v) = v` on valid cells.
* **`Layout.blob`**: the record blob. A record the layout spells (`dec (enc s) = s`, tested on
  `Ser` encodings, so it is computable) has its `n` layout cells; any other record has `n + 1`
  zeros and its `Serial.cellsOf` form (the existing injective `First.S` serializer) — longer than
  `n`, so never confused with a layout. One to one on every record (`cells_inj`), with no hash
  inside (`BlobFor` asks for an injection; see the lane note on why the blob handles of SW-0b/0c
  cannot sit inside it). **`cells_dec`**: valid cells are the cells of the record they decode to;
  **`exists_cells`** is the entry's `hRV`.
* **`RV n`**: the validity row: every cell is below `2^32` (`rangeCheck 32`, no lookups, no pushes:
  **`rv_guar`**, **`rv_req`**; spec `InRange`, sound and complete).
* **The K2 record view on `First.S`** (`view b`): six number fields, in this order:
  `roots`, `rowsOwed` (`0` none, `n + 1` some `n`: an option as one cell, no tag cell), the frame's
  `group` (G35 at a link), `link`, `moment`, and the chain check's `moments`. Every other part of the
  record is the plan's base record `b` (a parameter). `get_put`: the fields read back. `bf b`,
  `hRV b`, and the cells the rounds row reads: `iR = 0` (roots), `iS = 1` (the settled cell: `1` is
  `some 0`, which `noneWaits` accepts), `iG = 2` (group), with `rootsOf`/`settledOf`/`grpOf` read from
  the cells (`hRt`, `hSt`, `hGt` hold by definition) and their meaning on a decoded record
  (`rootsOf_dec`, `noneWaits_of_settled`, `grpOf_dec`).
-/

namespace FlashVerify.Lane.Enc.K2Record

open FlashVerify.Contract
open FlashVerify.Pilot (Ser)
open FlashVerify.Lane.Enc.Send (p32)

/-! ## 1. A canonical layout as a blob -/

/-- **A canonical layout of `n` cells**: valid cells decode, and encode back to themselves. -/
structure Layout (S : Type) (n : ℕ) where
  enc : S → Vector (F P) n
  dec : Vector (F P) n → S
  Ok : Vector (F P) n → Prop
  enc_dec : ∀ v, Ok v → enc (dec v) = v

namespace Layout

variable {S : Type} [Ser S] {n : ℕ} (L : Layout S n)

/-- The record is one the layout spells (tested on `Ser` encodings). -/
def Canon (s : S) : Bool := Ser.enc (L.dec (L.enc s)) == Ser.enc s

theorem canon_iff (s : S) : L.Canon s = true ↔ L.dec (L.enc s) = s := by
  unfold Canon
  rw [beq_iff_eq]
  exact ⟨fun h => Ser.enc_inj h, fun h => by rw [h]⟩

/-- **The record's cells**: the layout's `n` cells, or (a record it does not spell) `n + 1` zeros
and the record's `Serial.cellsOf` form. -/
def cells (s : S) : List (F P) :=
  if L.Canon s then (L.enc s).toList else List.replicate (n + 1) 0 ++ Serial.cellsOf s

theorem cells_inj : Function.Injective L.cells := by
  intro a b h
  unfold cells at h
  by_cases ha : L.Canon a = true <;> by_cases hb : L.Canon b = true
  · rw [if_pos ha, if_pos hb] at h
    have e : L.enc a = L.enc b := Vector.toList_inj.1 h
    rw [← (L.canon_iff a).1 ha, ← (L.canon_iff b).1 hb, e]
  · rw [if_pos ha, if_neg hb] at h
    have := congrArg List.length h
    simp only [Vector.length_toList, List.length_append, List.length_replicate] at this
    omega
  · rw [if_neg ha, if_pos hb] at h
    have := congrArg List.length h
    simp only [Vector.length_toList, List.length_append, List.length_replicate] at this
    omega
  · rw [if_neg ha, if_neg hb] at h
    exact Serial.cellsOf_inj (List.append_cancel_left h)

/-- **The record blob** of the layout. -/
def blob : Ledger.BlobFor S := ⟨L.cells, L.cells_inj⟩

/-- A record the layout spells has its layout cells. -/
theorem cells_canon {s : S} (h : L.dec (L.enc s) = s) : L.blob.cells s = (L.enc s).toList := by
  show L.cells s = _
  unfold cells
  rw [if_pos ((L.canon_iff s).2 h)]

/-- **Valid cells are the cells of the record they decode to.** -/
theorem cells_dec (v : Vector (F P) n) (h : L.Ok v) : L.blob.cells (L.dec v) = v.toList := by
  rw [L.cells_canon (by rw [L.enc_dec v h]), L.enc_dec v h]

/-- **The entry's `hRV`**: valid cells are some record's cells. -/
theorem exists_cells (v : Vector (F P) n) (h : L.Ok v) : ∃ s, L.blob.cells s = v.toList :=
  ⟨_, L.cells_dec v h⟩

/-- A record the layout spells has `n` cells. -/
theorem length_canon {s : S} (h : L.dec (L.enc s) = s) : (L.blob.cells s).length = n := by
  rw [L.cells_canon h, Vector.length_toList]

end Layout

/-! ## 2. The validity row: every cell below `2^32` -/

/-- Every cell is below `2^32`. -/
def InRange {n : ℕ} (v : Vector (F P) n) : Prop := ∀ j : Fin n, v[j.val].val < 2 ^ 32

def rvMain (n : ℕ) (x : Var (fields n) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach x fun c => Gadgets.ToBits.rangeCheck 32 p32 c

instance rvElaborated (n : ℕ) : ElaboratedCircuit (F P) (fields n) unit (rvMain n) := by
  elaborate_circuit

/-- **The record validity row** (`32 · n` bit cells): every record cell is below `2^32`. -/
def RV (n : ℕ) : FormalAssertion (F P) (fields n) where
  main := rvMain n
  Spec v := InRange v
  soundness := by
    circuit_proof_start [rvMain, Gadgets.ToBits.rangeCheck]
    intro j
    have e := h_input
    subst e
    simpa using h_holds j
  completeness := by
    circuit_proof_start [rvMain, Gadgets.ToBits.rangeCheck]
    intro j
    have e := h_input
    subst e
    simpa using h_spec j

theorem rv_spec (n : ℕ) (v : fields n (F P)) : (RV n).Spec v ↔ InRange v := Iff.rfl

theorem rv_assume (n : ℕ) (v : fields n (F P)) : (RV n).Assumptions v := trivial

/-- **No lookups** (`hRVg`). -/
theorem rv_guar (n : ℕ) : (RV n).channelsWithGuarantees = [] := rfl

/-- **No pushes** (`hRVr`). -/
theorem rv_req (n : ℕ) : (RV n).channelsWithRequirements = [] := rfl

/-! ## 3. The K2 record view on `First.S` -/

section View

open VerifiableInference.Desc.First (S)

/-- An option of a number as one cell value: `0` none, `n + 1` some `n`. -/
def optEnc : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

def optDec : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

theorem optEnc_optDec (n : ℕ) : optEnc (optDec n) = n := by cases n <;> rfl

/-- The number of record cells. -/
abbrev nRec : ℕ := 6

/-- **The record's fields**, in layout order: roots, rows owed, the frame's group, link, moment,
the chain check's moments. -/
def get (s : S) : Vector ℕ nRec :=
  #v[s.roots, optEnc s.rowsOwed, s.check.frame.group, s.check.frame.link, s.check.frame.moment,
    s.check.moments]

/-- The base record `b` with the fields `f`. -/
def put (b : S) (f : Vector ℕ nRec) : S :=
  { b with
    roots := f[0]
    rowsOwed := optDec f[1]
    check := { b.check with
      frame := { b.check.frame with group := f[2], link := f[3], moment := f[4] }
      moments := f[5] } }

/-- **The fields read back.** -/
theorem get_put (b : S) (f : Vector ℕ nRec) : get (put b f) = f := by
  apply Vector.ext
  intro i hi
  have hi6 : i < 6 := hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [get, put, optEnc_optDec]

/-- **The K2 record view**: the fields as cells over the base record `b`. -/
def view (b : S) : Layout S nRec where
  enc s := (get s).map fun n => ((n : ℕ) : F P)
  dec v := put b (v.map (·.val))
  Ok := InRange
  enc_dec v _ := by
    show (get (put b (v.map (·.val)))).map (fun n => ((n : ℕ) : F P)) = v
    rw [get_put]
    apply Vector.ext
    intro i hi
    simp

/-- **The K2 record blob** (`bf`). -/
def bf (b : S) : Ledger.BlobFor S := (view b).blob

/-- **The entry's `hRV`** at `RV`. -/
theorem hRV (b : S) : ∀ r : fields nRec (F P), (RV nRec).Spec r → ∃ s, (bf b).cells s = r.toList :=
  fun r h => (view b).exists_cells r h

/-- The record decoded from valid cells has those cells. -/
theorem bf_dec (b : S) (v : Vector (F P) nRec) (h : InRange v) :
    (bf b).cells ((view b).dec v) = v.toList := (view b).cells_dec v h

/-! ### The cells the rounds row reads -/

/-- The roots cell. -/
abbrev iR : Fin nRec := 0
/-- The settled cell (S4: `1` is `rowsOwed = some 0`). -/
abbrev iS : Fin nRec := 1
/-- The group cell (G35 at a link). -/
abbrev iG : Fin nRec := 2

/-- The roots, read from the cells. -/
def rootsOf (b : S) (s : S) : ℕ := (((bf b).cells s).getD iR.val 0).val
/-- Settled, read from the cells. -/
def settledOf (b : S) (s : S) : Bool := decide (((bf b).cells s).getD iS.val 0 = 1)
/-- The group, read from the cells. -/
def grpOf (b : S) (s : S) : ℕ := (((bf b).cells s).getD iG.val 0).val

theorem hRt (b : S) : ∀ s, (((bf b).cells s).getD iR.val 0).val = rootsOf b s := fun _ => rfl
theorem hSt (b : S) : ∀ s, ((bf b).cells s).getD iS.val 0 = 1 → settledOf b s = true :=
  fun _ h => decide_eq_true h
theorem hGt (b : S) : ∀ s, (((bf b).cells s).getD iG.val 0).val = grpOf b s := fun _ => rfl

theorem cell_dec (b : S) (v : Vector (F P) nRec) (h : InRange v) (j : Fin nRec) :
    ((bf b).cells ((view b).dec v)).getD j.val 0 = v[j.val] := by
  rw [bf_dec b v h, List.getD_eq_getElem _ _ (by simp), Vector.getElem_toList]

/-- On a decoded record the roots cell is its roots. -/
theorem rootsOf_dec (b : S) (v : Vector (F P) nRec) (h : InRange v) :
    rootsOf b ((view b).dec v) = ((view b).dec v).roots := by
  unfold rootsOf
  rw [cell_dec b v h iR]
  simp [view, put]

/-- On a decoded record a settled cell `1` means no rows are owed (`noneWaits`). -/
theorem noneWaits_of_settled (b : S) (v : Vector (F P) nRec) (h : InRange v)
    (hs : settledOf b ((view b).dec v) = true) : ((view b).dec v).noneWaits = true := by
  unfold settledOf at hs
  rw [cell_dec b v h iS] at hs
  have h1 : v[1] = 1 := of_decide_eq_true hs
  have hv : v[1].val = 1 := by rw [h1]; exact ZMod.val_one P
  simp only [view, put, VerifiableInference.Desc.First.S.noneWaits, Vector.getElem_map, hv]
  rfl

/-- On a decoded record the group cell is the frame's group. -/
theorem grpOf_dec (b : S) (v : Vector (F P) nRec) (h : InRange v) :
    grpOf b ((view b).dec v) = ((view b).dec v).check.frame.group := by
  unfold grpOf
  rw [cell_dec b v h iG]
  simp [view, put]
  rfl

end View


/-! ## 4. The record with blobs (SW-0b/0c): core cells and blob handles

The carried record as K2's cut relation takes it (`K2ChunkCells.RecForm`, one to one up to a
collision): the `d[0]` handle (one blob: Batch's `d0Blob` over `CanonArr`, BX-3 M1, lane/batch
691e3d6, not on this branch, so both are parameters with Batch's names), one handle per generator
row (a blob each), then the core cells (strictly one to one with the blobs' values: `inj`). Each
handle is the 32 byte cells of the blob's hash (`byteCells`). **`Parts.bind`**: equal cells give the
same record or a collision (`BlobFor.eq_or_collision` per blob). **`Parts.form`** is the `RecForm`
the rounds and close chunks take; `Parts.cells_d0` / `Parts.cells_core` say where each part sits.
(Moved to `Contract/BlobParts.lean`.)
-/

-- `Parts` and its lemmas now live in `Contract/BlobParts.lean`; re-exported here.
export FlashVerify.Contract (Parts length_flatten_ofFn flatten_ofFn_inj)

end FlashVerify.Lane.Enc.K2Record
