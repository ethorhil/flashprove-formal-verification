import FlashVerify.Lane.Batch.FormRecipe
import FlashVerify.Lane.Batch.K13Pile
import FlashVerify.Contract.Blob

/-!
# K10-C: the per-link delta blob Δ_i (contract 17)

Upstream (read-only, pinned `9e2bdd8f`): `OnBytes/Iop/Tensor.lean` (`Tensor.fixLow`, `Form.plus`,
`Form.scale`, `Form.fixLow`, `Form.fixLowPlain`, `mergeEntries`, `Form.entry`),
`OnBytes/Iop/FixLaws.lean` (`Form.fixLow_val`, `Form.fixLowPlain_val`, `entSum_mergeEntries`,
`lowSum`, `fixPairs_drop`, `denseIndex_lt`), `OnBytes/Iop/TensorLaws.lean` (`Form.entry_val`,
`Tensor.entry_val`, `Form.entry_scale`), `OnBytes/Iop/Fold.lean` (`foldOutput`:
`c := row.c.fixLow gamma eps`, `kept := row.kept.map (·.c.scale factor)`).

**The next closing does not fold the door slices** (docs/lane-notes/K10-delta.md §1): a link's
switch target has `main := {bits := 0}` (`OnBytes/Iop/Req.lean:97-99`). `sliceOf_fixLow_uncut`: a
fold that cuts no dense variable keeps the slice. So Δ_i keeps whole slices.

**Kept forms have door parts** (K10-delta.md §5, upstream trace): a link's own messages with
`life > 0` join its group as kept (`Req.lean:303`), the link's one equation has terms on every
listed array (`OnBytes/Model/Trees.lean:437-442`), and a term on a kept member goes into its kept
form (`Ground.lean:1213-1215`). So Δ_i has a **kept section**: one section per kept form of the
closing's output (`DeltaI.kept`, `DeltaKeptSpec`, `delta_of_closing_kept`).

**Section 1, `fixLow` by value.** `fixLow_split_val`, `fixLow_plus_val`, `fixLow_scale_val`,
`fixLow_addForm_val`; `fixLow_uncut` / `sliceOf_fixLow_uncut`.

**Section 2, the folded-slice format.** `DeltaT`, `DeltaRaw`, `ofTensor` / `ofForm`,
`entry_ofTensor` / `entry_ofForm` (equal entries in `E`), `ok_ofTensor`, `fixOk_ofForm`.

**Section 3, the blob.** `deltaTC`, `deltaRawC`; `DeltaI` = the `c` section `raw` and the kept
section `kept`, both canonical; `DeltaI.blob` (one to one), `delta_read`. Cells: `blob_cells` =
`deltaCells raw + keptCells kept`.

**Section 4, plan-fixed layout (Fable 5.2 F7).** A plan gives each section's slots (`TSlot`: pairs,
dense variables) and its number of single entries (`SecPlan`). The writer pads: a missing tensor is
a zero tensor in its slot, the entries are filled up with `(0, 0)` (`DeltaRaw.pad`). `fits_pad`:
the padded section fits the plan; `cells_of_fits`: then its cells are `planCells`, a function of
the plan only; `blob_cells_plan` for the whole blob. `entry_pad_val`: padding reads as 0.
`canon_pad`: the padded section is canonical (so its encoding is one to one, `DeltaI.blob`).
`fixOk_pad`: later folds' premise holds on the padded form. The `c` section's entries are folded
one by one and **not merged** (`foldEs`), so their count is the door part's, a plan number;
`entry_foldSec_val` (via `entSum_mergeEntries`) shows they read as `Form.fixLow`'s merged ones.

**Section 5, the specs, by value.** **`DeltaSpec δ D γ ε`**: Δ's `c` section reads, under every
reading, entrywise as `D.fixLow γ ε`. **`DeltaKeptSpec δ Dk x`**: kept section `i` reads as
`Dk[i].scale x`. The writer's value **`DeltaI.ofPad`** meets both (`deltaSpec_ofPad`,
`deltaKeptSpec_ofPad`) and fits the plan (`fits_ofPad`). **`delta_of_closing`**: the closing's
output `c` reads as `R.fixLow γ ε` plus Δ's `c` section; **`delta_of_closing_kept`**: output kept
form `i` reads as `R_i.scale factor` plus kept section `i`. `delta_of_closing_read`: through a
handle, or a collision.

**Section 6, the cells by kind** (`deltaTCells_split`, `slotCells_split`, `dense_pairs_one`).

Not here: the writer circuit, the concrete `CSplit` of the batched row and of each kept form, the
canonicity of concrete door slices (`ofPad`'s premise), positions and seeds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10Delta

open OnBytes
open OnBytes.Model (Reading)
open FlashVerify.Contract
open FlashVerify.Log (canonE cellsE)
open FlashVerify.Lane.Batch (Codec)
open FlashVerify.Lane.Batch.K13Pile (natC prodC listC isoC encL_length encL_length_const e_length)

/-! ## 1. `fixLow` by value -/

/-- Upstream's premise of `Form.fixLow_val`: every tensor has at least `|g|` variables and is in
order. -/
def FixOk (g : List E) (f : Form) : Prop := ∀ v ∈ f.tensors, g.length ≤ v.vars ∧ v.InOrder

theorem fixOk_plus {g : List E} {f f' : Form} (h : FixOk g f) (h' : FixOk g f') :
    FixOk g (f.plus f') := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · exact h' v hv
  · exact h v hv

theorem fixOk_scale {g : List E} {f : Form} (h : FixOk g f) (x : E) : FixOk g (f.scale x) := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h1, h2⟩ := h w hw
  exact ⟨by rw [Tensor.vars_scale]; exact h1, h2.scale x⟩

section Val

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **`fixLow` of a sum by value**: if `c` reads entrywise as `R + D`, so does its fold. -/
theorem fixLow_split_val (c R D : Form) (g : List E) (times : E) (hc : FixOk g c) (hR : FixOk g R)
    (hD : FixOk g D) (hs : ∀ j, ρ.val (c.entry j) = ρ.val (R.entry j) + ρ.val (D.entry j))
    (p : Nat) :
    ρ.val ((c.fixLow g times).entry p) =
      ρ.val ((R.fixLow g times).entry p) + ρ.val ((D.fixLow g times).entry p) := by
  rw [Form.fixLow_val ρ c g times hc, Form.fixLow_val ρ R g times hR,
    Form.fixLow_val ρ D g times hD, ← add_mul, ← lowSum_add]
  congr 1
  congr 1
  funext j
  exact hs j

/-- **`fixLow_plus_val`** (contract 17): `fixLow` distributes over `Form.plus` by value. -/
theorem fixLow_plus_val (f f' : Form) (pts : List E) (times : E) (hf : FixOk pts f)
    (hf' : FixOk pts f') (p : Nat) :
    ρ.val (((f.plus f').fixLow pts times).entry p) =
      ρ.val ((f.fixLow pts times).entry p) + ρ.val ((f'.fixLow pts times).entry p) :=
  fixLow_split_val ρ _ f f' pts times (fixOk_plus hf hf') hf hf'
    (fun j => Form.entry_plus ρ f f' j) p

/-- `fixLow` commutes with `Form.scale` by value. -/
theorem fixLow_scale_val (f : Form) (x : E) (pts : List E) (times : E) (hf : FixOk pts f)
    (p : Nat) :
    ρ.val (((f.scale x).fixLow pts times).entry p) =
      ρ.val ((f.fixLow pts times).entry p) * ρ.val x := by
  rw [Form.fixLow_val ρ _ pts times (fixOk_scale hf x), Form.fixLow_val ρ f pts times hf]
  have e : (fun j => ρ.val ((f.scale x).entry j)) = fun j => ρ.val (f.entry j) * ρ.val x :=
    funext fun j => Form.entry_scale ρ f x j
  rw [e, lowSum_mul]
  ring

/-- `fixLow` of `f.addForm f' x` by value. -/
theorem fixLow_addForm_val (f f' : Form) (x : E) (pts : List E) (times : E) (hf : FixOk pts f)
    (hf' : FixOk pts f') (p : Nat) :
    ρ.val (((f.addForm f' x).fixLow pts times).entry p) =
      ρ.val ((f.fixLow pts times).entry p) + ρ.val ((f'.fixLow pts times).entry p) * ρ.val x := by
  rw [Form.addForm, fixLow_plus_val ρ f _ pts times hf (fixOk_scale hf' x),
    fixLow_scale_val ρ f' x pts times hf']

end Val

/-- A fold that cuts no dense variable keeps the tensor's stored vector and its start. -/
theorem fixLow_uncut (v : Tensor) (g : List E) (h : v.sliceIsCut g.length = false) :
    (v.fixLow g).values = v.values ∧ (v.fixLow g).first = v.first ∧
      (v.fixLow g).denseVars = v.denseVars.map (· - g.length) := by
  unfold Tensor.fixLow
  rw [if_neg (by simp [h])]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 2. The folded-slice format -/

/-- **One tensor of Δ**: scalar, pairs, dense variables, and its slice: exactly the `2^#dense`
entries that the tensor reads (none if it has no dense variable). -/
structure DeltaT where
  scalar : E
  pairs : List (E × E)
  dense : List Nat
  slice : List E

/-- The entries of a tensor's slice that it reads: `2^#dense` from `first` on. -/
def sliceOf (t : Tensor) : List E :=
  if t.denseVars.isEmpty then []
  else (List.range (2 ^ t.denseVars.length)).map fun i => t.values.getD (t.first + i) zeroE

theorem sliceOf_length (t : Tensor) :
    (sliceOf t).length = if t.denseVars.isEmpty then 0 else 2 ^ t.denseVars.length := by
  unfold sliceOf
  split <;> simp

namespace DeltaT

/-- A tensor in the format. -/
def ofTensor (t : Tensor) : DeltaT := ⟨t.scalar, t.pairs, t.denseVars, sliceOf t⟩

/-- The format's tensor: the slice is the whole vector, starting at 0. -/
def toTensor (d : DeltaT) : Tensor :=
  { scalar := d.scalar, pairs := d.pairs, denseVars := d.dense, values := d.slice.toArray,
    first := 0 }

end DeltaT

/-- **The format keeps every entry**, as elements of `E`. -/
theorem entry_ofTensor (t : Tensor) (j : Nat) : (DeltaT.ofTensor t).toTensor.entry j = t.entry j := by
  unfold Tensor.entry
  simp only [DeltaT.ofTensor, DeltaT.toTensor]
  by_cases h : t.denseVars.isEmpty = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    congr 1
    have hl := denseIndex_lt t.denseVars j
    unfold sliceOf
    rw [if_neg h, Nat.zero_add]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hl, Option.map_some, Option.getD_some]

theorem vars_ofTensor (t : Tensor) : (DeltaT.ofTensor t).toTensor.vars = t.vars := rfl

theorem inOrder_ofTensor (t : Tensor) : (DeltaT.ofTensor t).toTensor.InOrder ↔ t.InOrder := Iff.rfl

/-- `Tensor.ok` carries over. -/
theorem ok_ofTensor (t : Tensor) (h : t.ok = true) : (DeltaT.ofTensor t).toTensor.ok = true := by
  unfold Tensor.ok at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4⟩
  simp only [DeltaT.ofTensor, DeltaT.toTensor, Bool.or_eq_true, decide_eq_true_eq,
    List.size_toArray, sliceOf_length, Nat.zero_add]
  by_cases he : t.denseVars.isEmpty = true
  · exact Or.inl he
  · exact Or.inr (by rw [if_neg he])

/-- A fold that cuts no dense variable keeps the normalized slice. -/
theorem sliceOf_fixLow_uncut (v : Tensor) (g : List E) (h : v.sliceIsCut g.length = false) :
    sliceOf (v.fixLow g) = sliceOf v := by
  obtain ⟨e1, e2, e3⟩ := fixLow_uncut v g h
  unfold sliceOf
  rw [e1, e2, e3, List.isEmpty_map, List.length_map]

/-- **Δ's raw value** (one section): tensors in the format, and single entries. -/
structure DeltaRaw where
  tensors : List DeltaT
  entries : List (Nat × E)

namespace DeltaRaw

/-- A form in the format. -/
def ofForm (f : Form) : DeltaRaw := ⟨f.tensors.map DeltaT.ofTensor, f.entries⟩

/-- The format's form. -/
def toForm (d : DeltaRaw) : Form := { tensors := d.tensors.map DeltaT.toTensor, entries := d.entries }

end DeltaRaw

/-- **The format keeps every entry of a form**, as elements of `E`. -/
theorem entry_ofForm (f : Form) (j : Nat) : (DeltaRaw.ofForm f).toForm.entry j = f.entry j := by
  simp only [Form.entry, DeltaRaw.ofForm, DeltaRaw.toForm, List.map_map, List.foldl_map,
    Function.comp_apply, entry_ofTensor]

/-- Upstream's shape premise carries over to the format's form. -/
theorem fixOk_ofForm {g : List E} {f : Form} (h : FixOk g f) : FixOk g (DeltaRaw.ofForm f).toForm := by
  intro v hv
  simp only [DeltaRaw.toForm, DeltaRaw.ofForm, List.map_map, List.mem_map, Function.comp_apply] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact h w hw

/-! ## 3. The blob -/

/-- One tensor's cells: scalar (3), pairs (1 + 6 each), dense variables (1 + 1 each), slice (1 + 3
each). -/
def deltaTC : Codec DeltaT :=
  isoC (prodC Codec.e (prodC (listC (prodC Codec.e Codec.e)) (prodC (listC natC) (listC Codec.e))))
    (fun d => (d.scalar, d.pairs, d.dense, d.slice)) (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- **One section's codec**: the tensors, then the single entries (index, coefficient). -/
def deltaRawC : Codec DeltaRaw :=
  isoC (prodC (listC deltaTC) (listC (prodC natC Codec.e))) (fun d => (d.tensors, d.entries))
    (fun x => ⟨x.1, x.2⟩) (fun _ => rfl) (fun _ => rfl)

/-- **Δ_i**: the `c` section `raw`, then the kept section `kept` (one section per kept form of the
closing's output, in its order), each canonical (every element below `P` in each word, every
number and length below `P`). -/
structure DeltaI where
  raw : DeltaRaw
  kept : List DeltaRaw
  canon : deltaRawC.canon raw
  keptCanon : (listC deltaRawC).canon kept

/-- Δ_i's cells: the `c` section, then the kept sections as a list. -/
def DeltaI.cells (δ : DeltaI) : List (F P) := deltaRawC.enc δ.raw ++ (listC deltaRawC).enc δ.kept

/-- **Δ_i as a blob** on any cut hash: its codec cells, one to one. -/
def DeltaI.blob : FlashVerify.Contract.Ledger.BlobFor DeltaI where
  cells := DeltaI.cells
  inj a b h := by
    have h' : deltaRawC.enc a.raw ++ (listC deltaRawC).enc a.kept =
        deltaRawC.enc b.raw ++ (listC deltaRawC).enc b.kept := h
    obtain ⟨e1, e2⟩ := deltaRawC.prefix_inj a.canon b.canon h'
    have e3 : (listC deltaRawC).enc a.kept ++ [] = (listC deltaRawC).enc b.kept ++ [] := by
      rw [List.append_nil, List.append_nil]; exact e2
    have e4 := ((listC deltaRawC).prefix_inj a.keptCanon b.keptCanon e3).1
    cases a
    cases b
    cases e1
    cases e4
    rfl

/-- The handle carried in the core. -/
def DeltaI.handle (H : CutHashI) (δ : DeltaI) : ByteArray := DeltaI.blob.handle H δ

/-- **Reading Δ_i**: equal handles give equal Δ, or a collision of the cut hash. -/
theorem delta_read (H : CutHashI) {δ δ' : DeltaI} (h : δ'.handle H = δ.handle H) :
    δ' = δ ∨ H.Collision :=
  DeltaI.blob.eq_or_collision H h

/-- One tensor's cells. -/
def deltaTCells (d : DeltaT) : Nat := 6 + 6 * d.pairs.length + d.dense.length + 3 * d.slice.length

/-- One section's cells: `2 + Σ_t deltaTCells t + 4 · #entries`. -/
def deltaCells (d : DeltaRaw) : Nat := 2 + (d.tensors.map deltaTCells).sum + 4 * d.entries.length

/-- The kept section's cells: its length, then each section. -/
def keptCells (ks : List DeltaRaw) : Nat := 1 + (ks.map deltaCells).sum

theorem deltaTC_length (d : DeltaT) : (deltaTC.enc d).length = deltaTCells d := by
  show (Codec.e.enc d.scalar ++ (((d.pairs.length : F P) :: (prodC Codec.e Codec.e).encL d.pairs) ++
      (((d.dense.length : F P) :: natC.encL d.dense) ++
        ((d.slice.length : F P) :: Codec.e.encL d.slice)))).length = _
  rw [List.length_append, List.length_append, List.length_append, List.length_cons,
    List.length_cons, List.length_cons,
    encL_length_const (prodC Codec.e Codec.e) (k := 6) (fun _ => rfl),
    encL_length_const natC (k := 1) (fun _ => rfl), encL_length_const Codec.e (k := 3) (fun _ => rfl),
    e_length, deltaTCells]
  ring

theorem deltaRawC_length (d : DeltaRaw) : (deltaRawC.enc d).length = deltaCells d := by
  show (((d.tensors.length : F P) :: deltaTC.encL d.tensors) ++
      ((d.entries.length : F P) :: (prodC natC Codec.e).encL d.entries)).length = _
  rw [List.length_append, List.length_cons, List.length_cons, encL_length deltaTC,
    encL_length_const (prodC natC Codec.e) (k := 4) (fun _ => rfl)]
  simp only [deltaTC_length, deltaCells]
  ring

theorem keptC_length (ks : List DeltaRaw) : ((listC deltaRawC).enc ks).length = keptCells ks := by
  show ((ks.length : F P) :: deltaRawC.encL ks).length = _
  rw [List.length_cons, encL_length deltaRawC]
  simp only [deltaRawC_length, keptCells]
  ring

/-- **The blob's cell count.** -/
theorem blob_cells (δ : DeltaI) :
    (DeltaI.blob.cells δ).length = deltaCells δ.raw + keptCells δ.kept := by
  show (deltaRawC.enc δ.raw ++ (listC deltaRawC).enc δ.kept).length = _
  rw [List.length_append, deltaRawC_length, keptC_length]

/-- The blob's bytes: 8 per cell. -/
theorem blob_bytes (δ : DeltaI) :
    (DeltaI.blob.bytes δ).size = 8 * (deltaCells δ.raw + keptCells δ.kept) := by
  rw [FlashVerify.Contract.Ledger.BlobFor.bytes_size, blob_cells]

/-- BLAKE2b compressions to hash the blob flat (128-byte blocks, 16 cells each). -/
def deltaCompressions (δ : DeltaI) : Nat := (deltaCells δ.raw + keptCells δ.kept + 15) / 16

/-- A tensor's cells in the format: the slice is `2^#dense` entries (or none). -/
theorem ofTensor_cells (t : Tensor) :
    deltaTCells (DeltaT.ofTensor t) = 6 + 6 * t.pairs.length + t.denseVars.length +
      3 * (if t.denseVars.isEmpty then 0 else 2 ^ t.denseVars.length) := by
  simp only [deltaTCells, DeltaT.ofTensor, sliceOf_length]

/-! ## 4. Plan-fixed layout: slots and padding -/

/-- **A slot**: the plan's shape of one tensor of a section, its number of pairs and its dense
variables. -/
structure TSlot where
  pairs : Nat
  dense : List Nat

/-- A slot's slice length: `2^#dense`, or 0 with no dense variable. -/
def TSlot.sliceLen (s : TSlot) : Nat := if s.dense.isEmpty then 0 else 2 ^ s.dense.length

/-- A tensor is in its slot: its numbers of pairs and its dense variables are the slot's. -/
def TSlot.Holds (s : TSlot) (t : Tensor) : Prop := t.pairs.length = s.pairs ∧ t.denseVars = s.dense

/-- The slot of a tensor of the slot after a fold of `n` variables (`Tensor.fixLow`). -/
def TSlot.fold (s : TSlot) (n : Nat) : TSlot :=
  ⟨s.pairs - n, (s.dense.filter (n ≤ ·)).map (· - n)⟩

/-- **A section's plan**: its slots, and its number of single entries. -/
structure SecPlan where
  slots : List TSlot
  entries : Nat

/-- The plan after a fold of `n` variables. -/
def SecPlan.fold (pl : SecPlan) (n : Nat) : SecPlan := ⟨pl.slots.map (·.fold n), pl.entries⟩

/-- **The plan of Δ_i**: the `c` section's plan and one plan per kept section. -/
structure DeltaPlan where
  main : SecPlan
  kept : List SecPlan

/-- A format tensor fits its slot. -/
def DeltaT.Fits (s : TSlot) (d : DeltaT) : Prop :=
  d.pairs.length = s.pairs ∧ d.dense = s.dense ∧ d.slice.length = s.sliceLen

/-- A section fits its plan: tensor by slot, and the plan's number of entries. -/
def DeltaRaw.Fits (pl : SecPlan) (d : DeltaRaw) : Prop :=
  List.Forall₂ DeltaT.Fits pl.slots d.tensors ∧ d.entries.length = pl.entries

/-- Δ_i fits the plan, section by section. -/
def DeltaI.Fits (dp : DeltaPlan) (δ : DeltaI) : Prop :=
  δ.raw.Fits dp.main ∧ List.Forall₂ (fun pl d => DeltaRaw.Fits pl d) dp.kept δ.kept

/-- The zero tensor in slot `s`: scalar 0, every pair `(1, 1)`, the slot's dense variables, a slice
of zeros. -/
def DeltaT.zero (s : TSlot) : DeltaT :=
  ⟨zeroE, List.replicate s.pairs (oneE, oneE), s.dense, List.replicate s.sliceLen zeroE⟩

/-- A slot with its tensor: the tensor in the format, or the zero tensor if it is missing. -/
def padT (s : TSlot) : Option Tensor → DeltaT
  | some t => DeltaT.ofTensor t
  | none => DeltaT.zero s

/-- The entries, filled up to `n` with `(0, 0)`. -/
def padEntries (n : Nat) (es : List (Nat × E)) : List (Nat × E) :=
  es ++ List.replicate (n - es.length) (0, zeroE)

/-- **The padded section**: slot by slot, and the entries filled up to the plan's number. -/
def DeltaRaw.pad (pl : SecPlan) (ts : List (Option Tensor)) (es : List (Nat × E)) : DeltaRaw :=
  ⟨List.zipWith padT pl.slots ts, padEntries pl.entries es⟩

/-- The present tensors are in their slots (list form). -/
def PlacedL (slots : List TSlot) (ts : List (Option Tensor)) : Prop :=
  List.Forall₂ (fun s o => ∀ t, o = some t → TSlot.Holds s t) slots ts

/-- The present tensors are in the plan's slots, one entry per slot. -/
def Placed (pl : SecPlan) (ts : List (Option Tensor)) : Prop := PlacedL pl.slots ts

theorem placedL_length {slots : List TSlot} {ts : List (Option Tensor)} (h : PlacedL slots ts) :
    slots.length = ts.length := by
  unfold PlacedL at h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- **The honest door part by slots**: the present tensors and the single entries. -/
structure DoorSlots where
  ts : List (Option Tensor)
  es : List (Nat × E)

/-- The door part as a form. -/
def DoorSlots.form (D : DoorSlots) : Form := { tensors := D.ts.filterMap id, entries := D.es }

/-- The `c` section's tensors: each present door tensor, scaled by `ε` and folded by itself. -/
def foldTs (ts : List (Option Tensor)) (gamma : List E) (eps : E) : List (Option Tensor) :=
  ts.map (Option.map fun v => (v.scale eps).fixLow gamma)

/-- The `c` section's entries: each folded by itself (`Form.fixLow`'s map), **not merged**. -/
def foldEs (es : List (Nat × E)) (gamma : List E) (eps : E) : List (Nat × E) :=
  es.map fun e => (e.1 / 2 ^ gamma.length, mulE (eqWeight gamma e.1 e.2) eps)

/-- A kept section's tensors: each present door tensor times `x`. -/
def scaleTs (ts : List (Option Tensor)) (x : E) : List (Option Tensor) :=
  ts.map (Option.map fun v => v.scale x)

/-- A kept section's entries: each times `x`. -/
def scaleEs (es : List (Nat × E)) (x : E) : List (Nat × E) :=
  es.map fun e => (e.1, mulE e.2 x)

/-- **The writer's `c` section**: the door part folded at `γ`, `ε`, padded to the folded plan. -/
def mainRaw (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E) : DeltaRaw :=
  DeltaRaw.pad (pl.fold gamma.length) (foldTs D.ts gamma eps) (foldEs D.es gamma eps)

/-- **The writer's kept section**: the kept door part times `x`, padded to its plan. -/
def keptRaw (pl : SecPlan) (D : DoorSlots) (x : E) : DeltaRaw :=
  DeltaRaw.pad pl (scaleTs D.ts x) (scaleEs D.es x)

/-! ### Shapes -/

theorem holds_scale {s : TSlot} {v : Tensor} (h : s.Holds v) (x : E) : s.Holds (v.scale x) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [Tensor.pairs_scale]; exact h1, by rw [Tensor.denseVars_scale]; exact h2⟩

/-- **A fold moves a tensor to the folded slot**: the slice's shape after `Tensor.fixLow` depends
on the slot and `|g|` only. -/
theorem holds_fixLow {s : TSlot} {w : Tensor} (h : s.Holds w) (g : List E) :
    (s.fold g.length).Holds (w.fixLow g) := by
  obtain ⟨h1, h2⟩ := h
  have hp : ∀ sc : E, (fixPairs w.pairs g sc).2.length = s.pairs - g.length := by
    intro sc
    rw [fixPairs_drop, List.length_drop, h1]
  by_cases hc : w.sliceIsCut g.length = true
  · have e : w.fixLow g = w.fixLowWith g (w.foldedSlice g) := by
      unfold Tensor.fixLow
      rw [if_pos hc]
    rw [e]
    unfold Tensor.fixLowWith
    dsimp only
    by_cases he : ((w.denseVars.filter (g.length ≤ ·)).map (· - g.length)).isEmpty = true
    · rw [if_pos he]
      refine ⟨hp _, ?_⟩
      rw [h2] at he
      exact (List.isEmpty_iff.1 he).symm
    · rw [if_neg he]
      refine ⟨hp _, ?_⟩
      show (w.denseVars.filter (g.length ≤ ·)).map (· - g.length) = _
      rw [h2]
      rfl
  · have hc' : w.sliceIsCut g.length = false := by simpa using hc
    have hall : ∀ d ∈ w.denseVars, g.length ≤ d := by
      intro d hd
      unfold Tensor.sliceIsCut at hc'
      have := List.any_eq_false.1 hc' d hd
      simpa using this
    unfold Tensor.fixLow
    simp only [hc', Bool.false_eq_true, if_false]
    refine ⟨hp _, ?_⟩
    show w.denseVars.map (· - g.length) = (s.dense.filter (g.length ≤ ·)).map (· - g.length)
    rw [← h2, List.filter_eq_self.2 (fun d hd => by simpa using hall d hd)]

theorem placedL_fold (gamma : List E) (eps : E) {slots : List TSlot} {ts : List (Option Tensor)}
    (h : PlacedL slots ts) :
    PlacedL (slots.map (·.fold gamma.length)) (foldTs ts gamma eps) := by
  unfold PlacedL foldTs at *
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons s o ss os hso _ ih =>
    refine List.Forall₂.cons ?_ ih
    intro t ht
    cases o with
    | none => simp at ht
    | some v =>
      obtain rfl := Option.some.inj (show some ((v.scale eps).fixLow gamma) = some t from ht)
      exact holds_fixLow (holds_scale (hso v rfl) eps) gamma

/-- The folded tensors are in the folded plan's slots. -/
theorem placed_fold {pl : SecPlan} {ts : List (Option Tensor)} (h : Placed pl ts)
    (gamma : List E) (eps : E) : Placed (pl.fold gamma.length) (foldTs ts gamma eps) :=
  placedL_fold gamma eps h

theorem placedL_scale (x : E) {slots : List TSlot} {ts : List (Option Tensor)}
    (h : PlacedL slots ts) : PlacedL slots (scaleTs ts x) := by
  unfold PlacedL scaleTs at *
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons s o ss os hso _ ih =>
    refine List.Forall₂.cons ?_ ih
    intro t ht
    cases o with
    | none => simp at ht
    | some v =>
      obtain rfl := Option.some.inj (show some (v.scale x) = some t from ht)
      exact holds_scale (hso v rfl) x

/-- The scaled tensors stay in their slots. -/
theorem placed_scale {pl : SecPlan} {ts : List (Option Tensor)} (h : Placed pl ts) (x : E) :
    Placed pl (scaleTs ts x) :=
  placedL_scale x h

theorem fits_padT {s : TSlot} {o : Option Tensor} (h : ∀ t, o = some t → s.Holds t) :
    DeltaT.Fits s (padT s o) := by
  cases o with
  | none => exact ⟨by simp [padT, DeltaT.zero], rfl, by simp [padT, DeltaT.zero]⟩
  | some t =>
    obtain ⟨h1, h2⟩ := h t rfl
    refine ⟨h1, h2, ?_⟩
    show (sliceOf t).length = s.sliceLen
    rw [sliceOf_length, TSlot.sliceLen, h2]

theorem fits_zipWith {slots : List TSlot} {ts : List (Option Tensor)} (h : PlacedL slots ts) :
    List.Forall₂ DeltaT.Fits slots (List.zipWith padT slots ts) := by
  unfold PlacedL at h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hso _ ih => exact List.Forall₂.cons (fits_padT hso) ih

theorem padEntries_length {n : Nat} {es : List (Nat × E)} (h : es.length ≤ n) :
    (padEntries n es).length = n := by
  simp only [padEntries, List.length_append, List.length_replicate]
  omega

/-- **The padded section fits the plan.** -/
theorem fits_pad (pl : SecPlan) (ts : List (Option Tensor)) (es : List (Nat × E))
    (h : Placed pl ts) (he : es.length ≤ pl.entries) : (DeltaRaw.pad pl ts es).Fits pl :=
  ⟨fits_zipWith h, padEntries_length he⟩

/-- A slot's cells. -/
def slotCells (s : TSlot) : Nat := 6 + 6 * s.pairs + s.dense.length + 3 * s.sliceLen

/-- A section plan's cells: a function of the plan only. -/
def planCells (pl : SecPlan) : Nat := 2 + (pl.slots.map slotCells).sum + 4 * pl.entries

theorem tcells_of_fits {s : TSlot} {d : DeltaT} (h : d.Fits s) : deltaTCells d = slotCells s := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold deltaTCells slotCells
  rw [h1, h2, h3]

theorem sum_tcells {slots : List TSlot} {ds : List DeltaT} (h : List.Forall₂ DeltaT.Fits slots ds) :
    (ds.map deltaTCells).sum = (slots.map slotCells).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, tcells_of_fits h, ih]

/-- **A fitting section's cells are the plan's.** -/
theorem cells_of_fits {pl : SecPlan} {d : DeltaRaw} (h : d.Fits pl) : deltaCells d = planCells pl := by
  obtain ⟨h1, h2⟩ := h
  unfold deltaCells planCells
  rw [h2, sum_tcells h1]

theorem sum_planCells {ps : List SecPlan} {ks : List DeltaRaw}
    (h : List.Forall₂ (fun pl d => DeltaRaw.Fits pl d) ps ks) :
    (ks.map deltaCells).sum = (ps.map planCells).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, cells_of_fits h, ih]

/-- **The blob's cells for a Δ that fits the plan**: a function of the plan only, so the reader's
fixed lengths are met. -/
theorem blob_cells_plan {dp : DeltaPlan} {δ : DeltaI} (h : δ.Fits dp) :
    (DeltaI.blob.cells δ).length = planCells dp.main + (1 + (dp.kept.map planCells).sum) := by
  obtain ⟨h1, h2⟩ := h
  rw [blob_cells, cells_of_fits h1, keptCells, sum_planCells h2]

/-! ### Canonical -/

/-- A slot's numbers are below `P`. -/
def TSlot.Small (s : TSlot) : Prop :=
  s.pairs < P ∧ s.dense.length < P ∧ (∀ d ∈ s.dense, d < P) ∧ s.sliceLen < P

theorem canon_zero {s : TSlot} (h : s.Small) : deltaTC.canon (DeltaT.zero s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  show canonE zeroE ∧ (((List.replicate s.pairs (oneE, oneE)).length < P ∧
      ∀ q ∈ List.replicate s.pairs (oneE, oneE), canonE q.1 ∧ canonE q.2) ∧
    ((s.dense.length < P ∧ ∀ d ∈ s.dense, d < P) ∧
      ((List.replicate s.sliceLen zeroE).length < P ∧
        ∀ x ∈ List.replicate s.sliceLen zeroE, canonE x)))
  refine ⟨FlashVerify.Lane.Batch.canonE_zeroE, ⟨by rw [List.length_replicate]; exact h1,
    fun q hq => ?_⟩, ⟨h2, h3⟩, by rw [List.length_replicate]; exact h4, fun x hx => ?_⟩
  · rw [List.eq_of_mem_replicate hq]
    exact ⟨FlashVerify.Lane.Batch.canonE_oneE, FlashVerify.Lane.Batch.canonE_oneE⟩
  · rw [List.eq_of_mem_replicate hx]
    exact FlashVerify.Lane.Batch.canonE_zeroE

theorem canon_padT {s : TSlot} {o : Option Tensor} (hs : s.Small)
    (ho : ∀ t, o = some t → deltaTC.canon (DeltaT.ofTensor t)) : deltaTC.canon (padT s o) := by
  cases o with
  | none => exact canon_zero hs
  | some t => exact ho t rfl

theorem canon_zipWith : ∀ (slots : List TSlot) (ts : List (Option Tensor)),
    (∀ s ∈ slots, s.Small) → (∀ o ∈ ts, ∀ t, o = some t → deltaTC.canon (DeltaT.ofTensor t)) →
    ∀ d ∈ List.zipWith padT slots ts, deltaTC.canon d
  | [], _, _, _, d, hd => by simp at hd
  | _ :: _, [], _, _, d, hd => by simp at hd
  | s :: ss, o :: os, hs, ho, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact canon_padT (hs s List.mem_cons_self) (ho o List.mem_cons_self)
    · exact canon_zipWith ss os (fun s' h => hs s' (List.mem_cons_of_mem _ h))
        (fun o' h => ho o' (List.mem_cons_of_mem _ h)) d hd

/-- **The padded section is canonical**, given canonical present tensors and entries and a plan
whose numbers are below `P`. So `DeltaI.blob` encodes it one to one. -/
theorem canon_pad (pl : SecPlan) (ts : List (Option Tensor)) (es : List (Nat × E))
    (hl : pl.slots.length = ts.length) (hn : pl.slots.length < P) (hen : pl.entries < P)
    (hes : es.length ≤ pl.entries) (hs : ∀ s ∈ pl.slots, s.Small)
    (ht : ∀ o ∈ ts, ∀ t, o = some t → deltaTC.canon (DeltaT.ofTensor t))
    (he : ∀ e ∈ es, e.1 < P ∧ canonE e.2) : deltaRawC.canon (DeltaRaw.pad pl ts es) := by
  show ((List.zipWith padT pl.slots ts).length < P ∧
      ∀ d ∈ List.zipWith padT pl.slots ts, deltaTC.canon d) ∧
    ((padEntries pl.entries es).length < P ∧ ∀ e ∈ padEntries pl.entries es, e.1 < P ∧ canonE e.2)
  refine ⟨⟨?_, canon_zipWith pl.slots ts hs ht⟩, ⟨?_, fun e he' => ?_⟩⟩
  · rw [List.length_zipWith, ← hl, Nat.min_self]
    exact hn
  · rw [padEntries_length hes]
    exact hen
  · rcases List.mem_append.1 he' with h | h
    · exact he e h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨lt_trans Nat.zero_lt_one FlashVerify.Lane.Batch.one_lt_P,
        FlashVerify.Lane.Batch.canonE_zeroE⟩

/-! ### Later folds' premise on the padded form -/

/-- A slot in order: its dense variables are distinct and below its number of pairs. -/
def TSlot.InOrder (s : TSlot) : Prop := s.dense.Nodup ∧ ∀ d ∈ s.dense, d < s.pairs

theorem inOrder_zero {s : TSlot} (h : s.InOrder) : (DeltaT.zero s).toTensor.InOrder := by
  refine ⟨h.1, fun d hd => ?_⟩
  show (List.replicate s.pairs (oneE, oneE))[d]? = some (oneE, oneE)
  rw [List.getElem?_replicate, if_pos (h.2 d hd)]

theorem vars_zero (s : TSlot) : (DeltaT.zero s).toTensor.vars = s.pairs := by
  show (List.replicate s.pairs (oneE, oneE)).length = s.pairs
  rw [List.length_replicate]

theorem fixOk_zipWith (g : List E) : ∀ (slots : List TSlot) (ts : List (Option Tensor)),
    (∀ s ∈ slots, s.InOrder ∧ g.length ≤ s.pairs) →
    (∀ o ∈ ts, ∀ t, o = some t → g.length ≤ t.vars ∧ t.InOrder) →
    ∀ d ∈ List.zipWith padT slots ts, g.length ≤ d.toTensor.vars ∧ d.toTensor.InOrder
  | [], _, _, _, d, hd => by simp at hd
  | _ :: _, [], _, _, d, hd => by simp at hd
  | s :: ss, o :: os, hs, ho, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · cases o with
      | none =>
        obtain ⟨h1, h2⟩ := hs s List.mem_cons_self
        exact ⟨by rw [show (padT s none).toTensor.vars = s.pairs from vars_zero s]; exact h2,
          inOrder_zero h1⟩
      | some t =>
        obtain ⟨h1, h2⟩ := ho (some t) List.mem_cons_self t rfl
        exact ⟨h1, h2⟩
    · exact fixOk_zipWith g ss os (fun s' h => hs s' (List.mem_cons_of_mem _ h))
        (fun o' h => ho o' (List.mem_cons_of_mem _ h)) d hd

/-- **The padded section's form meets later folds' premise** (`Form.fixLow_val`), so K12's stages
can fold it. -/
theorem fixOk_pad (g : List E) (pl : SecPlan) (ts : List (Option Tensor)) (es : List (Nat × E))
    (hs : ∀ s ∈ pl.slots, s.InOrder ∧ g.length ≤ s.pairs)
    (ht : ∀ o ∈ ts, ∀ t, o = some t → g.length ≤ t.vars ∧ t.InOrder) :
    FixOk g (DeltaRaw.pad pl ts es).toForm := by
  intro v hv
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
  exact fixOk_zipWith g pl.slots ts hs ht d hd

/-! ### Values: padding reads as 0 -/

theorem filterMap_mapOpt (f : Tensor → Tensor) : ∀ ts : List (Option Tensor),
    (ts.map (Option.map f)).filterMap id = (ts.filterMap id).map f
  | [] => rfl
  | none :: ts => filterMap_mapOpt f ts
  | some t :: ts => by
    show f t :: (ts.map (Option.map f)).filterMap id = f t :: (ts.filterMap id).map f
    rw [filterMap_mapOpt f ts]

/-- A kept section's form is the door part times `x`, exactly. -/
theorem form_scaleSec (D : DoorSlots) (x : E) :
    DoorSlots.form ⟨scaleTs D.ts x, scaleEs D.es x⟩ = D.form.scale x := by
  show Form.mk ((D.ts.map (Option.map fun v => v.scale x)).filterMap id)
      (D.es.map fun e => (e.1, mulE e.2 x)) =
    Form.mk ((D.ts.filterMap id).map (·.scale x)) (D.es.map fun e => (e.1, mulE e.2 x))
  rw [filterMap_mapOpt]

section PadVal

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- **A zero tensor reads as 0.** -/
theorem entry_zero_val (s : TSlot) (j : Nat) : ρ.val ((DeltaT.zero s).toTensor.entry j) = 0 := by
  rw [Tensor.entry_val ρ]
  show ρ.val zeroE * _ * _ = 0
  rw [ρ.zero, zero_mul, zero_mul]

theorem tensors_pad_val (j : Nat) : ∀ (slots : List TSlot) (ts : List (Option Tensor)),
    slots.length = ts.length →
    (((List.zipWith padT slots ts).map DeltaT.toTensor).map fun v => ρ.val (v.entry j)).sum =
      ((ts.filterMap id).map fun v => ρ.val (v.entry j)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, o :: os, h => by
    have ih := tensors_pad_val j ss os (by simpa using h)
    rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, List.sum_cons]
    cases o with
    | none =>
      have e : (List.filterMap id (none :: os) : List Tensor) = List.filterMap id os := rfl
      rw [e, ← ih]
      show ρ.val ((DeltaT.zero s).toTensor.entry j) + _ = _
      rw [entry_zero_val, zero_add]
    | some t =>
      have e : (List.filterMap id (some t :: os) : List Tensor) = t :: List.filterMap id os := rfl
      rw [e, List.map_cons, List.sum_cons, ← ih]
      show ρ.val ((DeltaT.ofTensor t).toTensor.entry j) + _ = _
      rw [entry_ofTensor]

theorem entries_pad_val (j n : Nat) (es : List (Nat × E)) :
    ((padEntries n es).map fun e => if e.1 = j then ρ.val e.2 else 0).sum =
      (es.map fun e => if e.1 = j then ρ.val e.2 else 0).sum := by
  simp only [padEntries, List.map_append, List.sum_append, List.map_replicate, ρ.zero, ite_self,
    List.sum_replicate, smul_zero, add_zero]

/-- **Padding is ignored**: the padded section reads entrywise as the present tensors and the
given entries. -/
theorem entry_pad_val (pl : SecPlan) (ts : List (Option Tensor)) (es : List (Nat × E))
    (hl : pl.slots.length = ts.length) (j : Nat) :
    ρ.val ((DeltaRaw.pad pl ts es).toForm.entry j) = ρ.val ((DoorSlots.form ⟨ts, es⟩).entry j) := by
  rw [Form.entry_val ρ, Form.entry_val ρ]
  have e1 : (DeltaRaw.pad pl ts es).toForm.tensors =
      (List.zipWith padT pl.slots ts).map DeltaT.toTensor := rfl
  have e2 : (DeltaRaw.pad pl ts es).toForm.entries = padEntries pl.entries es := rfl
  have e3 : (DoorSlots.form ⟨ts, es⟩).tensors = ts.filterMap id := rfl
  have e4 : (DoorSlots.form ⟨ts, es⟩).entries = es := rfl
  rw [e1, e2, e3, e4, tensors_pad_val ρ j pl.slots ts hl, entries_pad_val ρ j]

/-- **The unmerged fold reads as `Form.fixLow`**: folding the door part tensor by tensor and entry
by entry, without `mergeEntries`, gives the same values. -/
theorem entry_foldSec_val (D : DoorSlots) (gamma : List E) (eps : E) (hD : FixOk gamma D.form)
    (j : Nat) :
    ρ.val ((DoorSlots.form ⟨foldTs D.ts gamma eps, foldEs D.es gamma eps⟩).entry j) =
      ρ.val ((D.form.fixLow gamma eps).entry j) := by
  rw [Form.fixLow_val ρ D.form gamma eps hD j, ← Form.fixLowPlain_val ρ D.form gamma eps hD j,
    Form.entry_val ρ, Form.entry_val ρ]
  have et : (DoorSlots.form ⟨foldTs D.ts gamma eps, foldEs D.es gamma eps⟩).tensors =
      (D.form.fixLowPlain gamma eps).tensors :=
    filterMap_mapOpt (fun v => (v.scale eps).fixLow gamma) D.ts
  have ee := entSum_mergeEntries ρ j (foldEs D.es gamma eps)
  rw [et]
  congr 1
  exact ee.symm

/-- **The writer's `c` section reads as the folded door part.** -/
theorem entry_mainRaw_val (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E)
    (hl : pl.slots.length = D.ts.length) (hD : FixOk gamma D.form) (j : Nat) :
    ρ.val ((mainRaw pl D gamma eps).toForm.entry j) = ρ.val ((D.form.fixLow gamma eps).entry j) := by
  rw [mainRaw, entry_pad_val ρ (pl.fold gamma.length) (foldTs D.ts gamma eps)
    (foldEs D.es gamma eps) (by simp only [SecPlan.fold, foldTs, List.length_map, hl]) j,
    entry_foldSec_val ρ D gamma eps hD j]

/-- **The writer's kept section reads as the kept door part times `x`.** -/
theorem entry_keptRaw_val (pl : SecPlan) (D : DoorSlots) (x : E)
    (hl : pl.slots.length = D.ts.length) (j : Nat) :
    ρ.val ((keptRaw pl D x).toForm.entry j) = ρ.val ((D.form.scale x).entry j) := by
  rw [keptRaw, entry_pad_val ρ pl (scaleTs D.ts x) (scaleEs D.es x)
    (by simp only [scaleTs, List.length_map, hl]) j, form_scaleSec]

end PadVal

/-! ## 5. The specs, by value -/

/-- **`DeltaSpec`** (the predicate K12's settle chunks cite): Δ_i's `c` section reads, under every
reading and at every index, as the door part `D` of closing i's batched row folded at the closing's
`γ` with factor `ε`. By value: the writer pads, and leaves entries unmerged. -/
def DeltaSpec (δ : DeltaI) (D : Form) (gamma : List E) (eps : E) : Prop :=
  ∀ (K : Type) [CommRing K] (ρ : Reading K) (p : Nat),
    ρ.val (δ.raw.toForm.entry p) = ρ.val ((D.fixLow gamma eps).entry p)

/-- **`DeltaKeptSpec`**: kept section `i` reads as kept door part `Dk[i]` times `x` (the closing's
`foldKeptFactor eps gamma`), one section per door part. -/
def DeltaKeptSpec (δ : DeltaI) (Dk : List Form) (x : E) : Prop :=
  List.Forall₂ (fun (d : DeltaRaw) (D : Form) => ∀ (K : Type) [CommRing K] (ρ : Reading K) (p : Nat),
    ρ.val (d.toForm.entry p) = ρ.val ((D.scale x).entry p)) δ.kept Dk

theorem deltaSpec_val {δ : DeltaI} {D : Form} {gamma : List E} {eps : E}
    (h : DeltaSpec δ D gamma eps) {K : Type} [CommRing K] (ρ : Reading K) (p : Nat) :
    ρ.val (δ.raw.toForm.entry p) = ρ.val ((D.fixLow gamma eps).entry p) :=
  h K ρ p

theorem canon_keptNil : (listC deltaRawC).canon [] :=
  ⟨lt_trans Nat.zero_lt_one FlashVerify.Lane.Batch.one_lt_P, fun _ h => by cases h⟩

/-- The unpadded value (no kept section), given the canonicity of the folded door part. -/
def DeltaI.ofFold (D : Form) (gamma : List E) (eps : E)
    (h : deltaRawC.canon (DeltaRaw.ofForm (D.fixLow gamma eps))) : DeltaI :=
  ⟨DeltaRaw.ofForm (D.fixLow gamma eps), [], h, canon_keptNil⟩

theorem deltaSpec_ofFold (D : Form) (gamma : List E) (eps : E)
    (h : deltaRawC.canon (DeltaRaw.ofForm (D.fixLow gamma eps))) :
    DeltaSpec (DeltaI.ofFold D gamma eps h) D gamma eps := by
  intro K _ ρ p
  exact congrArg ρ.val (entry_ofForm _ p)

/-- **The spec fixes Δ's values**: two Δ meeting it read the same everywhere. -/
theorem deltaSpec_unique {δ δ' : DeltaI} {D : Form} {gamma : List E} {eps : E}
    (h : DeltaSpec δ D gamma eps) (h' : DeltaSpec δ' D gamma eps) :
    ∀ (K : Type) [CommRing K] (ρ : Reading K) (p : Nat),
      ρ.val (δ.raw.toForm.entry p) = ρ.val (δ'.raw.toForm.entry p) := by
  intro K _ ρ p
  rw [h K ρ p, h' K ρ p]

/-- **The writer's value**: the padded `c` section and the padded kept sections, given their
canonicity (`canon_pad`). `ks`: each kept section's plan and door part, in the order of the
closing's kept forms. -/
def DeltaI.ofPad (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E)
    (ks : List (SecPlan × DoorSlots)) (h : deltaRawC.canon (mainRaw pl D gamma eps))
    (hk : (listC deltaRawC).canon (ks.map fun q => keptRaw q.1 q.2 (foldKeptFactor eps gamma))) :
    DeltaI :=
  ⟨mainRaw pl D gamma eps, ks.map fun q => keptRaw q.1 q.2 (foldKeptFactor eps gamma), h, hk⟩

/-- **The writer meets `DeltaSpec`.** -/
theorem deltaSpec_ofPad (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E)
    (ks : List (SecPlan × DoorSlots)) (h : deltaRawC.canon (mainRaw pl D gamma eps))
    (hk : (listC deltaRawC).canon (ks.map fun q => keptRaw q.1 q.2 (foldKeptFactor eps gamma)))
    (hp : Placed pl D.ts) (hD : FixOk gamma D.form) :
    DeltaSpec (DeltaI.ofPad pl D gamma eps ks h hk) D.form gamma eps := by
  intro K _ ρ p
  exact entry_mainRaw_val ρ pl D gamma eps (placedL_length hp) hD p

theorem keptSpec_map (x : E) : ∀ (ks : List (SecPlan × DoorSlots)),
    (∀ q ∈ ks, q.1.slots.length = q.2.ts.length) →
    List.Forall₂ (fun (d : DeltaRaw) (D : Form) => ∀ (K : Type) [CommRing K] (ρ : Reading K)
        (p : Nat), ρ.val (d.toForm.entry p) = ρ.val ((D.scale x).entry p))
      (ks.map fun q => keptRaw q.1 q.2 x) (ks.map fun q => q.2.form)
  | [], _ => List.Forall₂.nil
  | q :: ks, h => by
    refine List.Forall₂.cons ?_ (keptSpec_map x ks (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))
    intro K _ ρ p
    exact entry_keptRaw_val ρ q.1 q.2 x (h q List.mem_cons_self) p

/-- **The writer meets `DeltaKeptSpec`.** -/
theorem deltaKeptSpec_ofPad (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E)
    (ks : List (SecPlan × DoorSlots)) (h : deltaRawC.canon (mainRaw pl D gamma eps))
    (hk : (listC deltaRawC).canon (ks.map fun q => keptRaw q.1 q.2 (foldKeptFactor eps gamma)))
    (hp : ∀ q ∈ ks, Placed q.1 q.2.ts) :
    DeltaKeptSpec (DeltaI.ofPad pl D gamma eps ks h hk) (ks.map fun q => q.2.form)
      (foldKeptFactor eps gamma) :=
  keptSpec_map _ ks (fun q hq => placedL_length (hp q hq))

theorem fitsKept_map (x : E) : ∀ (ks : List (SecPlan × DoorSlots)),
    (∀ q ∈ ks, Placed q.1 q.2.ts ∧ q.2.es.length ≤ q.1.entries) →
    List.Forall₂ (fun pl d => DeltaRaw.Fits pl d) (ks.map (·.1)) (ks.map fun q => keptRaw q.1 q.2 x)
  | [], _ => List.Forall₂.nil
  | q :: ks, h => by
    obtain ⟨h1, h2⟩ := h q List.mem_cons_self
    refine List.Forall₂.cons ?_ (fitsKept_map x ks (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))
    exact fits_pad q.1 _ _ (placed_scale h1 x) (by rw [scaleEs, List.length_map]; exact h2)

/-- **The writer's Δ fits the plan**: the `c` section the folded plan, kept section `i` its plan.
So its cells are the plan's (`blob_cells_plan`). -/
theorem fits_ofPad (pl : SecPlan) (D : DoorSlots) (gamma : List E) (eps : E)
    (ks : List (SecPlan × DoorSlots)) (h : deltaRawC.canon (mainRaw pl D gamma eps))
    (hk : (listC deltaRawC).canon (ks.map fun q => keptRaw q.1 q.2 (foldKeptFactor eps gamma)))
    (hp : Placed pl D.ts) (he : D.es.length ≤ pl.entries)
    (hkp : ∀ q ∈ ks, Placed q.1 q.2.ts ∧ q.2.es.length ≤ q.1.entries) :
    (DeltaI.ofPad pl D gamma eps ks h hk).Fits ⟨pl.fold gamma.length, ks.map (·.1)⟩ :=
  ⟨fits_pad _ _ _ (placed_fold hp gamma eps) (by rw [foldEs, List.length_map]; exact he),
    fitsKept_map _ ks hkp⟩

/-- An index into two lists in relation. -/
theorem forall₂_get?_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ (i : Nat) {b : β}, l'[i]? = some b → ∃ a, l[i]? = some a ∧ R a b := by
  induction h with
  | nil => intro i b hb; simp at hb
  | cons hab _ ih =>
    intro i b hb
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      exact ⟨_, rfl, hab⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb ⊢
      exact ih i hb

section Closing

variable {K : Type} [CommRing K] (ρ : Reading K)

/-- The batched row's `c` reads entrywise as a recipe part `R` plus the door part `D`. -/
def CSplit (c R D : Form) : Prop := ∀ j, ρ.val (c.entry j) = ρ.val (R.entry j) + ρ.val (D.entry j)

/-- **`delta_of_closing`**: the closing's output `c` (`foldOutput … .c = row.c.fixLow γ ε`) reads
entrywise as the folded recipe part plus Δ_i's `c` section, for any Δ_i that `DeltaSpec` names. -/
theorem delta_of_closing (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat) (eps : E)
    (gamma : List E) (claim : E) (R D : Form) (hc : FixOk gamma row.c) (hR : FixOk gamma R)
    (hD : FixOk gamma D) (hs : CSplit ρ row.c R D) (δ : DeltaI) (hδ : DeltaSpec δ D gamma eps)
    (p : Nat) :
    ρ.val ((foldOutput S F row fresh eps gamma claim).c.entry p) =
      ρ.val ((R.fixLow gamma eps).entry p) + ρ.val (δ.raw.toForm.entry p) := by
  have e : (foldOutput S F row fresh eps gamma claim).c = row.c.fixLow gamma eps := rfl
  rw [e, hδ K ρ p]
  exact fixLow_split_val ρ row.c R D gamma eps hc hR hD hs p

/-- **The consumer's form**: a Δ read through its handle meets the same law, or the cut hash
collides. -/
theorem delta_of_closing_read (H : CutHashI) (S : Statement) (F : FoldShape) (row : GroupRow)
    (fresh : Nat) (eps : E) (gamma : List E) (claim : E) (R D : Form) (hc : FixOk gamma row.c)
    (hR : FixOk gamma R) (hD : FixOk gamma D) (hs : CSplit ρ row.c R D) (δ δ' : DeltaI)
    (hδ : DeltaSpec δ D gamma eps) (hh : δ'.handle H = δ.handle H) :
    (∀ p, ρ.val ((foldOutput S F row fresh eps gamma claim).c.entry p) =
      ρ.val ((R.fixLow gamma eps).entry p) + ρ.val (δ'.raw.toForm.entry p)) ∨ H.Collision := by
  rcases delta_read H hh with e | col
  · subst e
    exact Or.inl (delta_of_closing ρ S F row fresh eps gamma claim R D hc hR hD hs δ' hδ)
  · exact Or.inr col

/-- **`delta_of_closing_kept`**: the closing's output kept form `i`
(`foldOutput … .kept = row.kept.map (·.c.scale factor)`) reads entrywise as the recipe part `R`
times the factor plus Δ_i's kept section `i`, when `row.kept[i].c` reads as `R + Dk[i]`. -/
theorem delta_of_closing_kept (S : Statement) (F : FoldShape) (row : GroupRow) (fresh : Nat)
    (eps : E) (gamma : List E) (claim : E) (Dk : List Form) (δ : DeltaI)
    (hδ : DeltaKeptSpec δ Dk (foldKeptFactor eps gamma)) (i : Nat) (f : KeptForm) (R D : Form)
    (hf : row.kept[i]? = some f) (hD : Dk[i]? = some D) (hs : CSplit ρ f.c R D) :
    ∃ f' d, (foldOutput S F row fresh eps gamma claim).kept[i]? = some f' ∧
      δ.kept[i]? = some d ∧ f'.oracle = f.oracle ∧
      ∀ p, ρ.val (f'.c.entry p) =
        ρ.val ((R.scale (foldKeptFactor eps gamma)).entry p) + ρ.val (d.toForm.entry p) := by
  have hx : (foldOutput S F row fresh eps gamma claim).kept[i]? =
      some { f with c := f.c.scale (foldKeptFactor eps gamma) } := by
    show (row.kept.map fun f => { f with c := f.c.scale (foldKeptFactor eps gamma) })[i]? = _
    rw [Array.getElem?_map, hf, Option.map_some]
  obtain ⟨d, hd, hdv⟩ := forall₂_get?_right hδ i hD
  refine ⟨_, d, hx, hd, rfl, fun p => ?_⟩
  show ρ.val ((f.c.scale (foldKeptFactor eps gamma)).entry p) = _
  rw [hdv K ρ p, Form.entry_scale ρ, Form.entry_scale ρ, Form.entry_scale ρ, hs p]
  ring

end Closing

/-! ## 6. The cells by kind (item 3 of the Fable 5.2 review) -/

/-- A tensor's pair cells: the length, then 6 per pair. -/
def pairCells (d : DeltaT) : Nat := 1 + 6 * d.pairs.length

/-- A tensor's dense-variable cells: the length, then 1 per variable. -/
def denseCells (d : DeltaT) : Nat := 1 + d.dense.length

/-- A tensor's value cells: the scalar (3), the slice's length and 3 per entry. -/
def valueCells (d : DeltaT) : Nat := 4 + 3 * d.slice.length

/-- **The split**: a tensor's cells are its pair, dense and value cells. -/
theorem deltaTCells_split (d : DeltaT) : deltaTCells d = pairCells d + denseCells d + valueCells d := by
  unfold deltaTCells pairCells denseCells valueCells
  omega

/-- **Plan data in a fitting tensor**: the dense list and all three counts are the slot's. -/
theorem fits_plan_data {s : TSlot} {d : DeltaT} (h : d.Fits s) :
    d.dense = s.dense ∧ pairCells d = 1 + 6 * s.pairs ∧ denseCells d = 1 + s.dense.length ∧
      valueCells d = 4 + 3 * s.sliceLen := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, by rw [pairCells, h1], by rw [denseCells, h2], by rw [valueCells, h3]⟩

/-- **The pair at a dense variable is `(1, 1)`** for a tensor in order (`Tensor.InOrder`): plan
data, fixed by the dense list. -/
theorem dense_pairs_one (t : Tensor) (h : t.InOrder) :
    ∀ d ∈ (DeltaT.ofTensor t).dense, (DeltaT.ofTensor t).pairs[d]? = some (oneE, oneE) :=
  h.2

/-- A slot's cells split into plan data (`3 + 7·#dense`: the three lengths, the dense list, the
`(1, 1)` pairs) and the rest (scalar, the other pairs, the slice). -/
theorem slotCells_split (s : TSlot) (h : s.dense.length ≤ s.pairs) :
    slotCells s = (3 + 7 * s.dense.length) +
      (3 + 6 * (s.pairs - s.dense.length) + 3 * s.sliceLen) := by
  unfold slotCells
  omega

end FlashVerify.Lane.Batch.K10Delta
