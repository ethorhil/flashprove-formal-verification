import FlashVerify.Lane.Batch.K10CoreView
import FlashVerify.Lane.Batch.K10RowRead

/-!
# Chunk D's entry cut with the run-row handle

**`relR` superseded (9 Nov) for chunk D** by `K10RowVals.relRV` (same cells, the handle read as
`rowHandleV K s`); `K10OutCut.relIn` now uses `relRV`. `relR`, `handle_tie`, `entry_of_rows`,
`exit_of_view` and `toView` are kept for the record; `RowHandle`, `absHandle`, `CoreH`,
`absCoreH`, `relV` and `handleCells` are still used by `K10RowVals`.

`K10CoreView.relD` (core, shape view, 20-cell rest handle, phase cell) with one more part in the
core: **the run-row handle** (`RowHandle`, four 64-bit words as eight 32-bit limb cells), read at
phase 0 as `K10RowRead.rowHandle s` (the cut hash of the run-row blob: the batched row's operand
tests and every item of every run row, `K10RowRead.rowBytes`). At phase 1 the handle cells are
scratch, as the view cells are.

The handle sits in the core cells `ProvablePair CC RowHandle`, read by `absCore ∘ Prod.fst`; that
alone would not tie it to the state, so `relR` adds the reading at phase 0 explicitly (as
`K10CoreView.relD` does for the view). `unique` comes from `relD`.

* **`entry_of_rows`**: the producer's duty (Lookup K8-C, beside `K10CoreView.entry_of_view`):
  represent the state in `relD` and write `rowHandle s` into the handle cells (hash the stream
  `K10RowRead.stateNats s`; needs `K10RowRead.WF s`, else the blob is empty and chunk D cannot
  accept). Cut width: **+8 cells**.
* `handle_tie` (the reading at phase 0), `toView` (forget the handle), `exit_of_view` (phase 1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10RowCut

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Narrow (Word)
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open Air.Flat

/-- **The run-row handle's cells**: four 64-bit words, each two 32-bit limbs (8 cells). -/
structure RowHandle (F : Type) where
  dig : Vector (Word F) 4
deriving ProvableStruct

theorem rowHandle_size : ProvableType.size RowHandle = 8 := rfl

/-- The handle's bytes (each word little-endian, as `Serial.restView`'s digest). -/
def absHandle (x : RowHandle (F P)) : ByteArray :=
  FlashVerify.Transcript.Call.wordsBA (x.dig.toList.map Word.toU)

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)
  (Q : First.Close.Par) (ft : ℕ)

/-- The core cells with the handle. -/
abbrev CoreH : TypeMap := ProvablePair CC RowHandle

/-- The core reading ignores the handle (its reading is `relR`'s second clause). -/
def absCoreH (x : CoreH CC (F P)) : Serial.FirstCore := absCore x.1

/-- The view relation over the core with the handle. -/
abbrev relV : StateRelR (K10Chunk.seqD Q ft).σ :=
  K10CoreView.relD (CoreH CC) (absCoreH CC absCore) n Q ft

/-- The handle cells, a direct projection (also on expressions). -/
def handleCells {K : Type}
    (x : (ProvablePair (ProvablePair (K10CoreView.CoreCells (CoreH CC) n) Serial.RestCut) field) K) :
    RowHandle K := x.1.1.1.2

/-- **Chunk D's cut relation with the run-row handle.** -/
def relR : StateRelR (K10Chunk.seqD Q ft).σ where
  Cells := (relV CC absCore n Q ft).Cells
  Rel x s := (relV CC absCore n Q ft).Rel x s ∧
    (x.2 = 0 → absHandle (handleCells CC n x) = K10RowRead.rowHandle s)
  unique x s s' h h' := (relV CC absCore n Q ft).unique x s s' h.1 h'.1

/-- The view relation, the handle forgotten. -/
theorem toView {x : (relR CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relR CC absCore n Q ft).Rel x s) : (relV CC absCore n Q ft).Rel x s := h.1

/-- **The tie**: at entry the handle cells read the state's run-row handle. -/
theorem handle_tie {x : (relR CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relR CC absCore n Q ft).Rel x s) (h0 : x.2 = 0) :
    absHandle (handleCells CC n x) = K10RowRead.rowHandle s := h.2 h0

/-- **The producer's duty**: represent the state with its view, and write its run-row handle. -/
theorem entry_of_rows {x : (relR CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relV CC absCore n Q ft).Rel x s)
    (hh : absHandle (handleCells CC n x) = K10RowRead.rowHandle s) :
    (relR CC absCore n Q ft).Rel x s := ⟨h, fun _ => hh⟩

/-- At phase one any handle cells do. -/
theorem exit_of_view {x : (relR CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relV CC absCore n Q ft).Rel x s) (h1 : x.2 = 1) : (relR CC absCore n Q ft).Rel x s :=
  ⟨h, fun h0 => absurd (h1.symm.trans h0) one_ne_zero⟩

/-- Cut width: the view cut's plus the 8 handle cells. -/
theorem relR_size : ProvableType.size (relR CC absCore n Q ft).Cells =
    ProvableType.size CC + 65 + 17 * n := by
  change ProvableType.size (relV CC absCore n Q ft).Cells = _
  rw [K10CoreView.relD_size]
  change ProvableType.size CC + ProvableType.size RowHandle + 57 + 17 * n = _
  rw [rowHandle_size]

end FlashVerify.Lane.Batch.K10RowCut
