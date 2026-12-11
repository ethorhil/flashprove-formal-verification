import FlashVerify.Serial.WholeRelH
import FlashVerify.Serial.FirstGen
import FlashVerify.Serial.Cells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The one split of the first chain's core (rulings 242, 245, 250, 251; Composition (3), 15 Nov 2026)

Design: `docs/lane-notes/composition-encs-scope.md` §9 and §11 on `composition/boundary` (Lead 6,
rulings 250 and 251: the FINAL split, flat `st`). `firstRelH` (`Serial/WholeRelH.lean`) puts
`FirstCore = (st, rowsOwed, failed, check, here)` behind one `WitSplit.handleC`. This file fixes that
`WitSplit` and the handle's cells. Every chain-1 record reader and writer (Head's K6/K11, K3's record
chunk, Enc's K2 at its block boundaries, Batch's chunk D) uses this split and no other (ruling 242).

* **`firstSplit`** (`WitSplit FirstCore 3 Unit`): blob `0` is the statement `st` (flat, ruling 251);
  blob `1` is `(here, rowsOwed, failed)` (the one blob K6, K11 and K3 open); blob `2` is `check` (K2's
  `d[0]` sits in its frame). There is no cell part (`cbF := ∅`). `inj` is exact, from the blobs' byte
  forms.
* **`CoreHCut`**: the core handle's cells, one `Digest32` (32 byte cells; ruling 250, like `RunCtxH`
  and `HistCut`), read by `coreAbsH := digestOf`.
* **`firstRelHS`**: `firstRelH` at this split and these cells.

Every parameter here is a public encoding (the serializers of `Serial/FirstGen.lean`), so fixing it
before `∀ pub` is sound. The record's VALUE stays behind the handle cells.

**First caller (rulings 216/218/220):** `Serial/ClaimRelWH.lean`, and through it
`Contract/ArmCut.lean`'s `claimRelD` (chain 1's cut law; ruling 242 (3), composite 4).
-/

namespace FlashVerify.Serial.FirstSplit

open FlashVerify.Contract
open FlashVerify.Pilot
open VerifiableInference.Desc.First (S Here)

/-- A `Ser` type's cells as a blob (as `K2RecordSplit.serBlob`). -/
def serBlobF (α : Type) [Ser α] : Ledger.BlobFor α := ⟨Serial.cellsOf, Serial.cellsOf_inj⟩

/-- **The three blobs** of a core: `st` | `(here, rowsOwed, failed)` | `check`. -/
def blobF (w : FirstCore) : Fin 3 → ByteArray
  | 0 => (serBlobF OnBytes.Statement).bytes w.1
  | 1 => (serBlobF (Here × Option ℕ × Option String)).bytes (w.2.2.2.2, w.2.1, w.2.2.1)
  | 2 => (serBlobF OnBytes.Model.ChainCheck).bytes w.2.2.2.1

/-- **The split** of the first chain's core (ruling 250). -/
def firstSplit : WitSplit FirstCore 3 Unit where
  blob := blobF
  cell _ := ()
  inj w w' hb _ := by
    obtain ⟨st, ro, fl, ck, hr⟩ := w
    obtain ⟨st', ro', fl', ck', hr'⟩ := w'
    have h0 := (serBlobF _).bytes_inj (congrFun hb 0)
    have h1 := (serBlobF _).bytes_inj (congrFun hb 1)
    have h2 := (serBlobF _).bytes_inj (congrFun hb 2)
    simp only [Prod.mk.injEq] at h0 h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h1
    rw [h0, h2]

/-- No cell part. -/
def cbF : Unit → ByteArray := fun _ => ByteArray.empty

theorem cbF_inj : Function.Injective cbF := fun _ _ _ => rfl

/-- **The core handle's cells**: one digest (32 byte cells). -/
structure CoreHCut (F : Type) where
  coreH : Digest32 F
deriving ProvableStruct

/-- The handle the cells hold. -/
def coreAbsH (x : CoreHCut (F P)) : ByteArray := digestOf x.coreH

/-- **`firstRelH` at the one split**: the core behind `firstSplit`'s handle in `CoreHCut`, the rest's
log, and `Inv`. -/
def firstRelHS (Inv : S → Prop) (H : CutHashI) (hH : H.InStatement) : StateRelR S ErasedEq :=
  firstRelH Inv H hH firstSplit cbF cbF_inj CoreHCut coreAbsH

/-- **The handle reads the erased core** at the one split. -/
theorem firstRelHS_core {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}
    {x : ProvablePair CoreHCut RestCut (F P)} {s : S} (h : (firstRelHS Inv H hH).Rel x s) :
    digestOf x.1.coreH = firstSplit.handleC H cbF (firstCore (eraseForms s)) :=
  firstRelH_core Inv H hH firstSplit cbF cbF_inj CoreHCut coreAbsH h

end FlashVerify.Serial.FirstSplit
