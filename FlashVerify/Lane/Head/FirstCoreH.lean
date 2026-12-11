import FlashVerify.Serial.FirstSplit
import FlashVerify.Serial.FirstRelHBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Head's record form: `firstRelHS` (rulings 242, 250, 251; head-6, 15 Nov 2026)

Head's chunks (K11 now, K6 next) state the first chain's record through `Serial.FirstSplit.firstRelHS`
(chain 1's one record form, composite 4): the core `(st, rowsOwed, failed, check, here)` behind ONE
handle at the k = 3 split, on the erased view; the rest `(book, roots, out, req)` in its log
(`RestCut`); `Inv` a parameter. `encS`/`RecBinds`/K11's `BlobFor S` are retired (ruling 242).

* **`coreHdl H s`**: the handle of `s`'s erased core at the one split. This is what Head's gadget
  premises (`K11Merge.RecOpen`/`ADot`/`Lay`, `K11Chunk.Merge`) read and write in place of the retired
  `encS.handle H s`. It depends on `s` only through `firstCore (eraseForms s)` (`coreHdl_congr`).
* `rel1_core`, `rel1_inv`, `rel1_unique`, `rel1_frame`: `firstRelHS`'s four facts with the split's arguments
  fixed (so callers need no unfolding): the cells' handle is `coreHdl`; two states behind the same cells
  are erased-equal or collide; the state satisfies `Inv`; a state with the same rest, the new handle and `Inv` is behind the
  copied log cells (FirstRelHBlock's `firstRelH_frame`, so that file now has a caller).

**Layer.** This is the relation layer. That a GADGET can produce `coreHdl H s'` from the opened old
core (`handleC_open`/`handleC_move`, G2/G13) needs the writer's erasure congruence; that is the
instance's burden and is not stated here.
-/

namespace FlashVerify.Lane.Head.FirstCoreH

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Serial
open FlashVerify.Serial.FirstSplit
open VerifiableInference.Desc.First (S)

/-- **The handle of `s`'s erased core** at the one split (`firstSplit`, no cell part). -/
def coreHdl (H : CutHashI) (s : S) : ByteArray :=
  firstSplit.handleC H cbF (firstCore (eraseForms s))

/-- The handle reads only the erased core. -/
theorem coreHdl_congr (H : CutHashI) {s s' : S} (h : eraseForms s = eraseForms s') :
    coreHdl H s = coreHdl H s' := by
  unfold coreHdl; rw [h]

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}

/-- The cells' handle is the erased core's. -/
theorem rel1_core {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) : digestOf x.1.coreH = coreHdl H s :=
  firstRelHS_core h

/-- The state behind the cells satisfies `Inv`. -/
theorem rel1_inv {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) : Inv s :=
  firstRelH_inv (Inv := Inv) (H := H) (hH := hH) (cs := firstSplit) (cb := cbF) (hcb := cbF_inj)
    (HC := CoreHCut) (absH := coreAbsH) h

/-- **The law**: two states behind the same cells are erased-equal, or a `HashCollision`. -/
theorem rel1_unique (x : ProvablePair CoreHCut RestCut (F P)) {s s' : S}
    (h : (firstRelHS Inv H hH).Rel x s) (h' : (firstRelHS Inv H hH).Rel x s') :
    ErasedEq s s' ∨ HashCollision :=
  firstRelH_unique (Inv := Inv) (H := H) (hH := hH) (cs := firstSplit) (cb := cbF) (hcb := cbF_inj)
    (HC := CoreHCut) (absH := coreAbsH) x h h'

/-- **The transport**: a state with `s`'s rest and `Inv`, whose handle the new core cells hold, is
behind those cells beside the copied log cells. -/
theorem rel1_frame {x : ProvablePair CoreHCut RestCut (F P)} {s s' : S}
    (h : (firstRelHS Inv H hH).Rel x s) (hrest : firstRest s' = firstRest s) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH = coreHdl H s') (hI : Inv s') :
    (firstRelHS Inv H hH).Rel (c', x.2) s' :=
  firstRelH_frame (Inv := Inv) (H := H) (hH := hH) (cs := firstSplit) (cb := cbF) (hcb := cbF_inj)
    (HC := CoreHCut) (absH := coreAbsH) h hrest c' hc hI

end FlashVerify.Lane.Head.FirstCoreH
