import FlashVerify.Serial.ClaimTie
import FlashVerify.Serial.FirstSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# r3's claim relation on the one-handle core: `ClaimRelWH` (ruling 242 (3); Composition (3), 15 Nov 2026)

`ClaimRelW` (`Serial/ClaimTie.lean`) is `wholeRelE CC absCore …` (the core decoded from raw cells) with
the hist witness beside it. Ruling 242 makes chain 1's ONE record form `firstRelH` at the one split
(`Serial/FirstSplit.lean`, rulings 250/251). `ClaimRelWH` is `ClaimRelW` with that first part
replaced: the same `withWitH`, the same witness predicate (`FormTie ∧ ClaimTie`), the same hist handle.
Only the core's cells change: `CoreHCut ‖ RestCut` in place of `CC ‖ RestCut`. `ClaimRelW` is
unchanged (ADDITIVE).

**First caller:** `Contract/ArmCut.lean`'s `claimRelD` / `cut₁`, chain 1's cut law (composite 4).
-/

namespace FlashVerify.Serial.ValueLaw

open FlashVerify.Pilot
open FlashVerify.Contract
open FlashVerify.Serial
open FlashVerify.Serial.FirstSplit
open VerifiableInference.Desc.First (S)

section RelH

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  (ShapeOk : S → FPos → OnBytes.Form → Prop) (RowsValid : S → Prop)
  (H : CutHashI) (hH : H.InStatement)
  (formVals : OnBytes.Form → ops.V) (Pt : Parts Pl NL StageH ops) (pl : Pl)
  (I : ClaimIface Pl NL StageH ops)
  {k : Nat} {Wc : Type} (ws : WitSplit (CutW I) k Wc) (cb : Wc → ByteArray)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **r3's `Rel` on the one-handle core**: the core behind `firstSplit`'s handle and the rest's log
represent the erased view, the state satisfies `InvF`, and the hist handle pins a cut witness whose
hist ties every stored form and the claim (as `ClaimRelW`). -/
def ClaimRelWH : StateRelR S ErasedEq :=
  (firstRelHS (InvF ShapeOk RowsValid) H hH).withWitH H hH ws
    cb HC absH (fun s w => ∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s)

/-- `ClaimRelWH` unfolded. -/
theorem claimRelWH_rel_iff
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)} {s : S} :
    (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s ↔
      (firstRelHS (InvF ShapeOk RowsValid) H hH).Rel x.1 s ∧
        ∃ w, (∃ h, FormTie formVals Pt pl h s ∧ ClaimTie I pl w h s) ∧
          absH x.2 = ws.handleC H cb w :=
  Iff.rfl

/-- Two states behind the same cells are equal after erasing, or a `HashCollision`. -/
theorem claimRelWH_unique
    (x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)) {s s' : S}
    (h : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s)
    (h' : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s') :
    ErasedEq s s' ∨ HashCollision :=
  (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).unique x s s' h h'

/-- The core handle reads the erased core. -/
theorem claimRelWH_core
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)} {s : S}
    (h : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s) :
    digestOf x.1.1.coreH = firstSplit.handleC H cbF (firstCore (eraseForms s)) :=
  firstRelHS_core h.1

/-- The represented state satisfies `InvF`. -/
theorem claimRelWH_inv
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)} {s : S}
    (h : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Rel x s) :
    InvF ShapeOk RowsValid s :=
  h.1.2.2

end RelH

end FlashVerify.Serial.ValueLaw
