import FlashVerify.Lane.Batch.K10QHist
import FlashVerify.Lane.Batch.K10QErase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chunk D's exit law: chain 1's cut relation at `putRec s r` (D4 + D4b + D8 write half; Batch (8))

Chunk D (close[1]) ends at chain 1's cut, whose law is `ArmCut.claimRelD`: the core behind the one
split's handle (`firstRelHS`) and the hist witness. This file assembles the exit relation at the
closing's new state `K9.putRec s r` from the entry relation:

* **`write_putRec`** (D4 write at the closing): the new core cells hold the handle of
  `closeCore (erased core) r`, so they stand for `putRec s r`, by `firstRelH_putRec_fn` with
  **`K10QErase.putRec_erasedCore`** (the write half of close[1]'s erasure congruence, ruling 302/303).
* **`exit_claimRelD`** (chunk D's exit law): `write_putRec` for the core, `K10QHist.claimRelD_close`
  for the hist half; the rest log cells copied (`firstRest_putRec`).

**Still bound, NOT closed:** `hI` (`InvF` at `putRec s r`: the keep-law's `Inv s'`, ruling 302, OPEN);
the kind-step half of close[1]'s erasure congruence (`Close.kind P` on `recOf s` respects erasure, so
that `r` read from the erased record is the right record: ruling 303, OPEN); the D4b laws
`hrun`/`hp`/`hA`/`ho`/`hft` (own OPEN rows in `docs/obligations.md`).

**First caller (ruling 216):** chunk D's one-chunk duty (D6 of
`docs/lane-notes/batch8-chunkD-q-plan.md`), whose exit cut's `Rel` is this. Until it cites this file,
PROVED, NOT WIRED; inside it, `write_putRec` is cited by `exit_claimRelD`.
-/

namespace FlashVerify.Lane.Batch.K10QExit

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit
open VerifiableInference.Desc.First (S)

/-- **The core relation at the closing's new state**: core cells holding the handle of
`closeCore (erased core) r` stand for `putRec s r`, the rest log copied. -/
theorem write_putRec {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}
    {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) (r : VerifiableInference.Desc.First.Close.Rec)
    (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      firstSplit.handleC H cbF (K10QErase.closeCore (firstCore (eraseForms s)) r))
    (hI : Inv (VerifiableInference.Desc.K9.putRec s r)) :
    (firstRelHS Inv H hH).Rel (c', x.2) (VerifiableInference.Desc.K9.putRec s r) :=
  firstRelH_putRec_fn K10QErase.putRec_erasedCore h r c' hc hI

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {encD : I.DeclC → ByteArray}

/-- **Chunk D's exit law**: from the entry relation at `s` (context `R`), the exit relation at
`putRec s r`: new core cells (`write_putRec`), the rest log copied, and new hist cells for the closed
link (`claimRelD_close`). -/
theorem exit_claimRelD
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (h : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    (r : VerifiableInference.Desc.First.Close.Rec) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      firstSplit.handleC H cbF (K10QErase.closeCore (firstCore (eraseForms s)) r))
    (hI : InvF ShapeOk RowsValid (VerifiableInference.Desc.K9.putRec s r))
    {w : CutW I} {hh : Hist NL StageH} (hd : encD w.declC = R.decl)
    (ht : ClaimTie I pl w hh s) (n : Fin NL) (l : LinkH)
    (hchi : l.chi = I.chiAt w.declC n) (heps : l.eps = I.epsAt w.declC n)
    (hgam : l.gamma = I.gammaAt w.declC n)
    (hrun : I.claimRun pl w.declC (hh.close n l) = I.claimRun pl w.declC hh)
    (hp : I.pendingDoor pl w.declC w.pend (VerifiableInference.Desc.K9.putRec s r) =
      I.pendingDoor pl w.declC w.pend s)
    (hA : I.ahead pl w.declC (VerifiableInference.Desc.K9.putRec s r) (hh.close n l) =
      I.ahead pl w.declC s hh)
    (ho : I.OtherOk w.declC (VerifiableInference.Desc.K9.putRec s r))
    (hft : FormTie formVals Pt pl (hh.close n l) (VerifiableInference.Desc.K9.putRec s r))
    (c2 : HC (F P)) (hc2 : absH c2 = ws.handleC H cb { w with cur := (none, []) }) :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), c2)
      (VerifiableInference.Desc.K9.putRec s r) R :=
  K10QHist.claimRelD_close (write_putRec h.1 r c' hc hI) hd ht n l hchi heps hgam hrun hp hA ho
    hft c2 hc2

end FlashVerify.Lane.Batch.K10QExit
