import FlashVerify.Contract.ArmCut
import FlashVerify.Lane.Batch.K9ShutErase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Close[2]'s exit law: chain 1's cut relation after K9's `shut` (D8 close[2] wired; Batch (8))

K9's `shut` (close[2] of each link, upstream `Johnson/Desc/First/Batch/Place.lean:56-67`) writes
`s.putLink (K9.closed L L.check.frame)` with a link open. Its exit cut's law is `ArmCut.claimRelD`. This
file assembles it from the entry's:

* `rest_putLink`: `putLink` keeps the rest (`firstRest`).
* **`write_shut`**: core cells holding the handle of `shutCore (erased core)` stand for the new state,
  by `firstRelH_frame` with **`K9ShutErase.shut_erasedCore`** (close[2]'s erasure congruence).
* **`exit_claimRelD_shut`**: the exit relation: `write_shut` for the core, the hist cells and the
  witness COPIED (`shut` draws no coin and closes no hist link), the tie carried by state-only laws.

**Bound as hypotheses, NOT closed (rows in `docs/obligations.md`, owner Batch, OPEN):** `hI` (`InvF` after
`shut`, the keep-law's `Inv s'`, ruling 302); `hpend`, `hahead`, `hother` (the `ClaimIface` terms read
the state, and `shut` must leave them alone); `hform` (`FormTie` after `shut`: the frame is copied as
itself, so INFERRED from `formAt` and `slotOf` being kept, NOT checked).

**First caller (ruling 216):** Batch's close[2] one-chunk duty at each link (`QBlock.Duty.oneChunk`, the K9
zero-round block after chunk D; `docs/lane-notes/batch8-chunkD-q-plan.md` §9). Until it cites this file,
PROVED, NOT WIRED; inside it, `write_shut` is cited by `exit_claimRelD_shut`.
-/

namespace FlashVerify.Lane.Batch.K9ShutExit

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit
open OnBytes
open VerifiableInference.Desc.First (S Here)

/-- `putLink` writes only the mark: the rest is kept. -/
theorem rest_putLink (s : S) (L : Model.LinkCtx) : firstRest (s.putLink L) = firstRest s := by
  unfold S.putLink
  split
  · rfl
  · rfl
  · split <;> rfl
  · rfl

/-- **The core relation after `shut`**: core cells holding the handle of `shutCore (erased core)` stand
for the new state, the rest log copied. -/
theorem write_shut {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}
    {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) {L : Model.LinkCtx} (hL : s.link? = some L)
    (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH = firstSplit.handleC H cbF (K9ShutErase.shutCore (firstCore (eraseForms s))))
    (hI : Inv (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) :
    (firstRelHS Inv H hH).Rel (c', x.2)
      (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) :=
  firstRelH_frame h (rest_putLink s _) c'
    (by show digestOf c'.coreH = _; rw [K9ShutErase.shut_erasedCore s L hL]; exact hc) hI

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
  {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {encD : I.DeclC → ByteArray}

/-- **Close[2]'s exit law**: from the entry relation at `s` with a link open, the exit relation after
`shut`: new core cells (`write_shut`), the rest log and the hist cells copied. -/
theorem exit_claimRelD_shut
    {x : (ClaimRelWH ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH).Cells (F P)}
    {s : S} {R : Arm.RunCtx}
    (h : claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD x s R)
    {L : Model.LinkCtx} (hL : s.link? = some L) (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH = firstSplit.handleC H cbF (K9ShutErase.shutCore (firstCore (eraseForms s))))
    (hI : InvF ShapeOk RowsValid (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (hpend : ∀ d p, I.pendingDoor pl d p (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) =
      I.pendingDoor pl d p s)
    (hahead : ∀ d hh, I.ahead pl d (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) hh =
      I.ahead pl d s hh)
    (hother : ∀ d, I.OtherOk d s →
      I.OtherOk d (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)))
    (hform : ∀ hh, FormTie formVals Pt pl hh s →
      FormTie formVals Pt pl hh (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), x.2)
      (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) R := by
  obtain ⟨h1, w, hd, ⟨hh, hft, ht⟩, hw⟩ := h
  refine ⟨write_shut h1 hL c' hc hI, w, hd, ⟨hh, hform hh hft, ?_⟩, hw⟩
  obtain ⟨he, hla, hsa, ho, hcur⟩ := ht
  exact ⟨by rw [hpend, hahead]; exact he, hla, hsa, hother _ ho, hcur⟩

end FlashVerify.Lane.Batch.K9ShutExit
