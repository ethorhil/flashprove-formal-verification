import FlashVerify.Lane.Batch.K9ShutExit

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K9's `shut` keeps every stored form and every slot (closes close[2]'s `hform`; Batch (8))

`shut` writes `s.putLink (K9.closed L L.check.frame)` with a link open, and `K9.closed` keeps the live
check's frame as itself. So every frame copy (`frameAt`, the four copies of `Serial/Erase.lean` §2) is
unchanged, on the state and on its erasure; `formAt` reads the statement and those copies, and
`slotOf` (`Serial/ValueLaw.lean:105`) reads only those copies. Hence:

* `frameAt_shut`, `frameAt_erase_shut`: the frame copies are kept (state; erased state).
* `formAt_shut`: every stored form is kept.
* **`formTie_shut`**: `FormTie … h s → FormTie … h s'` (discharges `K9ShutExit`'s `hform`).
* `orderAll_shut`: `OrderAll s → OrderAll s'` (the first conjunct of `InvF` after `shut`).
* **`exit_claimRelD_shut'`**: close[2]'s exit law with `hform` discharged.

**Still bound:** `hI` (the rest of `InvF` after `shut`: `ShapeOk`, `RowsValid`, parameters of `InvF`),
`hpend`/`hahead`/`hother` (`ClaimIface` laws).

**First caller (ruling 216):** close[2]'s one-chunk duty (as `K9ShutExit`). Until it cites
`exit_claimRelD_shut'`, PROVED, NOT WIRED; inside the file, `formTie_shut` is cited by
`exit_claimRelD_shut'`.
-/

namespace FlashVerify.Lane.Batch.K9ShutForms

open FlashVerify.Contract
open FlashVerify.Contract.ArmCut
open FlashVerify.Pilot FlashVerify.Serial FlashVerify.Serial.ValueLaw
open FlashVerify.Serial.FirstSplit
open OnBytes
open VerifiableInference.Desc.First (S Here)

/-- `shut` keeps every frame copy. -/
theorem frameAt_shut (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) (cp : Copy) :
    Serial.frameAt (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) cp = Serial.frameAt s cp := by
  cases hh : s.here with
  | lay a =>
    simp only [S.link?, hh, Option.some.injEq] at hL; subst hL
    cases cp <;> simp [Serial.frameAt, S.putLink, hh, VerifiableInference.Desc.K9.closed]
  | att a =>
    simp only [S.link?, hh, Option.some.injEq] at hL; subst hL
    cases cp <;> simp [Serial.frameAt, S.putLink, hh, VerifiableInference.Desc.K9.closed]
  | head a =>
    by_cases ho : a.opened
    · simp only [S.link?, hh, ho, if_true, Option.some.injEq] at hL; subst hL
      cases cp <;> simp [Serial.frameAt, S.putLink, hh, ho, VerifiableInference.Desc.K9.closed]
    · simp [S.link?, hh, ho] at hL
  | _ => simp [S.link?, hh] at hL

/-- `shut` keeps every frame copy of the erased state. -/
theorem frameAt_erase_shut (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) (cp : Copy) :
    Serial.frameAt (eraseForms (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) cp =
      Serial.frameAt (eraseForms s) cp := by
  cases hh : s.here with
  | lay a =>
    simp only [S.link?, hh, Option.some.injEq] at hL; subst hL
    cases cp <;> simp [Serial.frameAt, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh,
      VerifiableInference.Desc.K9.closed]
  | att a =>
    simp only [S.link?, hh, Option.some.injEq] at hL; subst hL
    cases cp <;> simp [Serial.frameAt, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh,
      VerifiableInference.Desc.K9.closed]
  | head a =>
    by_cases ho : a.opened
    · simp only [S.link?, hh, ho, if_true, Option.some.injEq] at hL; subst hL
      cases cp <;> simp [Serial.frameAt, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh, ho,
        VerifiableInference.Desc.K9.closed]
    · simp [S.link?, hh, ho] at hL
  | _ => simp [S.link?, hh] at hL

/-- `shut` keeps every stored form. -/
theorem formAt_shut (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) (p : FPos) :
    formAt (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) p = formAt s p := by
  have hst : (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)).st = s.st := by
    unfold S.putLink; split <;> (try split) <;> rfl
  cases p with
  | sample o r m => simp only [formAt, hst]
  | «open» g r m => simp only [formAt, hst]
  | rowsC cp => simp only [formAt, frameAt_shut s L hL cp]
  | rowsKept cp k => simp only [formAt, frameAt_shut s L hL cp]
  | finRowC =>
    cases hh : s.here with
    | head a => by_cases ho : a.opened <;> simp [formAt, S.putLink, hh, ho]
    | _ => simp [formAt, S.putLink, hh]
  | finRowKept k =>
    cases hh : s.here with
    | head a => by_cases ho : a.opened <;> simp [formAt, S.putLink, hh, ho]
    | _ => simp [formAt, S.putLink, hh]

/-- `shut` keeps every slot of the erased state. -/
theorem slotOf_erase_shut (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) (p : FPos) :
    slotOf (eraseForms (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) p =
      slotOf (eraseForms s) p := by
  cases p <;> simp only [slotOf, frameAt_erase_shut s L hL]

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}

/-- **`FormTie` survives `shut`.** -/
theorem formTie_shut {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
    {h : Hist NL StageH} (s : S) (L : Model.LinkCtx) (hL : s.link? = some L)
    (ht : FormTie formVals Pt pl h s) :
    FormTie formVals Pt pl h (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) := by
  intro p c hp
  rw [formAt_shut s L hL] at hp
  rw [slotOf_erase_shut s L hL]
  exact ht p c hp

/-- **`OrderAll` survives `shut`.** -/
theorem orderAll_shut (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) (ho : OrderAll s) :
    OrderAll (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) := by
  intro p c hp
  rw [formAt_shut s L hL] at hp
  exact ho p c hp

variable {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
  {H : CutHashI} {hH : H.InStatement}
  {formVals : OnBytes.Form → ops.V} {Pt : Parts Pl NL StageH ops} {pl : Pl}
  {I : ClaimIface Pl NL StageH ops}
  {kw : Nat} {Wc : Type} {ws : WitSplit (CutW I) kw Wc} {cb : Wc → ByteArray}
  {HC : TypeMap} [ProvableType HC] {absH : HC (F P) → ByteArray}
  {encD : I.DeclC → ByteArray}

/-- **Close[2]'s exit law, `hform` discharged** (`formTie_shut`). -/
theorem exit_claimRelD_shut'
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
      I.OtherOk d (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) :
    claimRelD ShapeOk RowsValid H hH formVals Pt pl I ws cb HC absH encD ((c', x.1.2), x.2)
      (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) R :=
  K9ShutExit.exit_claimRelD_shut h hL c' hc hI hpend hahead hother
    (fun _ ht => formTie_shut s L hL ht)

end FlashVerify.Lane.Batch.K9ShutForms
