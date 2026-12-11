import FlashVerify.Serial.ValueLaw
import FlashVerify.Serial.FirstShapeOk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Head's steps keep `InvF` (ruling 300; head-6, 15 Nov 2026)

Ruling 300: Head's record relation fixes `Inv := InvF ShapeOk RowsValid` (chain 1's cut law,
`Serial/ValueLaw.lean:227`), with `ShapeOk` and `RowsValid` left as instance parameters (Enc's 294
composite widens `ShapeOk` at the frame paths). Head owns the two Inv-kept proofs (K11's decision,
K6's decision). This file is the common part.

* **`SameForms s s'`**: `s'` holds `s`'s stored forms in the same places and around the same
  surroundings: the same statement `st`, the same walk check, the same frame at every copy
  (`frameAt`), the same form at every position (`formAt`). K11's and K6's writers change only
  `rowsOwed` and fields of the head mark that hold no form (`F`, `wo`, `Fm`, `slot`, `x`, `squaresP`),
  so they give it (`K11Plan.sameForms_decide`, `K6Stored.sameForms_k6Decided`).
* **`ShapeStable ShapeOk`, `RowsStable RowsValid`**: what `InvF`'s two parameters must satisfy for a
  form-keeping step to keep them: they do not change under `SameForms`. These are NAMED properties of
  the PARAMETERS (owed by whoever fixes them), not assumptions about a run or a proof. They rule out a
  `ShapeOk`/`RowsValid` that reads a field Head's steps write (the ledger `F`, the merge output, the
  heard value); a parameter that reads only `st`, the frames and the forms satisfies them.
  `shapeStable_first`: today's `FirstShapeOk.ShapeOk` (it reads `s.st` only) satisfies the first, so
  the property is not vacuous at the current instance. A widened `ShapeOk` (294) must be re-checked.
* **`invF_of_same`**: under the two properties, `SameForms` keeps `InvF` (order by the same forms,
  shape and rows by the properties).

**Layer.** The relation layer: `Inv` of the record behind the cut cells. Nothing here is a circuit fact.
-/

namespace FlashVerify.Lane.Head.InvFKeep

open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw (InvF)
open VerifiableInference.Desc.First (S)

/-- **`s'` holds `s`'s stored forms in the same places** (same statement, walk check, frames, forms). -/
def SameForms (s s' : S) : Prop :=
  s'.st = s.st ∧ s'.check = s.check ∧ (∀ cp, frameAt s' cp = frameAt s cp) ∧
    (∀ p, formAt s' p = formAt s p)

theorem SameForms.refl (s : S) : SameForms s s := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem SameForms.trans {s s' s'' : S} (h : SameForms s s') (h' : SameForms s' s'') :
    SameForms s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun cp => (h'.2.2.1 cp).trans (h.2.2.1 cp),
    fun p => (h'.2.2.2 p).trans (h.2.2.2 p)⟩

/-- `SameForms` from its pieces: the statement and walk check, the frames, and the finish's row. -/
theorem sameForms_of {s s' : S} (hst : s'.st = s.st) (hck : s'.check = s.check)
    (hfr : ∀ cp, frameAt s' cp = frameAt s cp) (hfc : formAt s' .finRowC = formAt s .finRowC)
    (hfk : ∀ k, formAt s' (.finRowKept k) = formAt s (.finRowKept k)) : SameForms s s' := by
  refine ⟨hst, hck, hfr, fun p => ?_⟩
  cases p with
  | sample o r m => simp only [formAt, hst]
  | «open» g r m => simp only [formAt, hst]
  | rowsC cp => simp only [formAt, hfr]
  | rowsKept cp k => simp only [formAt, hfr]
  | finRowC => exact hfc
  | finRowKept k => exact hfk k

/-- **NAMED PROPERTY of the parameter `ShapeOk`**: unchanged under `SameForms`. -/
def ShapeStable (ShapeOk : S → FPos → OnBytes.Form → Prop) : Prop :=
  ∀ s s' p c, SameForms s s' → ShapeOk s p c → ShapeOk s' p c

/-- **NAMED PROPERTY of the parameter `RowsValid`** (read on the erased state): unchanged under
`SameForms`. -/
def RowsStable (RowsValid : S → Prop) : Prop :=
  ∀ s s', SameForms s s' → RowsValid (eraseForms s) → RowsValid (eraseForms s')

/-- **A form-keeping step keeps `InvF`**, given the two properties of its parameters. -/
theorem invF_of_same {ShapeOk : S → FPos → OnBytes.Form → Prop} {RowsValid : S → Prop}
    (hS : ShapeStable ShapeOk) (hR : RowsStable RowsValid) {s s' : S} (h : SameForms s s')
    (hi : InvF ShapeOk RowsValid s) : InvF ShapeOk RowsValid s' :=
  ⟨fun p c hc => hi.1 p c ((h.2.2.2 p).symm.trans hc),
   fun p c hc => hS s s' p c h (hi.2.1 p c ((h.2.2.2 p).symm.trans hc)),
   hR s s' h hi.2.2⟩

/-- **Non-vacuity at today's instance**: the first chain's `ShapeOk` reads only `s.st`, so it is
`ShapeStable`. -/
theorem shapeStable_first : ShapeStable FirstShapeOk.ShapeOk := by
  intro s s' p c h hs
  unfold FirstShapeOk.ShapeOk at hs ⊢
  intro f hf
  rw [h.1] at hf ⊢
  exact hs f hf

/-! ## `FormTie` is kept too (for `cut₁`'s law, head-6) -/

/-- The erased state's frames are the erased frames. -/
theorem frameAt_erase (s : S) (cp : Copy) : frameAt (eraseForms s) cp = (frameAt s cp).map eraseFrame := by
  obtain ⟨st, book, roots, ro, fl, ck, out, here, req⟩ := s
  cases cp <;> cases here <;> rfl

/-- A form-keeping step keeps every position's slot (on the erased state). -/
theorem slotOf_same {s s' : S} (h : SameForms s s') (p : FPos) :
    ValueLaw.slotOf (eraseForms s') p = ValueLaw.slotOf (eraseForms s) p := by
  cases p <;> simp only [ValueLaw.slotOf, frameAt_erase, h.2.2.1]

/-- **A form-keeping step keeps `FormTie`** (same hist): the forms and their slots are unchanged. -/
theorem formTie_same {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValueLaw.ValOps}
    {formVals : OnBytes.Form → ops.V} {Pt : ValueLaw.Parts Pl NL StageH ops} {pl : Pl}
    {hh : ValueLaw.Hist NL StageH} {s s' : S} (h : SameForms s s')
    (ht : ValueLaw.FormTie formVals Pt pl hh s) : ValueLaw.FormTie formVals Pt pl hh s' := by
  intro p c hc
  rw [slotOf_same h p]
  exact ht p c ((h.2.2.2 p).symm.trans hc)

end FlashVerify.Lane.Head.InvFKeep
