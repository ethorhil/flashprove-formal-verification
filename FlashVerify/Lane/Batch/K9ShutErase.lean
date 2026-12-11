import FlashVerify.Serial.FirstRelHBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K9's `shut` (close[2]) respects erasure (D8, close[2] case; Batch (8), ruling 243)

Close[2] of every link is upstream's `K9.shut p piece` (`Johnson/Desc/First/Batch/Place.lean:56-67`): with a
link open (`s.link? = some L`) it writes `s.putLink (K9.closed L L.check.frame)`; `K9.closed`
(`Batch/Text.lean:214-216`) keeps the live check's frame AS ITSELF, sets `inLink := false`, `list.walked := true`,
`done := true`. Only `here` changes. This file proves the erasure-congruence case for it:

* `shutHere`: the write on the mark alone.
* **`shutCore`**: the core with `here` replaced by `shutHere here`.
* **`shut_erasedCore`**: with a link open, the erased core after the write is `shutCore` of the erased core
  before. Proof by cases on the mark.

(`closed` copies `L.check.frame` unchanged, so the frame's forms are the same forms: the copy half of ruling
294/299's frame form-fits row for `shut`, at the erased-core layer only. The form-fits statement itself is
`ShapeOk`'s and is NOT proved here.)

**Not covered:** `Inv s'` for the state after `shut`; close[0] (`oneEquation`).

**First caller (ruling 216):** Batch's close[2] one-chunk duty at each link (the K9 zero-round block after
chunk D, `docs/lane-notes/batch8-chunkD-q-plan.md` §3/§9), for its record write. Until it cites this file,
PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K9ShutErase

open FlashVerify.Serial
open OnBytes
open VerifiableInference.Desc.First (S Here)

/-- `shut`'s write on the mark: the open link's record closed, its frame kept. -/
def shutHere (h : Here) : Here :=
  match h with
  | .lay a => .lay { a with L := VerifiableInference.Desc.K9.closed a.L a.L.check.frame }
  | .att a => .att { a with L := VerifiableInference.Desc.K9.closed a.L a.L.check.frame }
  | .head a =>
    if a.opened then .head { a with L := VerifiableInference.Desc.K9.closed a.L a.L.check.frame }
    else h
  | _ => h

/-- **`shut`'s erased core**: only the mark moves. -/
def shutCore (c : FirstCore) : FirstCore :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, shutHere c.2.2.2.2)

/-- **`shut`'s write respects erasure**: with a link open, the erased core after the write is `shutCore`
of the erased core before. -/
theorem shut_erasedCore (s : S) (L : Model.LinkCtx) (hL : s.link? = some L) :
    firstCore (eraseForms (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame))) =
      shutCore (firstCore (eraseForms s)) := by
  cases hh : s.here with
  | lay a =>
    simp only [S.link?, hh, Option.some.injEq] at hL
    subst hL
    simp [shutCore, shutHere, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh,
      VerifiableInference.Desc.K9.closed]
  | att a =>
    simp only [S.link?, hh, Option.some.injEq] at hL
    subst hL
    simp [shutCore, shutHere, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh,
      VerifiableInference.Desc.K9.closed]
  | head a =>
    by_cases ho : a.opened
    · simp only [S.link?, hh, ho, if_true, Option.some.injEq] at hL
      subst hL
      simp [shutCore, shutHere, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck, S.putLink, hh,
        ho, VerifiableInference.Desc.K9.closed]
    · simp [S.link?, hh, ho] at hL
  | _ => simp [S.link?, hh] at hL

end FlashVerify.Lane.Batch.K9ShutErase
