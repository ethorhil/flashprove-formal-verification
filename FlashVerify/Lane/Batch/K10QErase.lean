import FlashVerify.Serial.FirstRelHBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The closing's erased core is a function of the erased core (D8, closing case; Batch (8), ruling 243)

The erasure-congruence row (UNOWNED, sizing note `front44-4-relf-bridge.md`; ruling 243 gives Batch the
close[0]/close[1]/close[2] cases) asks, for a writer of chain 1's record, that its effect on
`firstCore ∘ eraseForms` be fixed by the erased core and the witness. `FirstRelHBlock.PutRecErasedCore g`
is that statement for the closing's write `K9.putRec`. This file **proves** it for a concrete `g`:

* `liveC`, `putLiveC`: `S.live` / `S.putLive` read on the core's `(here, check)` alone (upstream
  `Johnson/Desc/First/State.lean:429-441, :582-599`: both touch only `here` and `check`).
* **`closeCore`** (`g`): `(stErase r.st, r.owed, failed, check', here')` with `(here', check')` the core's
  live check replaced by the erased `{ live with frame := r.frame }`.
* **`putRec_erasedCore`**: `PutRecErasedCore closeCore`. Proof by cases on the mark.

So a writer that holds the opened erased core and the record computes the new erased core in-circuit,
and `firstRelH_putRec_fn` gives the new relation (`K10QExit.write_putRec`). **This is the WRITE half of
close[1]'s erasure congruence only** (rulings 302/303): the record `r` is computed by `Close.kind P` from
`recOf s`, whose `st` and `live.frame` are not erased, and that the kind's step respects erasure is NOT
proved here. **Not covered here (still owed):** that kind-step half; `Inv s'` (`InvF` at `putRec s r`:
the row's "must keep `Inv`"); the frame form-fits preservation of ruling 294/299; close[0]
(`oneEquation`). (close[2], `shut`: `K9ShutErase`.)

**Cited by** `K10QExit.write_putRec`, which `K10QExit.exit_claimRelD` (chunk D's exit law) cites.
**First caller of that chain (ruling 216):** chunk D's one-chunk duty at each link's close[1] (D6 of
`docs/lane-notes/batch8-chunkD-q-plan.md`). Until the duty cites it, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K10QErase

open FlashVerify.Serial
open OnBytes
open VerifiableInference.Desc.First (S Here)

/-- `S.live` on `(here, check)`. -/
def liveC (h : Here) (ck : Model.ChainCheck) : Model.ChainCheck :=
  match h with
  | .lay a => a.L.check
  | .att a => a.L.check
  | .head a => if a.opened then a.L.check else ck
  | _ => ck

/-- `S.putLive` on `(here, check)`. -/
def putLiveC (h : Here) (ck c : Model.ChainCheck) : Here × Model.ChainCheck :=
  match h with
  | .lay a => (.lay { a with L := { a.L with check := c } }, ck)
  | .att a => (.att { a with L := { a.L with check := c } }, ck)
  | .head a => if a.opened then (.head { a with L := { a.L with check := c } }, ck) else (h, c)
  | _ => (h, c)

/-- **The closing's erased core**: the statement replaced (erased), the debt replaced, the live check's
frame replaced (erased). -/
def closeCore (c : FirstCore) (r : VerifiableInference.Desc.First.Close.Rec) : FirstCore :=
  let p := putLiveC c.2.2.2.2 c.2.2.2.1
    (eraseCheck { liveC c.2.2.2.2 c.2.2.2.1 with frame := r.frame })
  (stErase r.st, r.owed, c.2.2.1, p.2, p.1)

/-- **The closing's write respects erasure** (`PutRecErasedCore`, closing case). -/
theorem putRec_erasedCore : PutRecErasedCore closeCore := by
  intro s r
  cases hh : s.here with
  | head a =>
    by_cases ho : a.opened
    · simp [closeCore, liveC, putLiveC, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck,
        VerifiableInference.Desc.K9.putRec, S.putLive, S.live, S.link?, S.putLink, hh, ho]
    · simp [closeCore, liveC, putLiveC, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck,
        VerifiableInference.Desc.K9.putRec, S.putLive, S.live, S.link?, hh, ho]
  | _ =>
    simp [closeCore, liveC, putLiveC, firstCore, eraseForms, eraseHere, eraseLink, eraseCheck,
      VerifiableInference.Desc.K9.putRec, S.putLive, S.live, S.link?, S.putLink, hh]

end FlashVerify.Lane.Batch.K10QErase
