import FlashVerify.Lane.Batch.DoorClosed
import FlashVerify.Lane.Batch.K10TieRight

/-!
# The Ψ adder for `linTie`'s third tie run

What the third run of `linTie` (U `OnBytes/Model/Tail.lean:945-949`) puts on a column of
`gtTree[mu]` row 0, in the field.

## The adder was already proved, and not by this lane's own earlier reading of it

I expected to build the adder and found it built. **`DoorClosed.readV_runLoop0` is the Ψ adder, and
it is fully general in `kc`, `w`, `first`, `count` and `L`** — it is not specialised to the first
two tie runs. What is specialised to those runs is `DoorClosed.tieLeft_entry` (it takes `s.J = 1`)
and `tie_entry_running`; the *adder* under them was always general, and `readV_runLoop0` is exactly
the `w0 = 0` case, which is this run's (`Run2.w0` defaults to 0 and the literal does not set it).

So the remaining content of this run was never the adder. It is the **composition**: putting
`K10TieRight.tieRight_entry` into that general adder, so the column value is stated in `gam` and
`lo` rather than in an opaque `wr`. That is what this file does, and it is two rewrites.

**This file is therefore a consumer of `DoorClosed`.** The lead parked `DoorClosed` and ruled that
the park lifts "when something inside it gains a consumer, not when something beside it does".
`readV_runLoop0` now has one. Reporting that, not acting on it: the park is the lead's call.

## What is still not here

The run descriptor's `first` is `0` and the window is `r.first - R.L0` after `pushRun` subtracts the
row's `L0` (U `Trees.lean:305-310`), so `first` is left abstract here rather than pinned to `0`.
Pinning it needs `R.L0 = 0` for `gtTree[mu]` row 0, which is a fact about the row's layout and not
about the adder. Nothing below assumes it.

Also not here: `runFits` for this run, which is what licenses the `first + n ≤ L.size` hypothesis
from upstream's own guard rather than from the caller.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10TieRightRun

open OnBytes (E mulE zeroE)
open OnBytes.Model (ShP tieRight runLoop)
open OnBytes.Slice (readE readV readE_mul)

/-- **The third run's weight at place `p`, read in the field.** `readV` is `readE` of the entry
(U `Slice/ProgField.lean:82`), so this is `tieRight_entry` pushed through `readE_mul`. -/
theorem readV_tieRight {s : ShP} {lo gam wr : Array E}
    (hlo : lo.size = s.J) (hgam : gam.size = s.k)
    (hw : tieRight s lo gam = some wr) {p : Nat} (hp : p < s.J * s.k) :
    readV wr p = readE (gam.getD (p / s.J) zeroE) * readE (lo.getD (p % s.J) zeroE) := by
  show readE (wr.getD p zeroE) = _
  rw [K10TieRight.tieRight_entry hlo hgam hw hp, readE_mul]

/-- **The Ψ adder for the third tie run.** After the run, column `x` of the row's weights has
gained `kc · gam[(x - first) / J] · lo[(x - first) % J]` on the window
`[first, first + J·k)`, and nothing off it.

`kc` is left abstract: at the call site it is `mulE k (subE zeroE lead)` — the claim's weight times
the run's `coef` (U `Trees.lean:305`) — and decomposing it is a separate step that needs `readE` of
`subE`, not this one. -/
theorem thirdRun_col {s : ShP} {lo gam wr : Array E} (kc : E)
    (hlo : lo.size = s.J) (hgam : gam.size = s.k)
    (hw : tieRight s lo gam = some wr)
    (L : Array E) (first : Nat) (hL : first + s.J * s.k ≤ L.size) (x : Nat) :
    readV (runLoop kc wr 0 first (s.J * s.k) 0 L) x =
      readV L x +
        (if first ≤ x ∧ x < first + s.J * s.k then
          readE kc * (readE (gam.getD ((x - first) / s.J) zeroE) *
                      readE (lo.getD ((x - first) % s.J) zeroE))
         else 0) := by
  rw [DoorClosed.readV_runLoop0 kc wr first (s.J * s.k) L hL x]
  congr 1
  unfold DoorClosed.runVal
  by_cases h : first ≤ x ∧ x < first + s.J * s.k
  · rw [if_pos h, if_pos h, readV_tieRight hlo hgam hw (by omega)]
  · rw [if_neg h, if_neg h]

end FlashVerify.Lane.Batch.K10TieRightRun
