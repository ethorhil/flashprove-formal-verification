import FlashVerify.Lane.Prox.RecordCapacityObstruction
import FlashVerify.Lane.Prox.RecordWordBridges

/-! Axiom audit for the capacity diagnostic, lane Prox (step 4.6).

**A focused audit, deliberately: building this module does not import the full lane audit.**
`FlashVerify.Axioms.Lane.Prox` has a 338-module import closure; this file's is 33. Since
`tools/branch-check` builds exactly the modules the branch touched (changed files only --
it does NOT add the lane audit file unconditionally), putting these three lines here costs a
~34-module gate instead of a ~340-module one for the same evidence.

`Axioms.Lane.Prox` should pick up the `RecordCapacityObstruction` import the next time a
change already forces the full-lane audit to rebuild, so this is never paid for on its own. -/

-- The capacity decision is shown to DISCRIMINATE: a `decide +kernel` that cannot refuse is
-- no evidence for the four `*_capacity` passes at the real carriers.
#print axioms FlashVerify.Lane.Prox.Record.capacityAtBound_capacity
#print axioms FlashVerify.Lane.Prox.Record.capacityOverBound_not_capacity
#print axioms FlashVerify.Lane.Prox.Record.rowCapacity_discriminates

-- The words-below-prime bridges. B1a carries its own discrimination, for the same reason the
-- capacity pair does: a kernel decision never shown to refuse is not evidence.
#print axioms FlashVerify.Lane.Prox.Words.fieldPrimeWord_toNat
#print axioms FlashVerify.Lane.Prox.Words.fieldPrimeWord_toNat_ne_one
#print axioms FlashVerify.Lane.Prox.Words.all_and_iff
