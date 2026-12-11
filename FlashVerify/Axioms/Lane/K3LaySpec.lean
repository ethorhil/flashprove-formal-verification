import FlashVerify.Lane.Lookup.K3LaySpec

/-! Axiom audit for K3-lay's local spec (`Lane/Lookup/K3LaySpec.lean`), step 4.6.

**This file is REDUNDANCY, not a fix. It closes no gap.** All five of these theorems are *also*
audited in the lane aggregator, `FlashVerify/Axioms/Lane/Lookup.lean:697-701`, which imports
`K3LaySpec` at `:35`. They were covered there before this file existed.

**Why it is still worth having.** `branch-check` builds the modules a branch touches. A branch that
changes `K3LaySpec.lean` and nothing under `FlashVerify/Axioms/**` does **not** build the
aggregator, so that gate prints none of the five — and the aggregator's closure is far larger than
this file's, so pulling it in just to see them is expensive. This file lets such a gate audit them
cheaply. The aggregator remains the coverage of record.

**Being imported by nothing is fine.** The full-set build (`tools/all-modules` with
`tools/known-breaks`, on `main` at `47070b81`) builds every module rather than a root closure.
**Deliberately not written here: "the integrator may add the import."** Four focused audit files
say that and not one of the four was ever imported
(`docs/lane-notes/K3-piece4-sizing.md` §17), so it is not a safety net.

**15 Nov (W3):** `k3LayOwes_lay`'s statement changed (lens onto a block-local `Lloc` with a
projection and a down-direction, not onto `layQ`); its name is kept, so both audit lines still
name it. Touched in the same change so the gate prints it.
-/

#print axioms FlashVerify.Lane.Lookup.K3LaySpec.decide_of_run
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.segment_decide
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.owes_lay
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.owes_step
#print axioms FlashVerify.Lane.Lookup.K3LaySpec.k3LayOwes_lay
