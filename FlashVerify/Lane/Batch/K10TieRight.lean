import OnBytes.Model.FormF

/-!
# `tieRight`'s entry-by-entry closed form (chunk D's third tie run)

The weights of `linTie`'s **third** run — the one `DoorClosed` does not cover.

**Why this run and not the other two.** `linTie` (U `OnBytes/Model/Tail.lean:936`) hands `t2Lin`
three run descriptors: two on `ZZ`'s `zzRowTies` carrying `tieLeft`'s weights, and a third on
`gtTree[mu]` row 0 carrying **`tieRight`'s** weights `wr`, with coefficient `subE zeroE lead` and
length `s.J * s.k`. `DoorClosed` has `tieLeft_entry` and `tie_entry_running` for the first two and
nothing for the third. *(Q1b, settled in `docs/lane-notes/q1b-third-tie-run.md`.)*

**Why it is cheap.** `tieRight` (U `OnBytes/Model/FormF.lean:211`) has **no `lanes` split and no
`radixPower` scaling** — unlike `tieLeft` (`:197`), which has both. It is a plain product of two
`getD`s over `p < s.J * s.k`, and its own docstring states the closed form: `w[c * J + x] =
gam[c] * lo[x]`. **It also needs no `s.J = 1` specialisation, which `DoorClosed.tieLeft_entry`
does take.** So the covered lemma is the specialised harder one and this, the uncovered one, is the
general easier one.

**Length agreement, as a corroboration rather than an assumption:** the run descriptor's
`n := s.J * s.k` is exactly `tieRight`'s `Array.range (s.J * s.k)`. The two readings agree without
either being derived from the other.

**Not here:** the Ψ adder over `gtTree[mu]` row 0, which is what this lemma is for. This file is the
weight closed form only.
-/

-- `lake env lean` ignores the lakefile's `leanOptions` (docs/lean-pitfalls.md), so set them here.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10TieRight

open OnBytes (E mulE zeroE)
open OnBytes.Model (ShP tieRight)

/-- **`tieRight` returns, under its two size guards.** Stated separately because every use needs it
and the guard is the only way the function fails. -/
theorem tieRight_isSome {s : ShP} {lo gam : Array E}
    (hlo : lo.size = s.J) (hgam : gam.size = s.k) :
    tieRight s lo gam =
      some ((Array.range (s.J * s.k)).map fun p =>
        mulE (gam.getD (p / s.J) zeroE) (lo.getD (p % s.J) zeroE)) := by
  unfold tieRight
  simp [hlo, hgam]

/-- **The entry-by-entry closed form**: place `p` of the right weights is `gam[p / J] * lo[p % J]`.
This is the third tie run's weight at each of its `s.J * s.k` places. -/
theorem tieRight_entry {s : ShP} {lo gam w : Array E}
    (hlo : lo.size = s.J) (hgam : gam.size = s.k)
    (h : tieRight s lo gam = some w) {p : Nat} (hp : p < s.J * s.k) :
    w.getD p zeroE = mulE (gam.getD (p / s.J) zeroE) (lo.getD (p % s.J) zeroE) := by
  rw [tieRight_isSome hlo hgam] at h
  obtain rfl := Option.some.inj h
  simp [Array.getD, hp]

/-- **The length of the third run's weight array**, which the run descriptor states as
`n := s.J * s.k`. -/
theorem tieRight_size {s : ShP} {lo gam w : Array E}
    (hlo : lo.size = s.J) (hgam : gam.size = s.k) (h : tieRight s lo gam = some w) :
    w.size = s.J * s.k := by
  rw [tieRight_isSome hlo hgam] at h
  obtain rfl := Option.some.inj h
  rw [Array.size_map, Array.size_range]

/-! ### The orientation control

**Why this is here and not in a log.** The first control on this lemma was an index-swapped goal
offered to the same proof script. It errored by `(deterministic) timeout at whnf` rather than by
refutation, and **a control that fails for the wrong reason is indistinguishable from a control that
did not run** — a timeout is also what a true-but-hard statement produces. Symbolic `mulE` is exactly
the word arithmetic `whnf` cannot settle (docs/lean-pitfalls.md), so no must-fail control of that
shape can be trusted on this definition.

So the control below is **positive**: it computes the entry at a concrete point, computes that the
two orientations differ there, and therefore *refutes* the swapped reading. All three are theorems,
and a timeout would be a visible failure rather than a silent pass.

**The point must have `p / J ≠ p % J`, so `J = 1` cannot host it.** At `J = 1` every orientation
agrees and the control would be vacuous. `J = 2`, `p = 1` is the smallest instance that discriminates
(`1 / 2 = 0`, `1 % 2 = 1`).

**What it establishes:** the lemma is not symmetric in its two indices and not vacuous — a lemma that
were either could not yield a value that refutes its own mirror image. **What it does not establish:**
that the orientation matches upstream's *intent*. That is corroborated separately and independently by
`tieRight`'s own docstring (U `OnBytes/Model/FormF.lean:205-210`), which states `w[c * J + x] =
gam[c] * lo[x]` and says "tieRight here writes the same order out as p / J and p % J". Two readings,
neither derived from the other.
-/

/-- J = 2, k = 2, so `J * k = 4` and at `p = 1` the two indices differ. -/
def sC : ShP := { J := 2, k := 2 }

def loC  : Array E := #[E.mk3 1 0 0, E.mk3 2 0 0]
def gamC : Array E := #[E.mk3 3 0 0, E.mk3 5 0 0]

/-- **Control, part 1.** The entry at `p = 1` on concrete inputs:
`gam[1 / 2] * lo[1 % 2] = gam[0] * lo[1] = 3 * 2`. -/
theorem ctlValue (W : Array E) (h : tieRight sC loC gamC = some W) :
    W.getD 1 zeroE = mulE (E.mk3 3 0 0) (E.mk3 2 0 0) := by
  have H := tieRight_entry (s := sC) (lo := loC) (gam := gamC)
    (by simp [sC, loC]) (by simp [sC, gamC]) h (p := 1) (by simp [sC])
  simpa [sC, loC, gamC] using H

/-- **Control, part 2.** At this point the two orientations are different field elements:
`3 * 2` is not `5 * 1`. Kernel computation, so it cannot be a timeout read as a refutation. -/
theorem ctlDiffer :
    mulE (E.mk3 3 0 0) (E.mk3 2 0 0) ≠ mulE (E.mk3 5 0 0) (E.mk3 1 0 0) := by decide

/-- **Control, part 3 — the discriminating statement.** The swapped reading
`gam[p % J] * lo[p / J] = gam[1] * lo[0]` is **false** of the real entry. Refuted, not merely
unproved. -/
theorem ctlRefute (W : Array E) (h : tieRight sC loC gamC = some W) :
    W.getD 1 zeroE ≠ mulE (E.mk3 5 0 0) (E.mk3 1 0 0) := by
  rw [ctlValue W h]
  exact ctlDiffer

end FlashVerify.Lane.Batch.K10TieRight
