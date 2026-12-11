import FlashVerify.Contract.Channels

/-!
# Step 4.1 contract, part 5: chunking and transcript binding (docs/contract.md section 5)

How one transcript, one set of roots and draws, and the carried state stay bound when the layout
is cut into tables and rows, inside the one theorem. The device is the sequence channel
(`seqChannel`) with the chain carry inside the carried value, and the rule that every other channel
is a *functional fact* whose inputs are the puller's own cells.

**Why this binds.** A sequence message `(k, x, xEnd)` guarantees `Completes k x xEnd`: the rest of
the run exists from `x`. A row at `k` holds `x`, its witness cells `w` and `x'`; it pulls
`(k + 1, x', xEnd)` and pushes `(k, x, xEnd)`; its soundness is `SeqSpec.completes_step`
(`SeqRow.pushes` below): the gadget's spec gives `step k x w = some x'`, the pulled guarantee gives
the rest. The chain value `rho`, the roots so far and the round count live *inside* `x`
(`ChainCarry`), so the Fiat-Shamir chain is threaded by the same messages as the block state: a
row's round facts (`roundChannel`, functional) take `rho` from `x` and give the `rho` that goes into
`x'`. No two rows have to agree on anything through a shared existential: each only extends the
completion it pulled. The arm's top row pulls `(0, x₀, xEnd)` with `x₀` built from public cells and
the public-file constants, and tests `xEnd` (`ArmEnds`); the final `B` is read off the existential
witnesses of that one pull (`SeqRow.anchor`).

**What the layout may change.** How many rows a block takes (one per sumcheck round, per block,
per link), which table holds which rows, which facts are shared chips and which are inlined, the
cell encoding of the carried state (`StateRel.Cells`), the order of tables. None of these touch
`MainStatement`; each needs only the row obligations below.

**Two granularities, one device.** A block cut into chunks is a sequence of its own (`σ` the
block's internal state, `ω k` the chunk's rounds and columns); its last position carries the
block's output state, and the block-level step follows by a lane-internal lemma (`decide` as a fold
of chunk steps). The arm is the sequence over the chain's blocks (`ArmSeq`).
-/

namespace FlashVerify.Contract

/-! ## 1. The row obligations of a sequence channel -/

/-- **A sequence row** at a fixed position `k` of `Q`. It holds the carried cells `x`, the witness
cells `w` (layout free) and the next cells `x'`; it pulls `(k + 1, x', xEnd)` and pushes
`(k, x, xEnd)`. Its one obligation: the gadget's spec implies the sequence's step. -/
structure SeqRow (Q : SeqSpec) (R : StateRel Q.σ) (k : ℕ) where
  /-- the witness cells -/
  W : TypeMap
  [instW : ProvableType W]
  /-- what the witness cells mean -/
  witOf : W (F P) → Q.ω k
  /-- the step gadget: carried cells and witness cells to the next carried cells -/
  circuit : FormalCircuit (F P) (ProvablePair R.Cells W) R.Cells
  sound : ∀ (x : R.Cells (F P)) (w : W (F P)) (x' : R.Cells (F P)),
    circuit.Spec (x, w) x' → Q.step k (R.abs x) (witOf w) = some (R.abs x')

attribute [instance] SeqRow.instW

/-- **The row rule.** What a sequence row pushes follows from its gadget and what it pulled. This
is the whole of a sequence row's soundness at the value level; the CLean row (pull, gadget, push)
adds only bookkeeping. `k + 1 < P`: positions fit in a cell. -/
theorem SeqRow.pushes {Q : SeqSpec} {R : StateRel Q.σ} {k : ℕ} (row : SeqRow Q R k) (name : String)
    (data : ProverData (F P)) (hk : k < Q.len) (hkP : k + 1 < P)
    (x : R.Cells (F P)) (w : row.W (F P)) (x' xEnd : R.Cells (F P))
    (hspec : row.circuit.Spec (x, w) x')
    (hpull : (seqChannel Q R name).Guarantees (((k + 1 : ℕ) : F P), x', xEnd) data) :
    (seqChannel Q R name).Guarantees (((k : ℕ) : F P), x, xEnd) data := by
  change Q.Completes ((k + 1 : ℕ) : F P).val (R.abs x') (R.abs xEnd) at hpull
  change Q.Completes ((k : ℕ) : F P).val (R.abs x) (R.abs xEnd)
  rw [ZMod.val_natCast_of_lt hkP] at hpull
  rw [ZMod.val_natCast_of_lt (by omega : k < P)]
  exact Q.completes_step hk (row.sound x w x' hspec) hpull

/-- **The last row** of a sequence pushes `(len, xEnd, xEnd)` with no pull: nothing is left. -/
theorem SeqRow.last (Q : SeqSpec) (R : StateRel Q.σ) (name : String) (data : ProverData (F P))
    (hP : Q.len < P) (xEnd : R.Cells (F P)) :
    (seqChannel Q R name).Guarantees (((Q.len : ℕ) : F P), xEnd, xEnd) data := by
  change Q.Completes ((Q.len : ℕ) : F P).val (R.abs xEnd) (R.abs xEnd)
  rw [ZMod.val_natCast_of_lt hP]
  exact Q.completes_end _

/-- **The anchor.** Whoever pulls `(0, x₀, xEnd)` holds the whole run from `x₀` to `xEnd`: its
existential witnesses are the per-position witnesses (the rounds' items and nonces, the opened
leaves) from which `B` is built. -/
theorem SeqRow.anchor {Q : SeqSpec} {R : StateRel Q.σ} (name : String) (data : ProverData (F P))
    (x₀ xEnd : R.Cells (F P))
    (h : (seqChannel Q R name).Guarantees ((0 : F P), x₀, xEnd) data) :
    Q.Runs (R.abs x₀) (R.abs xEnd) := by
  change Q.Completes (0 : F P).val (R.abs x₀) (R.abs xEnd) at h
  rw [ZMod.val_zero] at h
  exact h

/-! ## 2. Rows that share one shape across positions

A table whose rows stand at many positions (all 1,046 sumcheck rounds of one K3 place, say) makes
the position a cell: the row holds `k`, pulls `(k + 1, …)` and pushes `(k, …)`, and its gadget is
one circuit whose spec at cell value `k` is `Q.step k`. This is `SeqRow` with `witOf` and `sound`
read at the cell's value; the public tests on `k` (`k < len`, `k + 1 < P`) are range checks on the
cell. Which of the two shapes a lane uses is layout. -/

structure SeqRowAt (Q : SeqSpec) (R : StateRel Q.σ) where
  W : TypeMap
  [instW : ProvableType W]
  witOf : (k : ℕ) → W (F P) → Q.ω k
  /-- input: the position cell, the carried cells, the witness cells -/
  circuit : FormalCircuit (F P) (ProvablePair field (ProvablePair R.Cells W)) R.Cells
  sound : ∀ (k : F P) (x : R.Cells (F P)) (w : W (F P)) (x' : R.Cells (F P)),
    circuit.Spec (k, x, w) x' → k.val < Q.len ∧ Q.step k.val (R.abs x) (witOf k.val w) = some (R.abs x')

attribute [instance] SeqRowAt.instW

/-! ## 3. The transcript inside the carry

For a chain arm, `σ = S × ChainCarry` (`ArmSeq`). A block row's witness cells hold its rounds'
message words and nonces and its opened leaves; the row

1. pulls one `roundChannel` fact per round, with `rho` = the carry's `rho` for the first round and
   each round's `next` for the following one (binding by the row's own cells), so the carry out has
   `rho := the last next`, `round := round + rounds`, `roots := roots ++ the roots among the
   items`, `work := work ∧ every round's fact exists` (a `roundChannel` fact exists only where
   `queryW` succeeded, so the work test passed);
2. pulls one `forestChannel` fact per (round, tree) opened, whose positions are the round's drawn
   positions (sorted, deduplicated: the forest's slot row) and whose roots are the carry's roots at
   the trees' numbers (or the given roots of stored tables);
3. runs the block gadget (`BlockGadget`) on the round views (`roundViewOf` of the items and the
   drawn cells) and the opened columns (`colsOf`), from the carried block state to the next.

`ArmSeq`'s step function (4.3, `Ledger.ArmIsFold`) is exactly 1–3 at the value level, so that
`SeqRow.sound` for a block row is the conjunction of the three facts' specs. Nothing else is
needed to keep the transcript, the roots, the draws and the state bound: they travel in one
message. -/

/-! ## 4. The one free constant

The exported ensemble is one constant, say `theEnsemble nP nO : Ensemble (F P) (PubIn nP nO)`, and
the main theorem is `MainStatement nP nO (theEnsemble nP nO)`. `lake exe export_main` prints
`theEnsemble`'s Rust. Changing tables, rows, chips or cell encodings changes `theEnsemble` and its
proof; it never changes `PubIn`, `SoundSpec`, `MainStatement`, `CompletenessStatement`, nor the
meaning functions of `Contract.Repr`. A physical split into several proofs would change
`theEnsemble` into a composition and needs its own composition theorem (PLAN.md decision 5); the
boundary channels (`Contract.Boundary`) are where it would cut. -/

end FlashVerify.Contract
