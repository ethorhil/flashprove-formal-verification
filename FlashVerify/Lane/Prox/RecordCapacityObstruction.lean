import FlashVerify.Lane.Prox.RecordCoefficient

/-! A capacity diagnostic. It is **not** a claim about any carrier the circuit reaches,
and the passing half below discharges **nothing**: both carriers here are artificial.

`RowCapacity` is settled by `decide +kernel` at four real carriers
(`storedRecGamma_capacity`, `storedLocX_capacity`, `storedSourceRow_capacity`,
`storedK14Row_capacity`). A kernel decision that cannot refuse is no evidence, so those
four passes are only worth something once the decision is shown to discriminate. The two
carriers below differ in `dense` alone and straddle the `denseBits` bound, so the check is
shown to flip at exactly the bound it states.

Eleven of the twelve fields bound against `P = 2^64 - 2^32 + 1`, which no plausible
container capacity approaches; `denseBits : w.dense ≤ 31` is the only tight one, so it is
the field a witness can move. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- A carrier exactly at the `denseBits` bound: `dense = 31`, everything else empty. -/
def capacityAtBound : RowSize where
  terms := 0
  singles := 0
  runs := 0
  forms := 0
  tensors := 0
  entries := 0
  pairs := 0
  dense := 31
  values := 0
  own := 0
  stretch := 0

/-- The same carrier one step over the bound: `dense = 32`. -/
def capacityOverBound : RowSize := { capacityAtBound with dense := 32 }

/-- **The decision accepts at the bound.** Diagnostic only: this carrier is artificial and
discharges no obligation of any circuit. -/
theorem capacityAtBound_capacity : RowCapacity capacityAtBound := by
  constructor <;> decide +kernel

/-- **And refuses one step over it.** With the theorem above, `RowCapacity`'s kernel
decision is shown to be a real test rather than a tautology: same twelve fields, **the same
`decide +kernel` procedure on both halves**, opposite verdicts, flipping at exactly the
`denseBits` bound. -/
theorem capacityOverBound_not_capacity : ¬ RowCapacity capacityOverBound := by
  intro h
  exact absurd h.denseBits (by decide +kernel)

/-- The pair as one statement: the capacity decision separates two carriers that differ in
`dense` alone. This is the fact the four `decide +kernel` passes need in order to mean
anything. -/
theorem rowCapacity_discriminates :
    RowCapacity capacityAtBound ∧ ¬ RowCapacity capacityOverBound :=
  ⟨capacityAtBound_capacity, capacityOverBound_not_capacity⟩

end FlashVerify.Lane.Prox.Record
