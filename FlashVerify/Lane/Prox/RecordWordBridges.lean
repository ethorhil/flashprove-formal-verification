import FlashVerify.Lane.Prox.RecordCapacityObstruction
import Johnson.Desc.Block

/-! # Bridges for the words-below-prime test (B1a, B2)

These are the two small facts the `wordsOK` work needs that are *not* about Prox's cells, kept
separate so neither hides inside a larger proof.

**B1a** ties FlashProve's comparison word to the field's prime. **B2** splits `List.all` of a
conjunction, which is what lets the three halves of `viewWordsBelowPrime` be named separately;
without it the split cannot even be stated, because `viewWordsBelowPrime` is
`(v.rounds.all fun r => drawn-test r && vals-test r) && (v.opened.all …)` — **two** top-level
`all`s with two of the halves inside one body, not three parallel ones.

**B1b is not here because it needs no proof:** `UInt64.lt_iff_toNat_lt_toNat` is
`.rfl` in Batteries (`Batteries/Data/UInt.lean:170`), so the `UInt64` comparison *is* the `Nat`
one definitionally. Recorded rather than restated.

`all_and_iff` is a general `List`/`Bool` fact with nothing lane-specific in it; it is an upstream
candidate (see `docs/upstream-candidates.md`) and lives here only because nothing nearer owns it. -/
namespace FlashVerify.Lane.Prox.Words
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- **B1a: FlashProve's comparison word is the prime of `Fmt.Fld.two`.**
`viewWordsBelowPrime` compares every word against `fieldPrimeWord` (`Johnson/Desc/Block.lean:677`);
`Fmt.Fld.ok` compares against `Fld.two.p` (`Fmt/Rules1.lean:165,172`). Closed numerals, so the
kernel decides it. -/
theorem fieldPrimeWord_toNat :
    VerifiableInference.Desc.fieldPrimeWord.toNat = Fmt.Fld.two.p := by decide +kernel

/-- **B1a is a real test, not a tautology.** The same decision refuses the *other* field's prime.
Without this, a `decide +kernel` pass on the equality above is a check never shown capable of
failing — the same discipline as `rowCapacity_discriminates`. -/
theorem fieldPrimeWord_toNat_ne_one :
    VerifiableInference.Desc.fieldPrimeWord.toNat ≠ Fmt.Fld.one.p := by decide +kernel

/-- **B2, at the `Prop` level: `List.all` of a conjunction splits.**
Stated as an iff on `= true` rather than as a `Bool` equation on purpose: the `Bool` form needs a
four-way case split on the two `all`s (as `viewWordsBelowPrime_append` does), which is cost for no
gain, while this form follows from `List.all_eq_true` plus `imp_and`/`forall_and`. -/
theorem all_and_iff {α : Type} (l : List α) (f g : α → Bool) :
    (l.all fun x => f x && g x) = true ↔ (l.all f = true) ∧ (l.all g = true) := by
  simp only [List.all_eq_true, Bool.and_eq_true, imp_and, forall_and]

end FlashVerify.Lane.Prox.Words
