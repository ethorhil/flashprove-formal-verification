import FlashVerify.Lane.Prox.RecordStoredCover
import FlashVerify.Lane.Prox.RecordFrontCover

/-! # The first `FrontSize` value: a carrier whose row is the stored K14 row

**Why this file exists.** `RowCapacity` is proved hypothesis-free at four concrete carriers
(`storedRecGamma_capacity`, `storedLocX_capacity`, `storedSourceRow_capacity`,
`storedK14Row_capacity`), and **every one of those proofs was dead**: each name occurred only at its
own declaration and its `#print axioms` line, with no call site anywhere. The cause was not a
missing proof but a missing *value* — `FrontSize` was never constructed anywhere in the repo, so the
66 circuit-side consumers all took `RowCapacity w.row` as a free hypothesis over an abstract `w`.
This file builds the carrier that makes those proofs do work.

**What this discharges, and what it deliberately does NOT.** `FrontBounds`
(`RecordFrontAt.lean:48`) and `FrontSmall` (`RecordFrontCover.lean:66`) are **bounds only** — eight
`< P`/`≤ P` facts about the carrier's own numbers, plus two about the codes. **`FrontFits`
(`RecordFrontCover.lean:99`) is the separate "big enough" bundle**, and its own docstring says so:
*"Everything the front carrier must hold. The open-row part is the stored storage invariant; the rest
are counts and canonical numbers."* It is `FrontFits` that carries `t.st.oracles.size ≤ w.oracles`,
`G.rows.size ≤ w.rows`, `RowStorage w.row r` and the rest.

**So nothing here claims the carrier is large enough for anything.** That is `FrontFits`' content and
it stays open. The split is exactly the one `RowCapacity` (bounds) and `RowStorage` (coverage) already
draw for rows, and it is why discharging the bounds at a constructed carrier is honest rather than a
shortcut to a passing check: the bounds are true of any sensible counts, and the content lives next door.

**The eight counts are left as parameters on purpose.** Deriving them would mean choosing numbers
that make `FrontFits` provable at the stored front, and that needs the stored front's actual oracle,
group, member, place and tree counts — which I have not traced. Inventing numerals and proving the
bounds by `decide` would type-check and establish nothing, which is the premise-bundle failure in a
new costume. The row, by contrast, **is** pinned: `row := storedK14Row`, so
`storedK14Row_capacity` and `storedK14Row_general` apply here with no new proof. -/
namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-- A front carrier at the stored K14 row. The eight counts are the caller's; the row is pinned to
`storedK14Row`, which is where the existing capacity proofs live. -/
def storedRowFront (oracles groups members memberships pads rows places trees : Nat) : FrontSize where
  oracles := oracles
  groups := groups
  members := members
  memberships := memberships
  pads := pads
  rows := rows
  places := places
  trees := trees
  row := storedK14Row

@[simp] theorem storedRowFront_row (o g m ms p rw pl t : Nat) :
    (storedRowFront o g m ms p rw pl t).row = storedK14Row := rfl

/-- **The capacity premise, discharged at a constructed carrier.** This is the call site
`storedK14Row_capacity` never had. -/
theorem storedRowFront_capacity (o g m ms p rw pl t : Nat) :
    RowCapacity (storedRowFront o g m ms p rw pl t).row :=
  storedK14Row_capacity

/-- **The general-row-size dispatch condition**, so `frontRowChecked` takes its `rowLGeneral`
branch rather than the fixed-layout fallback. -/
theorem storedRowFront_general (o g m ms p rw pl t : Nat) :
    GeneralRowSize (storedRowFront o g m ms p rw pl t).row :=
  storedK14Row_general

/-- `RowSmall` at the same carrier, for `FrontSmall`'s row field. -/
theorem storedRowFront_rowSmall (o g m ms p rw pl t : Nat) :
    RowSmall (storedRowFront o g m ms p rw pl t).row :=
  storedK14Row_small

/-- **`FrontBounds` at the carrier**, from the eight count bounds and the two code-size bounds.
Bounds only — see the module docstring on what this does not claim. -/
theorem storedRowFront_bounds {o g m ms p rw pl t : Nat} {codes : OnBytes.Codes}
    (ho : o < P) (hg : g < P) (hm : m < P) (hms : ms ≤ P) (hp : p < P) (hrw : rw ≤ P)
    (hpl : pl < P) (ht : t ≤ P)
    (hbase : codes.base.size < P) (hmask : codes.mask.size < P) :
    FrontBounds (storedRowFront o g m ms p rw pl t) codes :=
  ⟨ho, hg, hm, hms, hp, hrw, hpl, ht, hbase, hmask⟩

/-- **`FrontSmall` at the carrier.** Note `memberships`, `rows` and `trees` are strict here where
`FrontBounds` allows `≤ P`, so this asks slightly more than `storedRowFront_bounds` does. -/
theorem storedRowFront_small {o g m ms p rw pl t : Nat}
    (ho : o < P) (hg : g < P) (hm : m < P) (hms : ms < P) (hp : p < P) (hrw : rw < P)
    (hpl : pl < P) (ht : t < P) :
    FrontSmall (storedRowFront o g m ms p rw pl t) :=
  ⟨ho, hg, hm, hms, hp, hrw, hpl, ht, storedRowFront_rowSmall o g m ms p rw pl t⟩

/-- **The carrier's bounds at a stored code file**, with the two code-size facts taken from
`storedCodeSizes` rather than assumed. Only the eight counts are left to the caller. -/
theorem storedRowFront_bounds_stored {o g m ms p rw pl t : Nat} (file : StoredFile)
    (ho : o < P) (hg : g < P) (hm : m < P) (hms : ms ≤ P) (hp : p < P) (hrw : rw ≤ P)
    (hpl : pl < P) (ht : t ≤ P) :
    FrontBounds (storedRowFront o g m ms p rw pl t) (storedCodes file) :=
  storedRowFront_bounds ho hg hm hms hp hrw hpl ht
    (storedCodeSizes file).1 (storedCodeSizes file).2

end FlashVerify.Lane.Prox.RecordFront
