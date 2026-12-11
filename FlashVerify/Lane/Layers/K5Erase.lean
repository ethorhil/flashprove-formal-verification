import FlashVerify.Serial.Erase
import FlashVerify.Lane.Layers.K5HearOk

/-!
# Step 4.6 K5 converters: K5's seat and its lay, read through `eraseForms`

The K5 group Duty's converter chunks (ruling 260; plan `docs/lane-notes/k5-converters-plan.md` §3–§4 on
`lane/layers`) open the first chain's core **erased**, `firstCore (eraseForms s)`, never `s` itself. Two facts
let them work there. **Layer: the state layer** (`First.S`); no circuit, no cells, no hash.

**What `eraseForms` touches** (READ, `Serial/Erase.lean:175-196`): `st` (`stErase`), `check`
(`eraseCheck`) and `here` (`eraseHere`), and inside `here` only the `OnBytes.Form` fields: for `.att a`,
only `a.L` (`eraseLink`, i.e. `a.L.check.frame.rows.c` and its `kept[*].c`; `Erase.lean:189`). It leaves
`rowsOwed`, `failed`, `book`, `roots`, `out`, `req`, and every other field of `a` (`F`, `g`, `heard5`, …).
`noneWaits` (upstream `Johnson/Desc/First/State.lean:726-729`) reads only `rowsOwed`. Here the erased link is
`eraseAtt a := { a with L := eraseLink a.L }`, and `eraseHere (.att a) = .att (eraseAtt a)` by definition.

* **Seat facts** (§3 step 5): `seatOk_erased` (real → erased, at `eraseAtt a`), `seatOk_of_erased`
  (erased → real: the real link exists, erases to the one read, and the real seat holds),
  `exists_seatOk_erased_iff`; the ledger `a.F` is the same on both sides (`eraseAtt_F`), so `Sized a.F`,
  `F.next`, `Free a.F …`, `vp.size`, `mf.size` read off the erased link are the real ones.
  **Not an iff at a fixed link**: the erased state does not determine `a.L`'s forms, so
  `SeatOk (eraseForms s) (eraseAtt a) → SeatOk s a` is false in general (another real link with different
  forms erases to the same one); the converse direction is stated existentially instead.
* **Erasure congruence for `laid`** (the K5 instance of the UNOWNED row in `Serial/FirstRelHBlock.lean`'s
  header, in `PutRecErasedCore`'s shape): `eraseForms_laid` (state form), `firstCore_eraseForms_laid`
  (`= laidCore (firstCore (eraseForms s)) (eraseAtt a) h G`), and `firstCore_eraseForms_laid_of`, where the
  link is read off the erased core itself (`laidCoreOf`), so a writer needs only the opened core and `h`, `G`.
  `firstRest_laid`: `laid` keeps the rest.
-/

namespace FlashVerify.Lane.Layers.K5

open OnBytes OnBytes.Model
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn Here)
open FlashVerify.Serial (eraseForms eraseHere eraseLink firstCore firstRest FirstCore FirstRest)

/-! ## The erased attention link -/

/-- The attention link with its forms erased: what `eraseHere` leaves inside `.att`. -/
def eraseAtt (a : AttOwn) : AttOwn := { a with L := eraseLink a.L }

theorem eraseHere_att (a : AttOwn) : eraseHere (.att a) = .att (eraseAtt a) := rfl

/-- The ledger is untouched by erasure. -/
@[simp] theorem eraseAtt_F (a : AttOwn) : (eraseAtt a).F = a.F := rfl
@[simp] theorem eraseAtt_g (a : AttOwn) : (eraseAtt a).g = a.g := rfl
@[simp] theorem eraseAtt_heard5 (a : AttOwn) : (eraseAtt a).heard5 = a.heard5 := rfl

/-! ## Fields the seat reads, on the erased state -/

@[simp] theorem eraseForms_rowsOwed (s : S) : (eraseForms s).rowsOwed = s.rowsOwed := rfl
@[simp] theorem eraseForms_failed (s : S) : (eraseForms s).failed = s.failed := rfl
@[simp] theorem eraseForms_here (s : S) : (eraseForms s).here = eraseHere s.here := rfl
@[simp] theorem eraseForms_noneWaits (s : S) : (eraseForms s).noneWaits = s.noneWaits := rfl

/-- `eraseHere` keeps the constructor `.att`, and the erased link is the erasure of a real one.
Non-vacuity: if false, an erased core tagged `.att` could come from a real state at another mark (or with a
different ledger), and §3 step 5's tag check on the opened core would say nothing about the real seat. -/
theorem eraseHere_eq_att {h : Here} {b : AttOwn} (hh : eraseHere h = .att b) :
    ∃ a, h = .att a ∧ eraseAtt a = b := by
  cases h with
  | att a =>
    refine ⟨a, rfl, ?_⟩
    rw [eraseHere_att] at hh
    exact Here.att.inj hh
  | _ => simp [eraseHere] at hh

/-! ## 1. `SeatOk` through erasure -/

/-- **Real seat → erased seat.** Non-vacuity: if false, a converter reading the erased core could refuse an
honest seat (the completeness side of §3 step 5's checks). -/
theorem seatOk_erased {s : S} {a : AttOwn} (hs : SeatOk s a) : SeatOk (eraseForms s) (eraseAtt a) where
  owed := hs.owed
  here := by simp [hs.here, eraseHere_att]
  laidLookup := hs.laidLookup
  notHeard := hs.notHeard
  noMark := hs.noMark

/-- **Erased seat → real seat.** The seat facts checked on the erased state (`firstCore (eraseForms s)` is what
e₀/e₁ open) hold of the real state, at a real link that erases to the one read, with the same ledger.
Non-vacuity: if false, §3 step 5 could pass on an erased core while the real state is not at K5's seat
(owed rows, another mark, the lookup not laid, K5 already heard, or a failure mark), and `decide_succeeds` /
`decide_iff` could not be cited at `s`. -/
theorem seatOk_of_erased {s : S} {b : AttOwn} (hs : SeatOk (eraseForms s) b) :
    ∃ a, eraseAtt a = b ∧ SeatOk s a := by
  obtain ⟨a, ha, rfl⟩ := eraseHere_eq_att hs.here
  exact ⟨a, rfl, ⟨hs.owed, ha, hs.laidLookup, hs.notHeard, hs.noMark⟩⟩

/-- Under `SeatOk (eraseForms s) b`, the real ledger is `b.F` (so `Sized`, `F.next`, `Free`, `vp.size`,
`mf.size` read off the erased link are the real ones). Non-vacuity: if false, the room facts checked on the
opened core (`F.next = n0`, slots free, sizes) would not be premises of `decide_succeeds` at `s`. -/
theorem ledger_of_erased {s : S} {b : AttOwn} (hs : SeatOk (eraseForms s) b) :
    ∃ a, s.here = .att a ∧ a.F = b.F ∧ SeatOk s a := by
  obtain ⟨a, rfl, ha⟩ := seatOk_of_erased hs
  exact ⟨a, ha.here, rfl, ha⟩

/-- **The seat exists on the erased state exactly when it does on the real one.** -/
theorem exists_seatOk_erased_iff (s : S) :
    (∃ b, SeatOk (eraseForms s) b) ↔ ∃ a, SeatOk s a := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, -, ha⟩ := seatOk_of_erased hb
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, seatOk_erased ha⟩

/-! ## 2. Erasure congruence for `laid` -/

/-- **`laid` commutes with erasure**, with the link erased. Non-vacuity: if false, the erased state after K5's
lay would depend on more than the erased state before it and `h`, `G` (for instance on `a.L`'s forms), and e₁
could not compute the new erased core from the opened old one. -/
theorem eraseForms_laid (s : S) (a : AttOwn) (h : Heard) (G : Fork) :
    eraseForms (laid s a h G) = laid (eraseForms s) (eraseAtt a) h G := rfl

/-- `laid` on the core: owed rows cleared, the mark replaced by `.att` of the link with the new ledger and
record; statement, failure mark and check copied. -/
def laidCore (c : FirstCore) (a : AttOwn) (h : Heard) (G : Fork) : FirstCore :=
  (c.1, none, c.2.2.1, c.2.2.2.1, .att { a with F := G, heard5 := some h })

/-- **The erased core after K5's lay is `laidCore` of the erased core before** (in `PutRecErasedCore`'s shape,
`Serial/FirstRelHBlock.lean`). Non-vacuity: as `eraseForms_laid`, at the core e₁ hashes. -/
theorem firstCore_eraseForms_laid (s : S) (a : AttOwn) (h : Heard) (G : Fork) :
    firstCore (eraseForms (laid s a h G)) = laidCore (firstCore (eraseForms s)) (eraseAtt a) h G := rfl

/-- `laidCore` with the link read off the core's own mark (the identity off `.att`). -/
def laidCoreOf (c : FirstCore) (h : Heard) (G : Fork) : FirstCore :=
  match c.2.2.2.2 with
  | .att a => laidCore c a h G
  | _ => c

/-- **The writer's form**: at a state whose mark is `.att a` (as `SeatOk` and `lay_some_iff` give), the erased
core after `laid s a h G` is a function of the erased core before, `h` and `G` alone. Non-vacuity: if false,
e₁ would need the unerased link `a` (its forms), which is not in the opened core. -/
theorem firstCore_eraseForms_laid_of {s : S} {a : AttOwn} (ha : s.here = .att a) (h : Heard) (G : Fork) :
    firstCore (eraseForms (laid s a h G)) = laidCoreOf (firstCore (eraseForms s)) h G := by
  rw [firstCore_eraseForms_laid]
  simp only [laidCoreOf, firstCore, eraseForms_here, ha, eraseHere_att]

/-- **`laid` keeps the rest** (`book`, `roots`, `out`, `req`). -/
theorem firstRest_laid (s : S) (a : AttOwn) (h : Heard) (G : Fork) :
    firstRest (laid s a h G) = firstRest s := rfl

end FlashVerify.Lane.Layers.K5
