import FlashVerify.Serial.FirstSplit
import FlashVerify.Serial.FirstRelHBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Reading the first chain's core through the one split (D4, read side; Batch (8), rulings 243, 250)

Chain 1's cut law (`ArmCut.claimRelD`, composite 4) holds the core behind ONE handle at
`FirstSplit.firstSplit` (blobs `st` | `(here, rowsOwed, failed)` | `check`, no cell part). A chunk that
reads the record opens that handle: it holds the three blob handles `hd` (hashing to the core handle)
and, for each blob it reads, the blob's value whose bytes hash to that blob handle. This file turns
those two hash equalities into equalities with the **erased** core of the state, or a collision:

* `read_pins`: the three blob handles pin `firstCore (eraseForms s)` (`firstRelH_read` at the split).
* `blob_of_pins`: a blob whose bytes hash to its handle IS that blob of the pinned core.
* `st_of_pins`, `here_of_pins`, `check_of_pins`: the same, decoded to the blob's value (`st`; the triple
  `(here, rowsOwed, failed)`; `check`), by the blobs' one-to-one byte forms.
* `st_of_rel`, `here_of_rel`: the two composed, from the relation.

Chunk D (close[1]) reads `st` and the `here` triple (and `check` when no link is open); close[0] and
close[2] read the `here` triple. **Layer.** The relation layer: what is read is the ERASED core
(`eraseForms s`), not `s`. That the closing's step is fixed by the erased core is the
erasure-congruence row (D8, `PutRecErasedCore`), not this file.

**First caller (ruling 216):** Batch's chunk D record read (D4 of
`docs/lane-notes/batch8-chunkD-q-plan.md`), inside the one-chunk duty at each link's close[1]. Until it
cites this file, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.FirstSplitRead

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Serial
open FlashVerify.Serial.FirstSplit
open VerifiableInference.Desc.First (S Here)

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}

/-- **The three blob handles pin the erased core**, or a `HashCollision`. -/
theorem read_pins {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) {hd : Fin 3 → ByteArray}
    (hsz : ∀ i : Fin 3, (hd i).size = 32)
    (hx : digestOf x.1.coreH = H.hash (Fmt.cat (List.ofFn hd) ++ cbF ())) :
    firstSplit.Pins H hd () (firstCore (eraseForms s)) ∨ HashCollision :=
  firstRelH_read h hsz hx

/-- **A blob whose bytes hash to its handle is that blob of the pinned core**, or a collision. -/
theorem blob_of_pins {hd : Fin 3 → ByteArray} {wc : Unit} {c : FirstCore}
    (hp : firstSplit.Pins H hd wc c) {i : Fin 3} {b : ByteArray} (hb : hd i = H.hash b) :
    firstSplit.blob c i = b ∨ H.Collision :=
  H.eq_or_collision (f := id) Function.injective_id ((hp.2 i).symm.trans hb)

/-- **The `st` blob**: a statement whose bytes hash to blob handle `0` is the core's statement. -/
theorem st_of_pins {hd : Fin 3 → ByteArray} {wc : Unit} {c : FirstCore}
    (hp : firstSplit.Pins H hd wc c) {st' : OnBytes.Statement}
    (hb : hd 0 = H.hash ((serBlobF OnBytes.Statement).bytes st')) :
    c.1 = st' ∨ H.Collision := by
  have e : H.hash ((serBlobF OnBytes.Statement).bytes c.1) =
      H.hash ((serBlobF OnBytes.Statement).bytes st') := (hp.2 0).symm.trans hb
  exact H.eq_or_collision (serBlobF OnBytes.Statement).bytes_inj e

/-- **The `here` blob**: a triple whose bytes hash to blob handle `1` is the core's
`(here, rowsOwed, failed)`. -/
theorem here_of_pins {hd : Fin 3 → ByteArray} {wc : Unit} {c : FirstCore}
    (hp : firstSplit.Pins H hd wc c) {t : Here × Option ℕ × Option String}
    (hb : hd 1 = H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes t)) :
    (c.2.2.2.2, c.2.1, c.2.2.1) = t ∨ H.Collision := by
  have e : H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes (c.2.2.2.2, c.2.1, c.2.2.1)) =
      H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes t) := (hp.2 1).symm.trans hb
  exact H.eq_or_collision (serBlobF (Here × Option ℕ × Option String)).bytes_inj e

/-- **The `check` blob**: a chain check whose bytes hash to blob handle `2` is the core's `check`. -/
theorem check_of_pins {hd : Fin 3 → ByteArray} {wc : Unit} {c : FirstCore}
    (hp : firstSplit.Pins H hd wc c) {ck : OnBytes.Model.ChainCheck}
    (hb : hd 2 = H.hash ((serBlobF OnBytes.Model.ChainCheck).bytes ck)) :
    c.2.2.2.1 = ck ∨ H.Collision := by
  have e : H.hash ((serBlobF OnBytes.Model.ChainCheck).bytes c.2.2.2.1) =
      H.hash ((serBlobF OnBytes.Model.ChainCheck).bytes ck) := (hp.2 2).symm.trans hb
  exact H.eq_or_collision (serBlobF OnBytes.Model.ChainCheck).bytes_inj e

/-- **Reading the erased statement from the relation**: the opened handles and a statement hashing
to blob handle `0` give the erased state's statement, or a `HashCollision`. -/
theorem st_of_rel {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) {hd : Fin 3 → ByteArray}
    (hsz : ∀ i : Fin 3, (hd i).size = 32)
    (hx : digestOf x.1.coreH = H.hash (Fmt.cat (List.ofFn hd) ++ cbF ()))
    {st' : OnBytes.Statement} (hb : hd 0 = H.hash ((serBlobF OnBytes.Statement).bytes st')) :
    (eraseForms s).st = st' ∨ HashCollision := by
  rcases read_pins h hsz hx with hp | c
  · rcases st_of_pins hp hb with e | c
    · exact Or.inl e
    · exact Or.inr (hH c)
  · exact Or.inr c

/-- **Reading the erased `(here, rowsOwed, failed)` from the relation.** -/
theorem here_of_rel {x : ProvablePair CoreHCut RestCut (F P)} {s : S}
    (h : (firstRelHS Inv H hH).Rel x s) {hd : Fin 3 → ByteArray}
    (hsz : ∀ i : Fin 3, (hd i).size = 32)
    (hx : digestOf x.1.coreH = H.hash (Fmt.cat (List.ofFn hd) ++ cbF ()))
    {t : Here × Option ℕ × Option String}
    (hb : hd 1 = H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes t)) :
    ((eraseForms s).here, (eraseForms s).rowsOwed, (eraseForms s).failed) = t ∨ HashCollision := by
  rcases read_pins h hsz hx with hp | c
  · rcases here_of_pins hp hb with e | c
    · exact Or.inl e
    · exact Or.inr (hH c)
  · exact Or.inr c

end FlashVerify.Lane.Batch.FirstSplitRead
