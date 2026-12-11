import FlashVerify.Lane.Batch.FirstSplitRead

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Writing the first chain's core through the one split (D4, write side; Batch (8), rulings 243, 250)

The closing (`K9.putRec s r = { s.putLive { s.live with frame := r.frame } with st := r.st,
rowsOwed := r.owed }`, upstream `Johnson/Desc/First/Batch/Place.lean:43`) replaces `st` and `rowsOwed`
and writes `live.frame`, which sits in `here` while a link is open and in `check` otherwise
(`putLive`). So at `FirstSplit.firstSplit` it moves blobs `0` and `1`, and blob `2` only when no link
is open. This file builds the new relation from the opened old handles (`FirstSplitRead`), re-hashing
only the moved blobs (`firstRelH_frame_move` at the split):

* **`write_st_here`**: `st` and the `here` triple re-hashed, `check`'s handle copied (the erased
  `check` unchanged).
* **`write_all`**: all three re-hashed.

Both leave to the caller: the rest unchanged (`firstRest s' = firstRest s`; for `putRec` it is
`firstRest_putRec`), the new erased values (`hst`, `ht`, `hck`), and `Inv s'`. **`Inv s'` and the
new erased core being a function of the old erased core are the erasure-congruence row (D8),
not this file.**

**First caller (ruling 216):** Batch's chunk D record write (D4 of
`docs/lane-notes/batch8-chunkD-q-plan.md`), at chunk D's exit cut, inside the one-chunk duty at each
link's close[1]. Until it cites this file, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.FirstSplitWrite

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Serial
open FlashVerify.Serial.FirstSplit
open VerifiableInference.Desc.First (S Here)

variable {Inv : S → Prop} {H : CutHashI} {hH : H.InStatement}

/-- **Write `st` and the `here` triple, keep `check`'s handle.** -/
theorem write_st_here {x : ProvablePair CoreHCut RestCut (F P)} {s s' : S}
    (h : (firstRelHS Inv H hH).Rel x s) (hrest : firstRest s' = firstRest s)
    {hd : Fin 3 → ByteArray} (hp : firstSplit.Pins H hd () (firstCore (eraseForms s)))
    (hck : (eraseForms s').check = (eraseForms s).check)
    {st' : OnBytes.Statement} (hst : (eraseForms s').st = st')
    {t' : Here × Option ℕ × Option String}
    (ht : ((eraseForms s').here, (eraseForms s').rowsOwed, (eraseForms s').failed) = t')
    (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      H.hash (Fmt.cat [H.hash ((serBlobF OnBytes.Statement).bytes st'),
        H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes t'), hd 2] ++ cbF ()))
    (hI : Inv s') :
    (firstRelHS Inv H hH).Rel (c', x.2) s' := by
  refine firstRelH_frame_move h hrest hp (fun i : Fin 3 => i ≠ 2) ?_ c' ?_ hI
  · intro i hi
    have hi2 : i = 2 := by simpa using hi
    subst hi2
    show (serBlobF OnBytes.Model.ChainCheck).bytes (eraseForms s').check =
      (serBlobF OnBytes.Model.ChainCheck).bytes (eraseForms s).check
    rw [hck]
  · show digestOf c'.coreH = _
    rw [hc, ← hst, ← ht]
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl

/-- **Write all three blobs** (the closing with no link open: `live` is `check`). -/
theorem write_all {x : ProvablePair CoreHCut RestCut (F P)} {s s' : S}
    (h : (firstRelHS Inv H hH).Rel x s) (hrest : firstRest s' = firstRest s)
    {hd : Fin 3 → ByteArray} (hp : firstSplit.Pins H hd () (firstCore (eraseForms s)))
    {st' : OnBytes.Statement} (hst : (eraseForms s').st = st')
    {t' : Here × Option ℕ × Option String}
    (ht : ((eraseForms s').here, (eraseForms s').rowsOwed, (eraseForms s').failed) = t')
    {ck' : OnBytes.Model.ChainCheck} (hck : (eraseForms s').check = ck')
    (c' : CoreHCut (F P))
    (hc : digestOf c'.coreH =
      H.hash (Fmt.cat [H.hash ((serBlobF OnBytes.Statement).bytes st'),
        H.hash ((serBlobF (Here × Option ℕ × Option String)).bytes t'),
        H.hash ((serBlobF OnBytes.Model.ChainCheck).bytes ck')] ++ cbF ()))
    (hI : Inv s') :
    (firstRelHS Inv H hH).Rel (c', x.2) s' := by
  refine firstRelH_frame_move h hrest hp (fun _ : Fin 3 => True) (fun i hi => absurd trivial hi)
    c' ?_ hI
  show digestOf c'.coreH = _
  rw [hc, ← hst, ← ht, ← hck]
  simp only [List.ofFn_succ, List.ofFn_zero, if_true]
  rfl

end FlashVerify.Lane.Batch.FirstSplitWrite
