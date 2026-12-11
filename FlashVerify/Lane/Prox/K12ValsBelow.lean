import FlashVerify.Lane.Head.RoundChannel.Reader
import FlashVerify.Lane.Prox.RecordWordBridges

/-! # The `r.vals` third of `wordsOK`, on the cell route

`viewWordsBelowPrime` (`Johnson/Desc/Block.lean:681`) asks three things of a view: every round's
drawn elements are below the prime (Head's half, from the draw rules), every round's `vals` are, and
every opened column's words are. **This file proves the `vals` part for a reader's round** from the
cells. The one assumption is `value < P` on each `RIn.msg` word cell. That is the `IsFieldWord`
half that does the work (`Contract/Repr.lean:63`; `Word.Ok` is not needed, see `OpensTie`'s docstring
on `prox/k12c-land`).

**Why it needs no per-word E3 identity.** `rvals d i = decodeItems d.items (i.msg.toList.map wordOf)`
(`Reader.lean:183`), and `decodeItem` (`Reader.lean:49-54`) only *passes words through*: every
`UInt64` in a `.f`/`.e`/`.answer` value is `ws.getD j 0`, so it is an input word or `0`. The bound
therefore moves from the cells to the values word by word. Head's `okE (ofTriple x)` identity is
about E3 elements *as field cells*, which this route never builds. Nothing here duplicates it.

**Where it is consumed.** Route (A) (lead's ruling, 14 Nov): K12's local `readPart` checks
`wordsOK` before `blockStep`, mirroring `armStepB`, and the chunk soundness pays the check from
cells. This lemma is that payment's `vals` part, at `K12ChunkBaseRead.inputOf`'s rounds. **Open:**
who supplies `value < P` for the cells (circuit gadget or witness-shape obligation) — sent to the
lead, not ruled at the time of writing. -/

set_option autoImplicit false

namespace FlashVerify.Lane.Prox.K12ValsBelow

open FlashVerify.Contract (P wordOf)
open FlashVerify.Narrow (Word)
open FlashVerify.Lane.Head.RoundChannel (decodeItem decodeItems itemW rvals RIn msgWords sealedOf)
open VerifiableInference.Desc (fieldPrimeWord viewWordsBelowPrime)

/-- **The `vals` part of `viewWordsBelowPrime`**, exactly as upstream writes it inside `rounds.all`. -/
def valsBelow (vs : List Fmt.ItemValue) : Bool :=
  vs.all fun g =>
    match g with
    | .f x => x < fieldPrimeWord
    | .e x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
    | .answer x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
    | .word _ => true
    | .root _ => true

/-- `valsBelow` is literally the `vals` conjunct of upstream's test (so nothing is lost in naming it). -/
theorem viewWordsBelowPrime_eq (v : Fmt.View) :
    viewWordsBelowPrime v =
      ((v.rounds.all fun r =>
          (r.drawn.elems.all fun x =>
            x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) &&
          valsBelow r.vals) &&
        v.opened.all fun o => o.2.2.all (· < fieldPrimeWord)) := rfl

theorem zero_lt_fieldPrimeWord : (0 : UInt64) < fieldPrimeWord := by decide

theorem getD_below {ws : List UInt64} (h : ∀ x ∈ ws, x < fieldPrimeWord) (j : ℕ) :
    ws[j]?.getD 0 < fieldPrimeWord := by
  cases hj : ws[j]? with
  | none => exact zero_lt_fieldPrimeWord
  | some x => exact h x (List.mem_of_getElem? hj)

/-- One item: every word it spells is an input word or `0`. -/
theorem decodeItem_below (t : Fmt.Item) {ws : List UInt64} (h : ∀ x ∈ ws, x < fieldPrimeWord) :
    valsBelow [decodeItem t ws] = true := by
  cases t <;>
    simp [valsBelow, decodeItem] <;>
    simp only [getD_below h, and_self]

/-- **The items a message spells are below the prime when its words are.** -/
theorem decodeItems_below : ∀ (ts : List Fmt.Item) {ws : List UInt64},
    (∀ x ∈ ws, x < fieldPrimeWord) → valsBelow (decodeItems ts ws) = true
  | [], _, _ => rfl
  | t :: ts, ws, h => by
    have h1 := decodeItem_below t (ws := ws.take (itemW t)) fun x hx => h x (List.mem_of_mem_take hx)
    have h2 := decodeItems_below ts (ws := ws.drop (itemW t)) fun x hx => h x (List.mem_of_mem_drop hx)
    simp only [valsBelow, List.all_cons, List.all_nil, Bool.and_true] at h1
    simp only [valsBelow, decodeItems, List.all_cons] at h2 ⊢
    rw [h1, h2]
    rfl

/-- **One cell's bound**: `value < P` makes the word FlashProve reads strictly below its prime word.
`value < P < 2^64`, so `UInt64.ofNat` does not wrap, and `fieldPrimeWord.toNat = P` is B1a. -/
theorem wordOf_below (w : Word (F P)) (h : w.value < P) : wordOf w < fieldPrimeWord := by
  have hP : P = 18446744069414584321 := Code.pGold_eq
  have hB : fieldPrimeWord.toNat = 18446744069414584321 :=
    FlashVerify.Lane.Prox.Words.fieldPrimeWord_toNat
  rw [UInt64.lt_iff_toNat_lt_toNat, hB]
  show (UInt64.ofNat w.value).toNat < _
  rw [UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The `r.vals` third at a reader's round, from the cells.** Every `RIn.msg` word cell below `P`
gives `valsBelow` of the round's decoded values. -/
theorem rvals_below (d : Fmt.DeclaredRound) (i : RIn (msgWords d) d.entry (sealedOf d) (F P))
    (hw : ∀ w ∈ i.msg.toList, w.value < P) : valsBelow (rvals d i) = true := by
  unfold rvals
  apply decodeItems_below
  intro x hx
  obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hx
  exact wordOf_below w (hw w hw')

end FlashVerify.Lane.Prox.K12ValsBelow
