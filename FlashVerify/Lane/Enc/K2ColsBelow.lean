import FlashVerify.Lane.Enc.K2ChunkSeq
import FlashVerify.Arm.Step

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT2p: the opened columns' words below the prime — the `v.opened` third of `wordsOK`

`FlashVerify.Arm.armStepB` gates on `wordsOK vs (w.leaves.map colOfLeaf)`, upstream's
`viewWordsBelowPrime` (`Johnson/Desc/Block.lean:681-691`). That predicate is **three** tests under
one name (lead's decomposition, 14 Nov): the rounds' `drawn.elems`, the rounds' `vals`, and
**`v.opened`, the opened columns' words** — the third, and the only one the K2 chunk's own cells
produce.

This file carries the K2 chunk's below-prime cell check (`K2LimbRange.RowSpec`'s third conjunct,
route (A)) to that third, and **nothing further**: it states the columns' test alone, at the stored
cells, with no claim about the other two conjuncts. Scoping that is the point — a theorem named
`wordsOK` that holds only the columns would be exactly the true-but-unscoped claim this project
keeps paying for.

* `ofNat_lt_fieldPrimeWord`: a natural below `P` is a `UInt64` below `fieldPrimeWord`. `P < 2^64`,
  so `UInt64.ofNat` does not wrap; `fieldPrimeWord.toNat = P` is closed numerals. Duplicates Prox's
  B1a (`Lane/Prox/RecordWordBridges.fieldPrimeWord_toNat`) **deliberately**: importing Prox from Enc
  would couple the two lanes' gates for a three-line `decide +kernel`. Both carry a negative control.
* `ColWordsBelow lay acc`: the per-cell premise — for every slot of the layout, at every position's
  cells, the two limbs of every word of that slot assemble below `P`.
* `colsOf_belowPrime`: `ColWordsBelow` gives `(colsOf lay acc).all (·.2.2.all (· < fieldPrimeWord))`.
* `colWordsBelow_of_rows`: `ColWordsBelow` from the circuit's `RowSpec`-shaped bound through the
  layout maps `wl`/`wh` — the same `hidx` premise `K2ClosePos.hx_of` already takes (class **c**,
  plan constants).
* `colWordsBelow_of_names`: the same, in `hx_of`'s own indexing (slots by tree name through `sl`,
  with `ts.map sl = lay` from `K2ClosePos.map_slotOf`), so the close's call site passes the `hidx`
  it already has and owes no new premise.

**LAYER.** Every statement here is about the **stored cells and the columns read back from them**.
None of it is about an honest prover's run.
-/

namespace FlashVerify.Lane.Enc.K2ColsBelow

open FlashVerify.Contract (P)
open FlashVerify.Lane.Enc.K2ChunkSeq (Slot word colOf colsOf)
open VerifiableInference.Desc (fieldPrimeWord)

/-! ## 1. The word bridge -/

/-- **B1a, Enc's copy.** The comparison word of `viewWordsBelowPrime` is the Goldilocks prime.
Closed numerals, so the kernel decides it. -/
theorem fieldPrimeWord_toNat : fieldPrimeWord.toNat = 18446744069414584321 := by decide +kernel

/-- **B1a is a real test, not a tautology**: the same decision refuses a neighbouring numeral, so
a `decide +kernel` pass above is a check shown capable of failing. -/
theorem fieldPrimeWord_toNat_ne : fieldPrimeWord.toNat ≠ 18446744069414584320 := by decide +kernel

/-- A natural below `P` is a word below the prime word. `P < 2^64`, so `UInt64.ofNat` is faithful
and the comparison transfers. -/
theorem ofNat_lt_fieldPrimeWord {n : ℕ} (h : n < P) : UInt64.ofNat n < fieldPrimeWord := by
  have hP : P = 18446744069414584321 := Code.pGold_eq
  rw [UInt64.lt_iff_toNat_lt_toNat, fieldPrimeWord_toNat, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- **One word of one column**: the limbs at `j`, `j + 1` assembling below `P` make
`K2ChunkSeq.word` below the prime word. -/
theorem word_below {c : List (F P)} {j : ℕ}
    (h : (c.getD j 0).val + 2 ^ 32 * (c.getD (j + 1) 0).val < P) : word c j < fieldPrimeWord :=
  ofNat_lt_fieldPrimeWord h

/-! ## 2. The columns' test -/

/-- **The per-cell premise**: at every position's cells, every word of every slot of the layout
assembles below `P`. This is what `K2LimbRange.RowSpec`'s third conjunct supplies. -/
def ColWordsBelow (lay : List Slot) (acc : List (List (F P))) : Prop :=
  ∀ g ∈ lay, ∀ c ∈ acc, ∀ q, q < g.W →
    (c.getD (g.off + 1 + 2 * q) 0).val + 2 ^ 32 * (c.getD (g.off + 1 + 2 * q + 1) 0).val < P

/-- One slot's column at one position passes the columns' test. -/
theorem colOf_below {g : Slot} {c : List (F P)}
    (h : ∀ q, q < g.W →
      (c.getD (g.off + 1 + 2 * q) 0).val + 2 ^ 32 * (c.getD (g.off + 1 + 2 * q + 1) 0).val < P) :
    (colOf g c).2.2.all (fun w => decide (w < fieldPrimeWord)) = true := by
  rw [List.all_eq_true]
  intro x hx
  simp only [colOf, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [decide_eq_true_eq]
  exact word_below (h q hq)

/-- **The `v.opened` third of `viewWordsBelowPrime`, at the stored cells.** Every word of every
column the chunk reads back from the positions' cells is below the prime word. -/
theorem colsOf_belowPrime {lay : List Slot} {acc : List (List (F P))} (h : ColWordsBelow lay acc) :
    (colsOf lay acc).all (fun o => o.2.2.all (fun w => decide (w < fieldPrimeWord))) = true := by
  rw [List.all_eq_true]
  intro o ho
  simp only [colsOf, List.mem_flatMap, List.mem_map] at ho
  obtain ⟨g, hg, c, hc, rfl⟩ := ho
  exact colOf_below (fun q hq => h g hg c hc q hq)

/-! ## 3. From the circuit's rows to the premise

The layout premise is `K2ClosePos.hx_of`'s `hidx`, restated over the layout list rather than an
index function on names: slot `g`'s word `q` has its limbs at `wl (idx g q)`, `wh (idx g q)`. -/

/-- A position's cells in `colsL cs` are one of the vectors, read as a list. -/
theorem mem_colsL {Lc n : ℕ} {cs : Vector (Vector (F P) Lc) n} {c : List (F P)}
    (hc : c ∈ cs.toList.map Vector.toList) : ∃ slot, ∃ hs : slot < n, cs[slot].toList = c := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
  obtain ⟨slot, hs, he⟩ := List.getElem_of_mem hv
  have hs' : slot < n := by rwa [Vector.length_toList] at hs
  exact ⟨slot, hs', by rw [← he, Vector.getElem_toList]⟩

/-- Reading a limb cell out of a position's cells as a list is reading it out of the vector, at
an index the layout names. **Takes the index equation rather than rewriting with it afterwards:**
with a `Fin`-indexed statement, `rw [hlo] at hlo'` builds an ill-typed motive, because the `getElem`
proof on the right depends on the index being rewritten. `subst` on a plain `ℕ` has no such
dependency. -/
theorem getD_toList {Lc i : ℕ} {v : Vector (F P) Lc} (j : Fin Lc) (hij : j.val = i) :
    (v.toList).getD i 0 = v[j.val] := by
  subst hij
  rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), Vector.getElem_toList]

/-- **The layout step.** The circuit's per-slot, per-word bound (`K2LimbRange.hbelow_of`) gives
`ColWordsBelow` on the positions' cells, through the layout maps. -/
theorem colWordsBelow_of_rows {Lc NW n : ℕ} {wl wh : Fin NW → Fin Lc}
    {cs : Vector (Vector (F P) Lc) n} {lay : List Slot} {idx : Slot → ℕ → ℕ}
    (hidx : ∀ g ∈ lay, ∀ q, q < g.W → ∃ hq : idx g q < NW,
      (wl ⟨idx g q, hq⟩).val = g.off + 1 + 2 * q ∧
      (wh ⟨idx g q, hq⟩).val = g.off + 1 + 2 * q + 1)
    (h : ∀ slot (hs : slot < n) (j : Fin NW),
      (cs[slot][(wl j).val]).val + 2 ^ 32 * (cs[slot][(wh j).val]).val < P) :
    ColWordsBelow lay (cs.toList.map Vector.toList) := by
  intro g hg c hc q hq
  obtain ⟨slot, hs, rfl⟩ := mem_colsL hc
  obtain ⟨hj, hlo, hhi⟩ := hidx g hg q hq
  rw [getD_toList (v := cs[slot]) (wl ⟨idx g q, hj⟩) hlo,
    getD_toList (v := cs[slot]) (wh ⟨idx g q, hj⟩) hhi]
  exact h slot hs ⟨idx g q, hj⟩

/-- **The layout step in `K2ClosePos.hx_of`'s own shape.** `hx_of` indexes slots by tree name
`t ∈ ts` through `sl`, and `K2ClosePos.map_slotOf` turns the plan's nodup and length premises into
`ts.map sl = lay`. With that, the circuit's bound gives `ColWordsBelow` on the layout list, and the
caller may pass **the same `hidx` it already passes to `hx_of`** — no new class-**c** premise. -/
theorem colWordsBelow_of_names {Lc NW n : ℕ} {wl wh : Fin NW → Fin Lc}
    {cs : Vector (Vector (F P) Lc) n} {ts : List ℕ} {sl : ℕ → Slot} {lay : List Slot}
    {wd : ℕ → ℕ} {idx : ℕ → ℕ → ℕ} (hlay : ts.map sl = lay)
    (hW : ∀ t ∈ ts, (sl t).W = wd t)
    (hidx : ∀ t ∈ ts, ∀ q, q < (sl t).W → ∃ hq : idx t q < NW,
      (wl ⟨idx t q, hq⟩).val = (sl t).off + 1 + 2 * q ∧
      (wh ⟨idx t q, hq⟩).val = (sl t).off + 1 + 2 * q + 1)
    (h : ∀ slot (hs : slot < n) (j : Fin NW),
      (cs[slot][(wl j).val]).val + 2 ^ 32 * (cs[slot][(wh j).val]).val < P) :
    ColWordsBelow lay (cs.toList.map Vector.toList) := by
  subst hlay
  intro g hg c hc q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
  obtain ⟨slot, hs, rfl⟩ := mem_colsL hc
  obtain ⟨hj, hlo, hhi⟩ := hidx t ht q hq
  rw [getD_toList (v := cs[slot]) (wl ⟨idx t q, hj⟩) hlo,
    getD_toList (v := cs[slot]) (wh ⟨idx t q, hj⟩) hhi]
  exact h slot hs ⟨idx t q, hj⟩

/-! ## 4. The whole test from its two parts -/

/-- **`Arm.wordsOK` from its two parts**: the rounds' part (in the shape `K2ChunkCloseCirc.CSpec.
rounds_wordsBelow` gives) and the opened columns' part (in the shape `colsOf_belowPrime` gives). -/
theorem wordsOK_of_parts {rs : List Fmt.RoundView} {cols : List VerifiableInference.Desc.OpenedColumn}
    (hr : rs.all (fun r =>
      (r.drawn.elems.all fun x =>
        x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord) &&
      r.vals.all fun g =>
        match g with
        | .f x => x < fieldPrimeWord
        | .e x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .answer x => x.1 < fieldPrimeWord && x.2.1 < fieldPrimeWord && x.2.2 < fieldPrimeWord
        | .word _ => true
        | .root _ => true) = true)
    (hc : cols.all (fun o => o.2.2.all (fun w => decide (w < fieldPrimeWord))) = true) :
    FlashVerify.Arm.wordsOK rs cols = true :=
  Bool.and_eq_true_iff.2 ⟨hr, hc⟩

/-- `ColWordsBelow` over two lists of positions' cells. -/
theorem colWordsBelow_append {lay : List Slot} {a b : List (List (F P))}
    (ha : ColWordsBelow lay a) (hb : ColWordsBelow lay b) : ColWordsBelow lay (a ++ b) := by
  intro g hg c hc q hq
  rcases List.mem_append.1 hc with h | h
  · exact ha g hg c h q hq
  · exact hb g hg c h q hq

end FlashVerify.Lane.Enc.K2ColsBelow
