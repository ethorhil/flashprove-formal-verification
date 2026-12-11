import FlashVerify.Transcript.Positions

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT2r: the logged words' limbs below `2^32`, and the WORD below `P` (CT2's `hx`, and the
`v.opened` third of `viewWordsBelowPrime`)

The close wires each slot's G16 word cell as `lo + 2^32·hi` of the position's limb cells at
`Ly.wl j`, `Ly.wh j` (`K2ChunkCloseCirc.g16Of`). `K2ClosePos.hx_of` turns that cell into the opened
word only where both limbs are below `2^32` (its premise `hbd`). The position step's leaf bound
(`LogBound`, `K2ChunkLeafG.Bound`) hashes `Word.toU` and gives no limb range, so the close checks
the limbs itself: it holds every slot's cells (`h.lg.cols.append h.rest`: the logged then the fused
positions), the step only the logged ones, and it reads only the `NW` G16 words per slot.

## The below-prime check (route A, lead's ruling of 14 Nov)

**Each limb below `2^32` is NOT enough.** `word = UInt64.ofNat (lo + 2^32·hi)` can reach `2^64 - 1`
while `P = 2^64 - 2^32 + 1`, so **4,294,967,295 limb pairs pass the 32-bit checks and assemble to a
word at or above the prime** — exactly the words `armStepB`'s `wordsOK` (upstream's
`viewWordsBelowPrime`) refuses. Every other gate between these cells and the chunk's conclusion is
range-blind (`posOK`'s first conjunct is an equality, `slotOK` admits the column only through
`Merkle.leafHash`, and upstream's `Block.step` compares key, position and length, not values), so
without this check the chunk accepts where the executable step rejects.

So `LimbSpec` carries a **third** conjunct, `lo.val + 2^32·hi.val < P`, and the circuit pays for it
with one witness and one constraint per word, as its own `Below.circuit`: `lo · (1 − d·z) = 0`
with `d = hi − (2^32 − 1)` and `z` witnessed as `d⁻¹` — either the high limb is not all ones, or
the low limb is zero. **This is the same gadget as `FlashVerify.Transcript.Draw.drawMain`**
(`Transcript/Draw.lean:58-64`), which makes the same statement about a byte-decomposed word, on two
limb cells instead of eight byte cells. Why it is a sub-circuit and not inlined in the loop is in
section 1.

* `Slot.circuit wl wh` (`FormalAssertion` on one slot's `Lc` cells): CLean's
  `Gadgets.ToBits.rangeCheck 32` on the cells at `wl j` and `wh j`, `j < NW`, **and the below-prime
  constraint on each pair**. Spec `LimbSpec`.
  Cost: `2·NW` range checks of 32 bit cells plus `NW` `IsZeroField` calls and `NW` constraints.
* `LimbRows.circuit wl wh cnt` (`GeneralFormalCircuit` on `cnt` slots, `ProvableVector (fields Lc)`):
  `Slot.circuit` per slot. Spec `RowSpec` = `hx_of`'s `hbd` shape plus the word bound; complete under
  `ProverReqLimbs` (an honest prover's limbs are the 32-bit halves of real words, and a real word is
  below `P`).
* `rowSpec_append`: the close's `cs = h.lg.cols.append h.rest` from the two halves' specs, so the
  close may call `LimbRows.circuit` on `h.lg.cols` and on `h.rest` separately.
* `hbd_of` projects out the two limb bounds (`hx_of`'s premise, unchanged); `hbelow_of` projects out
  the word bound, which is what the opened-columns third of `wordsOK` consumes
  (`K2ColsBelow.colsOf_belowPrime`).

Same gadget as `K2Record.RV` (every cell below `2^32`), restricted to the limb cells; this file
imports only `Transcript.Positions` so it checks without the K2 chain.
-/

namespace FlashVerify.Lane.Enc.K2LimbRange

open FlashVerify.Draw (P P_eq)
open FlashVerify.Transcript.Positions (pow_lt_P)

/-! ## 0. The below-prime arithmetic, on values -/

theorem val_cast_lt {n : ℕ} (h : n < P) : ((n : ℕ) : F P).val = n := ZMod.val_natCast_of_lt h

/-- **The top high limb, as a field element and as a value.** With the limb below `2^32` the two
readings agree, and `4294967295 < P` so the cast is faithful. -/
theorem top_iff {hi : F P} (hh : hi.val < 2 ^ 32) : hi = 4294967295 ↔ hi.val = 4294967295 := by
  have hc : (4294967295 : F P) = ((4294967295 : ℕ) : F P) := by norm_num
  have hv : ((4294967295 : ℕ) : F P).val = 4294967295 := val_cast_lt (by rw [P_eq]; omega)
  constructor
  · intro h; rw [h, hc, hv]
  · intro h; exact ZMod.val_injective P (by rw [h, hc, hv])

/-- **The soundness arithmetic.** Two limbs below `2^32` whose high limb forces a zero low limb
assemble to a word below `P`. Without the second hypothesis the word reaches `2^64 - 1` and
**4,294,967,295 limb pairs sit at or above the prime** — the gap route (A) closes. The largest
admissible word is `lo = 0`, `hi = 2^32 - 1`, i.e. exactly `P - 1`. -/
theorem word_math {lo hi : F P} (hl : lo.val < 2 ^ 32) (hh : hi.val < 2 ^ 32)
    (h : hi = 4294967295 → lo = 0) : lo.val + 2 ^ 32 * hi.val < P := by
  have hP := P_eq
  by_cases ht : hi.val = 4294967295
  · rw [h ((top_iff hh).mpr ht), ZMod.val_zero]
    omega
  · omega

/-- **The completeness arithmetic.** An honest limb pair whose word is below `P` has a zero low
limb whenever its high limb is the top value. -/
theorem below_of_lt {lo hi : F P} (hh : hi.val < 2 ^ 32)
    (hlt : lo.val + 2 ^ 32 * hi.val < P) : hi = 4294967295 → lo = 0 := by
  intro ht
  have hP := P_eq
  have h1 : hi.val = 4294967295 := (top_iff hh).mp ht
  exact ZMod.val_injective P (by rw [show lo.val = 0 by omega, ZMod.val_zero])

/-- **NEGATIVE CONTROL: the below-prime conjunct is capable of failing.** `lo = hi = 2^32 - 1`
satisfies `Ok` — both limbs are below `2^32` — and assembles to `2^64 - 1`, which is NOT below
`P = 2^64 - 2^32 + 1`. So `word_math`'s third hypothesis rules something out, and the strengthened
`LimbSpec` is not vacuously true of everything the 32-bit range check admits.

**This is the witness behind the figure**: the words in `[P, 2^64)` number `2^64 - P = 2^32 - 1 =
4,294,967,295`, and this exhibits the largest of them. A check never shown capable of failing is
not a check — the same discipline as `Lane/Prox/RecordWordBridges.fieldPrimeWord_toNat_ne`. -/
theorem limb_bound_insufficient :
    ∃ lo hi : F P, lo.val < 2 ^ 32 ∧ hi.val < 2 ^ 32 ∧ ¬ (lo.val + 2 ^ 32 * hi.val < P) := by
  have hP := P_eq
  refine ⟨((4294967295 : ℕ) : F P), ((4294967295 : ℕ) : F P), ?_, ?_, ?_⟩ <;>
    rw [val_cast_lt (by rw [P_eq]; omega)] <;> omega

/-- **The constraint's content**: `lo · (1 − d·z) = 0` with `d = hi − (2^32 − 1)` forces `lo = 0`
when `hi` is the top value, whatever `z` is. No range assumption. -/
theorem below_of_witness {lo hi z : F P} (h : lo * (1 - (hi - 4294967295) * z) = 0) :
    hi = 4294967295 → lo = 0 := by
  intro ht
  rw [ht, sub_self, zero_mul, sub_zero, mul_one] at h
  exact h

/-- **The honest witness satisfies it**: with `z = d⁻¹`, either `d ≠ 0` and the bracket vanishes,
or `d = 0` and the low limb is zero. -/
theorem below_complete_value {lo hi : F P} (h : hi = 4294967295 → lo = 0) :
    lo * (1 - (hi - 4294967295) * (hi - 4294967295)⁻¹) = 0 := by
  by_cases hd : hi - (4294967295 : F P) = 0
  · rw [h (by rwa [sub_eq_zero] at hd), zero_mul]
  · rw [mul_inv_cancel₀ hd, sub_self, mul_zero]

/-! ## 1. One word's below-prime check, as its own assertion

**Kept as a sub-circuit rather than inlined into `slotMain`'s loop, on purpose.** A raw `witness`
inside `Circuit.forEach` leaves `h_env` as a conjunction of
`Environment.UsesLocalWitnessesCompleteness` over the loop bodies: `rw` rejects it ("not an
equality"), and `rcases` rejects it ("`.2` … is not an inductive datatype"). Measured twice,
15 Nov. At the top level of its own circuit the witness's value is an ordinary equation — the
shape `FlashVerify.Transcript.Draw.drawMain` uses — and the enclosing loop then needs no `h_env`
at all, exactly like the two range-check loops beside it. -/

section Below

/-- Cell 0 is the low limb, cell 1 the high: `lo · (1 − d·z) = 0` with `d = hi − (2^32 − 1)` and
`z` witnessed as `d⁻¹`. Same gadget as `Transcript.Draw.drawMain`, on two limb cells rather than
eight byte cells. -/
-- `d` is `let`-bound WITH ITS TYPE, exactly as `drawMain` binds it. Inlining
-- `(x[1] - 4294967295)` into the product instead makes the elaborator postpone the bracket's
-- type, so the literal `1` defaults to `ℕ` and the whole definition fails with
-- `failed to synthesize HSub ℕ (Expression (F P)) _` -- after which the body is `sorry` and
-- sixteen kernel/LCNF/rfl errors cascade from it (measured, 15 Nov).
def belowMain (x : Var (fields 2) (F P)) : Circuit (F P) Unit := do
  let d : Expression (F P) := x[1] - 4294967295
  let z : Expression (F P) ← witness (Witgen.FExpr.inv (.expr d) : field (Witgen.FExpr (F P)))
  assertZero (x[0] * (1 - d * z))

instance belowElaborated : ElaboratedCircuit (F P) (fields 2) unit belowMain := by
  elaborate_circuit

/-- **What the check says**, with no range assumption: a top high limb forces a zero low limb.
With both limbs below `2^32` that is exactly "the word is below `P`" (`word_math`). -/
def BelowSpec (c : fields 2 (F P)) : Prop := c[1] = 4294967295 → c[0] = 0

-- `h_holds` arrives UNMAPPED, over `Expression.eval env input_var[0]`, while the goal and `ht`
-- are over `(Vector.map (Expression.eval env) input_var)[0]`. So normalise `ht` and the goal onto
-- `h_holds`'s form with `simpa … using`, which simps both sides and is the idiom the slot proofs
-- below already use. A `simp only … at h_holds` would instead fail outright with "no progress".
theorem below_soundness :
    FormalAssertion.Soundness (F P) belowMain (fun _ => True) BelowSpec := by
  circuit_proof_start [belowMain, BelowSpec]
  have e := h_input
  subst e
  intro ht
  have ht' : Expression.eval env input_var[1] = 4294967295 := by
    simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using ht
  simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using
    below_of_witness h_holds ht'

theorem below_completeness :
    FormalAssertion.Completeness (F P) belowMain (fun _ => True) BelowSpec := by
  circuit_proof_start [belowMain, BelowSpec]
  have e := h_input
  subst e
  have hs := h_spec
  simp only [eval_vector, ProvableType.eval_fields, Vector.getElem_map] at hs
  rw [h_env]
  exact below_complete_value hs

/-- **One word's below-prime check** (one witness, one constraint). -/
def Below.circuit : FormalAssertion (F P) (fields 2) where
  main := belowMain
  Spec := BelowSpec
  soundness := below_soundness
  completeness := below_completeness

@[circuit_norm] theorem below_guar : Below.circuit.channelsWithGuarantees = [] := rfl

@[circuit_norm] theorem below_req : Below.circuit.channelsWithRequirements = [] := rfl

end Below

section Slot
variable {Lc NW : ℕ} (wl wh : Fin NW → Fin Lc)

/-- **One slot's limbs** are below `2^32`, **and the word they assemble is below `P`**: the cells
at `wl j` (low) and `wh j` (high), `j < NW`. The third conjunct is route (A)'s below-prime check
(lead's ruling, 14 Nov); the first two are CT2's `hx` premise and are unchanged. -/
def LimbSpec (c : Vector (F P) Lc) : Prop :=
  ∀ j : Fin NW, (c[(wl j).val]).val < 2 ^ 32 ∧ (c[(wh j).val]).val < 2 ^ 32 ∧
    (c[(wl j).val]).val + 2 ^ 32 * (c[(wh j).val]).val < P

/-- The limb pairs of one slot's cells, low then high. -/
def pairsOf (x : Var (fields Lc) (F P)) : Vector (Vector (Expression (F P)) 2) NW :=
  Vector.ofFn fun j => #v[x[(wl j).val], x[(wh j).val]]

def slotMain (x : Var (fields Lc) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun j => x[(wl j).val]) fun c =>
    Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) c
  Circuit.forEach (Vector.ofFn fun j => x[(wh j).val]) fun c =>
    Gadgets.ToBits.rangeCheck 32 (pow_lt_P le_rfl) c
  Circuit.forEach (pairsOf wl wh x) fun a => Below.circuit a

instance slotElaborated : ElaboratedCircuit (F P) (fields Lc) unit (slotMain wl wh) := by
  elaborate_circuit

-- Each conjunct is discharged by `simpa` against the GOAL's own form rather than by normalising
-- the hypotheses first: `h1 j` arrives over `input_var[↑(wl ⟨↑j, _⟩)]` while the goal is over
-- `(Vector.map (Expression.eval env) input_var)[↑(wl j)]`, two gaps at once (`Vector.getElem_map`
-- and `Fin.eta`), and a `simp only … at` on the hypotheses closes neither.
set_option maxHeartbeats 4000000 in
theorem slot_soundness :
    FormalAssertion.Soundness (F P) (slotMain wl wh) (fun _ => True) (LimbSpec wl wh) := by
  circuit_proof_start [slotMain, pairsOf, BelowSpec, Gadgets.ToBits.rangeCheck, Below.circuit]
  have e := h_input
  subst e
  obtain ⟨h1, h2, h3⟩ := h_holds
  intro j
  have hb1 := h1 j
  have hb2 := h2 j
  have hb3 := h3 j
  simp only [Vector.getElem_ofFn, Fin.eta, circuit_norm] at hb1 hb2 hb3
  refine ⟨?_, ?_, ?_⟩
  · simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using hb1
  · simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using hb2
  · simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using
      word_math hb1 hb2 hb3

set_option maxHeartbeats 4000000 in
theorem slot_completeness :
    FormalAssertion.Completeness (F P) (slotMain wl wh) (fun _ => True) (LimbSpec wl wh) := by
  circuit_proof_start [slotMain, pairsOf, BelowSpec, Gadgets.ToBits.rangeCheck, Below.circuit]
  have e := h_input
  subst e
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using (h_spec j).1
  · simpa [eval_vector, ProvableType.eval_fields, Vector.getElem_map] using (h_spec j).2.1
  · have s2 := (h_spec j).2.1
    have s3 := (h_spec j).2.2
    simp only [Vector.getElem_ofFn, Fin.eta, circuit_norm, eval_vector,
      ProvableType.eval_fields, Vector.getElem_map] at s2 s3 ⊢
    exact below_of_lt s2 s3

/-- **One slot's limb check**: the cells at `wl j`, `wh j` are below `2^32` and their word is
below `P`. -/
def Slot.circuit : FormalAssertion (F P) (fields Lc) where
  main := slotMain wl wh
  Spec c := LimbSpec wl wh c
  soundness := slot_soundness wl wh
  completeness := slot_completeness wl wh

theorem slot_spec (c : fields Lc (F P)) : (Slot.circuit wl wh).Spec c ↔ LimbSpec wl wh c := Iff.rfl

@[circuit_norm] theorem slot_guar : (Slot.circuit wl wh).channelsWithGuarantees = [] := rfl

@[circuit_norm] theorem slot_req : (Slot.circuit wl wh).channelsWithRequirements = [] := rfl

end Slot

section Rows
variable {Lc NW : ℕ} (wl wh : Fin NW → Fin Lc) (cnt : ℕ)

/-- **`hbd`'s shape plus the word bound**: every slot's limb cells (`wl j`, `wh j`) are below
`2^32` and assemble to a word below `P`. -/
def RowSpec {n : ℕ} (x : ProvableVector (fields Lc) n (F P)) : Prop :=
  ∀ slot (hs : slot < n) (j : Fin NW),
    (x[slot][(wl j).val]).val < 2 ^ 32 ∧ (x[slot][(wh j).val]).val < 2 ^ 32 ∧
      (x[slot][(wl j).val]).val + 2 ^ 32 * (x[slot][(wh j).val]).val < P

/-- **What the honest prover gives**: its limb cells are the 32-bit halves of words, and a real
word is below `P`. -/
def ProverReqLimbs {n : ℕ} (x : ProvableVector (fields Lc) n (F P)) : Prop :=
  ∀ slot (hs : slot < n) (j : Fin NW),
    (x[slot][(wl j).val]).val < 2 ^ 32 ∧ (x[slot][(wh j).val]).val < 2 ^ 32 ∧
      (x[slot][(wl j).val]).val + 2 ^ 32 * (x[slot][(wh j).val]).val < P

def rowsMain (x : Var (ProvableVector (fields Lc) cnt) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach x fun c => Slot.circuit wl wh c

instance rowsElaborated : ElaboratedCircuit (F P) (ProvableVector (fields Lc) cnt) unit
    (rowsMain wl wh cnt) := by
  elaborate_circuit

theorem rows_soundness :
    GeneralFormalCircuit.Soundness (Input := ProvableVector (fields Lc) cnt) (Output := unit) (F P)
      (rowsMain wl wh cnt) (fun _ _ => True) (fun x _ _ => RowSpec wl wh x) := by
  circuit_proof_start [rowsMain]
  have e : ∀ i : Fin cnt, Vector.map (Expression.eval env) input_var[i.val] = input[i.val] :=
    fun i => by rw [← h_input, eval_vector, Vector.getElem_map, ProvableType.eval_fields]
  have hr : RowSpec wl wh input := fun slot hs j => by
    have h1 : LimbSpec wl wh (Vector.map (Expression.eval env) input_var[slot]) := by
      exact h_holds ⟨slot, hs⟩ trivial
    rw [e ⟨slot, hs⟩] at h1
    exact h1 j
  exact hr

theorem rows_completeness :
    GeneralFormalCircuit.Completeness (Input := ProvableVector (fields Lc) cnt) (Output := unit) (F P)
      (rowsMain wl wh cnt) (fun x _ _ => ProverReqLimbs wl wh x) (fun _ _ _ => True) := by
  circuit_proof_start [rowsMain]
  intro i
  have e : Vector.map (Expression.eval env.toEnvironment) input_var[i.val] = input[i.val] := by
    rw [← h_input, eval_vector, Vector.getElem_map, ProvableType.eval_fields]
  rw [e]
  have hs : LimbSpec wl wh input[i.val] := fun j => h_assumptions i.val i.isLt j
  exact ⟨trivial, hs⟩

/-- **The close's limb check** (no lookups): every slot's limb cells at `wl j`, `wh j` are below
`2^32` **and their word is below `P`** (`RowSpec`: the shape of `K2ClosePos.hx_of`'s `hbd`, plus
route (A)'s below-prime conjunct); complete under `ProverReqLimbs`. -/
def LimbRows.circuit : GeneralFormalCircuit (F P) (ProvableVector (fields Lc) cnt) unit where
  main := rowsMain wl wh cnt
  elaborated := rowsElaborated wl wh cnt
  Assumptions _ _ := True
  Spec x _ _ := RowSpec wl wh x
  ProverAssumptions x _ _ := ProverReqLimbs wl wh x
  soundness := rows_soundness wl wh cnt
  completeness := rows_completeness wl wh cnt

-- The close row's soundness needs these as `Or.inl rfl` for each of its two `LimbRows` calls
-- (`K2ChunkCloseCirc.close_soundness`); stated here so the `rfl` is checked on this module's
-- 25-second build rather than inside the 16-minute gate.
@[circuit_norm] theorem rows_guar :
    (LimbRows.circuit wl wh cnt).channelsWithGuarantees = [] := rfl

@[circuit_norm] theorem rows_req :
    (LimbRows.circuit wl wh cnt).channelsWithRequirements = [] := rfl

end Rows

section Append
variable {Lc NW : ℕ} {wl wh : Fin NW → Fin Lc}

/-- **The close's `cs`**: the logged positions' and the fused positions' checks give `hbd` on
`h.lg.cols.append h.rest`. -/
theorem rowSpec_append {n₁ n₂ : ℕ} {a : ProvableVector (fields Lc) n₁ (F P)}
    {b : ProvableVector (fields Lc) n₂ (F P)} (ha : RowSpec wl wh a) (hb : RowSpec wl wh b) :
    RowSpec wl wh (a.append b) := by
  intro slot hs j
  have e : a.append b = a ++ b := rfl
  by_cases h : slot < n₁
  · simpa [e, Vector.getElem_append, h] using ha slot h j
  · simpa [e, Vector.getElem_append, h] using hb (slot - n₁) (by omega) j

/-- **`hbd` for `K2ClosePos.hx_of`**, stated on plain cells: with `cs := h.lg.cols.append h.rest`,
`wl := Ly.wl`, `wh := Ly.wh`, the row spec's first two conjuncts are exactly `hbd`. -/
theorem hbd_of {n : ℕ} {cs : Vector (Vector (F P) Lc) n} (h : RowSpec wl wh cs) :
    ∀ slot (hs : slot < n) (j : Fin NW),
      (cs[slot][(wl j).val]).val < 2 ^ 32 ∧ (cs[slot][(wh j).val]).val < 2 ^ 32 :=
  fun slot hs j => ⟨(h slot hs j).1, (h slot hs j).2.1⟩

/-- **The below-prime fact alone**: route (A)'s conjunct, in the shape the opened-columns third of
`wordsOK` consumes (`K2ColsBelow.colsOf_belowPrime`). -/
theorem hbelow_of {n : ℕ} {cs : Vector (Vector (F P) Lc) n} (h : RowSpec wl wh cs) :
    ∀ slot (hs : slot < n) (j : Fin NW),
      (cs[slot][(wl j).val]).val + 2 ^ 32 * (cs[slot][(wh j).val]).val < P :=
  fun slot hs j => (h slot hs j).2.2

end Append

end FlashVerify.Lane.Enc.K2LimbRange
