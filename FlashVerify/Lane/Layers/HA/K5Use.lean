import FlashVerify.Lane.Layers.K5Chain

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1: how K5's `hear` maps onto the gadgets (no step circuit yet)

K5's `hear` (upstream `K5AttentionKind.lean:155`) runs its `script` stage by stage; each round of
the chain (`entriesOf 0 (script p.own)`, 162 at the stored plan) gets a short list of **micro-ops**,
each one gadget of HA-1 (`Lane/Layers/HA/`):

| op | gadget | log cells (G1/G13) | counter move |
|----|--------|--------------------|--------------|
| `take n` (scalars waiting for this round) | G1 `LogWrite` (factor 1, slots `next …`; `Counter.take_eq`) | `8 n` | `n` |
| `begin f` (PSC epsilon) | G3 `FormValue` on the start form `f` (`T`), G4 `Begin` (`mu + eps·T`) | `T`, `eps`: 10 | 0 |
| `round d` (PSC round, `plain d`) | `Round.PscRound (d-1) 1` | `r`: 5 | 0 |
| `endY dY` (PSC Y) | G5 `EndRound dY` | `β`: 5 | 0 |
| `ends own n` (PSC values) | G1 `LogWrite` (factor β, slots `next + own …`), the last claim logged | `8 n + 5` | `own + n` |
| `batch rows` (BAT-sigma) | G6 `Powers (rows - 2)` | `x`: 5 | 0 |
| `point n` (ZERO) | G13 (the drawn point) | `5 n` | 0 |

The skeleton writes (0 shown, factor −1 under a sum's own slots, `MaskedSum.row` step 7) are plan
data: **not logged** (HA-1 finding 2); the represented ledger adds them from the plan.
`decide`/`lay` add no arithmetic (`Heard.laid_fields`).

**Per-position constants** (MS-1 `aux`, plan columns; no cells): `auxOf t0 n0 rs k`:
* `slot`: the counter at round `k` (`n0 +` the moves before it; `CounterAt` checks the carried
  counter against it once per chunk; then the room is a plan fact);
* `tail`: the log's open-tail length at round `k`, `(t0 + cells before) % 10`, the `t` of
  `LogWrite`/`LogStep` (`tail_lt`);
* the form recipe of a `begin` (`Form`: one slot at `next + off`, or a batch over the powers of an
  earlier batch, or `0`) and the round's degrees (`round d`, `endY dY`) are shape constants (in the
  step circuit).

**Carried window in `C`** (values read later in the same chunk, MS-1 r2): the running claim, `eps`,
`T`, β of the open sum, the counter, the log handle; and at two places a batch: `maxima` and the
powers `om` (20 + 20 E3, from round `k` to the next `begin`), and `atIndex`'s 40 end values
(the 20 odd ones used) with `om'` (from atIndex's `ends` over the `batch` to key's `begin`).

* `opsOf`: the micro-ops of each round, by the script (pending `take`s join the next round, as
  `entriesOf`'s lead). **`opsOf_length`**: one list per declared round (`entriesOf`), any lead.
* **`moves_eq`**: the ops' counter moves add up to `slotsOf` (upstream `K5Returns`), for a closed
  script; **`moves_ownC`**: 1072 at the stored plan (`K5Chain.script_ownC_slots`).
-/

namespace FlashVerify.Lane.Layers.HA.K5Use

open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.Part.MaskedSum (Var Ends ownSlots)

/-- A `begin`'s start form, as a recipe (shape constant). -/
inductive Form where
  /-- `slot (next + off)` -/
  | slot (off : ℕ)
  /-- `batched n w first step off`: over the powers of an earlier batch -/
  | batched (n step off : ℕ)
  /-- the constant 0 -/
  | zero
  deriving DecidableEq, Repr

/-- **A micro-op**: one HA-1 gadget. -/
inductive Op where
  | take (n : ℕ)
  | begin
  | round (d : ℕ)
  | endY (dY : ℕ)
  | ends (own n : ℕ)
  | batch (rows : ℕ)
  | point (n : ℕ)
  deriving DecidableEq, Repr

/-- The counter's move. -/
def Op.moves : Op → ℕ
  | .take n => n
  | .ends own n => own + n
  | _ => 0

/-- The op's log cells (writes 8, heard values 5). -/
def Op.cells : Op → ℕ
  | .take n => 8 * n
  | .begin => 10
  | .round _ => 5
  | .endY _ => 5
  | .ends _ n => 8 * n + 5
  | .batch _ => 5
  | .point n => 5 * n

/-- **The micro-ops of each round**, by the script: waiting scalars' `take`s join the next round. -/
def opsOf : List Op → List Stage → List (List Op)
  | _, [] => []
  | pend, .scalars n :: l => opsOf (pend ++ [.take n]) l
  | pend, .sum vs e :: l =>
    (pend ++ [.begin]) :: (vs.map fun v => [Op.round v.d]) ++
      [[.endY e.dY], [.ends (ownSlots (vs ++ [.point OnBytes.zeroE (e.dY + 1)])) e.n]] ++ opsOf [] l
  | pend, .batch rows :: l => (pend ++ [.batch rows]) :: opsOf [] l
  | pend, .point n :: l => (pend ++ [.point n]) :: opsOf [] l

/-- **One list of ops per declared round.** -/
theorem opsOf_length : ∀ (l : List Stage) (pend : List Op) (lead : ℕ),
    (opsOf pend l).length = (entriesOf lead l).length
  | [], _, _ => rfl
  | .scalars n :: l, pend, lead => opsOf_length l _ _
  | .sum vs e :: l, pend, lead => by
    simp [opsOf, entriesOf, VerifiableInference.Desc.Part.MaskedSum.entries, opsOf_length l [] 0]
  | .batch rows :: l, pend, lead => by
    simp [opsOf, entriesOf, opsOf_length l [] 0]
  | .point n :: l, pend, lead => by
    simp [opsOf, entriesOf, opsOf_length l [] 0]

/-- The counter moves of a list of rounds. -/
def movesL (rs : List (List Op)) : ℕ := (rs.map fun r => (r.map Op.moves).sum).sum

theorem rounds_moves (vs : List Var) :
    (List.map (fun r => (r.map Op.moves).sum) (vs.map fun v => [Op.round v.d])).sum = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simpa [Op.moves] using ih

/-- **The ops move the counter by the script's slots** (a closed script: no scalars wait at the
end). -/
theorem moves_eq : ∀ (l : List Stage) (pend : List Op), closed l = true → (l ≠ [] ∨ pend = []) →
    movesL (opsOf pend l) = (pend.map Op.moves).sum + slotsOf l
  | [], pend, _, h => by
    rcases h with h | h
    · exact absurd rfl h
    · subst h; rfl
  | .scalars n :: l, pend, hc, _ => by
    simp only [closed, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    rw [opsOf, moves_eq l _ hc.2 (Or.inl hc.1)]
    simp [slotsOf, Stage.slots, Op.moves]
    omega
  | .sum vs e :: l, pend, hc, _ => by
    have ih := moves_eq l [] hc (Or.inr rfl)
    simp only [opsOf, movesL, List.map_cons, List.map_append, List.sum_cons, List.sum_append] at ih ⊢
    rw [ih, rounds_moves vs]
    simp [slotsOf, Stage.slots, Op.moves]
    omega
  | .batch rows :: l, pend, hc, _ => by
    have ih := moves_eq l [] hc (Or.inr rfl)
    simp only [opsOf, movesL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [slotsOf, Stage.slots, Op.moves]
  | .point n :: l, pend, hc, _ => by
    have ih := moves_eq l [] hc (Or.inr rfl)
    simp only [opsOf, movesL, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [slotsOf, Stage.slots, Op.moves]

/-- **At the stored plan the ops move the counter by 1072**, the group's slots. -/
theorem moves_ownC : movesL (opsOf [] (script FlashVerify.Lane.Layers.K5.ownC)) = 1072 := by
  rw [moves_eq _ [] (by decide +kernel) (Or.inr rfl), FlashVerify.Lane.Layers.K5.script_ownC_slots]
  rfl

theorem opsOf_ownC_length : (opsOf [] (script FlashVerify.Lane.Layers.K5.ownC)).length = 162 := by
  rw [opsOf_length _ [] 0]
  have := FlashVerify.Lane.Layers.K5.rounds_ownC_length
    ⟨0, 0, 0, FlashVerify.Lane.Layers.K5.ownC, []⟩ rfl
  simpa [rounds] using this

/-! ## The per-position constants -/

/-- The plan constants of round `k`: the counter and the log's open-tail length there. -/
structure Aux where
  slot : ℕ
  tail : ℕ
  deriving DecidableEq, Repr

/-- The log cells of a round. -/
def cellsR (r : List Op) : ℕ := (r.map Op.cells).sum

/-- **`aux` at round `k`**, from the counter `n0` and the open-tail length `t0` at round 0. -/
def auxOf (t0 n0 : ℕ) (rs : List (List Op)) (k : ℕ) : Aux :=
  ⟨n0 + movesL (rs.take k), (t0 + ((rs.take k).map cellsR).sum) % 10⟩

theorem tail_lt (t0 n0 : ℕ) (rs : List (List Op)) (k : ℕ) : (auxOf t0 n0 rs k).tail < 10 :=
  Nat.mod_lt _ (by norm_num)

end FlashVerify.Lane.Layers.HA.K5Use
