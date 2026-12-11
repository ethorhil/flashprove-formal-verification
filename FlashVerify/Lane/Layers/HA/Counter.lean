import FlashVerify.Pilot.K3Tie
import FlashVerify.Transcript.Draw
import FlashVerify.Lane.Layers.K5Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G14 `CounterAt`: the slot counter at a plan position, and the room

The ledger's slot counter `F.next` moves by plan constants only: `take n` by `n`, a masked sum by
its own slots and end values (`MaskedSum.hear`: `F.next + ownSlots all + n`). So at every position
the counter is a plan constant `p.first + offset(pos)` (HA-1 section 4; MS-1 r2 "append-only holds
for K5"). The chunk carries the counter in `C` and checks it once against the plan constant:

* **`CounterAt`**: the carried counter equals the plan's (an `aux` cell or a circuit constant):
  one linear constraint, no cell (`FormalAssertion`). After a check the counter is a plan constant,
  so the room `next + k ≤ ns` is a plan fact (decided on the plan, no range check in the row), and
  every later counter value `next + k` is wiring.
* Spec side:
  - `next_val`: `(next + k).val = next.val + k` when it stays below `P` (the plan bound);
  - `freeIn_runW`: writes at the counter keep the rest of the stretch free
    (`FreeIn F j b` → `FreeIn (applyW F (runW j v f)) (j + |v|) b`);
  - `freeIn_next`: `FreeIn` does not read `next` (so a counter move keeps it);
  - `take_eq`: K5's `take n` on free slots writes `runW F.next v 1` and moves the counter by `n`
    (the G1 writes with factor 1).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.Draw (P P_eq)
open OnBytes (E oneE)
open OnBytes.Model (Fork)
open FlashVerify.Pilot.K3Tie (W setW applyW runW freeIn_setW hideRun_eq)
open VerifiableInference.Desc.Part.MaskedSum (FreeIn)

/-- The carried counter and the plan's. -/
structure CtrIn (F : Type) where
  next : F
  plan : F
deriving ProvableStruct

def ctrMain (i : Var CtrIn (F P)) : Circuit (F P) Unit := assertZero (i.next - i.plan)

instance ctrElaborated : ElaboratedCircuit (F P) CtrIn unit ctrMain := by
  elaborate_circuit

/-- **G14 CounterAt**: the carried counter is the plan's. -/
def CounterAt : FormalAssertion (F P) CtrIn where
  main := ctrMain
  Spec i := i.next = i.plan
  soundness := by
    circuit_proof_start [ctrMain]
    exact sub_eq_zero.mp h_holds
  completeness := by
    circuit_proof_start [ctrMain]
    rw [h_spec, sub_self]

theorem counterAt_localLength (i : Var CtrIn (F P)) : CounterAt.localLength i = 0 := rfl

/-! ## Spec side -/

/-- The counter moved by a plan constant, as a number. -/
theorem next_val (next : F P) (k : ℕ) (h : next.val + k < P) :
    (next + (k : F P)).val = next.val + k := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < P), Nat.mod_eq_of_lt h]

/-- `FreeIn` does not read the counter. -/
theorem freeIn_next {F : Fork} {a b : ℕ} (n : ℕ) (h : FreeIn F a b) : FreeIn { F with next := n } a b := h

/-- **Writes at the counter keep the rest free.** -/
theorem freeIn_runW (f : E) : ∀ (v : List E) (j b : ℕ) (F : Fork), FreeIn F j b →
    FreeIn (applyW F (runW j v f)) (j + v.length) b
  | [], j, b, F, h => by simpa [applyW, runW] using h
  | y :: v, j, b, F, h => by
    have h1 := freeIn_setW y f h
    have := freeIn_runW f v (j + 1) b (setW F (j, y, f)) h1
    simpa [runW, applyW, List.foldl_cons, Nat.add_assoc, Nat.add_comm 1] using this

open VerifiableInference.Desc.First.Att.P (take) in
/-- **K5's `take` at the counter**: on free slots, `n` scalars `v` are written at `F.next …` with
factor 1, and the counter moves by `n`. -/
theorem take_eq (n : ℕ) (F : Fork) (r : Fmt.RoundView) (rs : List Fmt.RoundView) (lead : ℕ)
    (v : List E) (hv : VerifiableInference.Desc.Part.MaskedSum.scalars ((r.vals.drop lead).take n) = some v)
    (hl : v.length = n) (hfree : FreeIn F F.next (F.next + n)) :
    take n (F, r :: rs, lead) =
      some (F.next, applyW { F with next := F.next + n } (runW F.next v oneE), r :: rs, lead + n) := by
  have hr := hideRun_eq { F with next := F.next + n } F.next v oneE (by rw [hl]; exact hfree)
  simp only [take, hv, hl, beq_self_eq_true, guard_true, hr, bind, Option.bind, pure]

end FlashVerify.Lane.Layers.HA
