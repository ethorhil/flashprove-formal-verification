import FlashVerify.Pilot.LogAppend

/-!
# The side-log update as its own table

`LogAppend.circuit` inside a chunk row costs `(t + L) / 10` absorbs (106 cells and one
`blake2b_f` pull each) in the row, and the row's Lean module pays for elaborating and proving them
together with everything else (the K3 chunk row: 11.6 min, ~19 GB). Here the update is a table:

* `logChannel t L`: messages `(prev, tail, ev, dig, tl)`; guarantee `LogAppend.Spec t`.
* `row`: one update per row; runs `LogAppend.circuit` and pushes its result.
* `component`: demand-driven by pulls on `logChannel`; padding is the zero row (valid: the
  absorbs need only `Ok` digest words, and the hash chips answer any call).
* `Pull.circuit`: what a chunk row uses instead of `LogAppend.circuit`. It takes the claimed new
  digest and tail as cells (the prover's hints) and pulls the fact. Same `Spec` as
  `LogAppend.circuit`, so a row's soundness proof does not change.
-/

namespace FlashVerify.Pilot.LogTable

open FlashVerify.Log
open FlashVerify.Narrow
open LogAppend (In Out)
open FlashVerify.Draw (P)

/-- A log-update fact: the update's inputs and its result. -/
structure Msg (L : ℕ) (F : Type) where
  prev : Vector (Word F) 4
  tail : Vector F 10
  ev : Vector F L
  dig : Vector (Word F) 4
  tl : Vector F 10
deriving ProvableStruct

variable (t L : ℕ)

def logChannel : Channel (F P) (Msg L) where
  name := "log:" ++ toString t ++ ":" ++ toString L
  Guarantees m _ := LogAppend.Spec t (⟨m.prev, m.tail, m.ev⟩ : In L (F P)) ⟨m.dig, m.tl⟩

/-! ## The table -/

structure RowIn (L : ℕ) (F : Type) where
  prev : Vector (Word F) 4
  tail : Vector F 10
  ev : Vector F L
  mult : F
deriving ProvableStruct

variable (ht : t < 10) (hb : 10 ≤ t + L)

def main (r : Var (RowIn L) (F P)) : Circuit (F P) Unit := do
  let o ← LogAppend.circuit t L ht hb ⟨r.prev, r.tail, r.ev⟩
  (logChannel t L).emit r.mult ⟨r.prev, r.tail, r.ev, o.dig, o.tl⟩

set_option maxRecDepth 20000 in
instance elaborated : ElaboratedCircuit (F P) (RowIn L) unit (main t L ht hb) := by
  elaborate_circuit

theorem soundness : GeneralFormalCircuit.Soundness (Input := RowIn L) (Output := unit) (F P)
    (main t L ht hb) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, LogAppend.circuit, logChannel]
  intro _
  exact h_holds

theorem completeness : GeneralFormalCircuit.Completeness (Input := RowIn L) (Output := unit) (F P)
    (main t L ht hb) (fun r _ _ => ∀ k : Fin 4, r.prev[k].Ok) (fun _ _ _ => True) := by
  circuit_proof_start [main, LogAppend.circuit, logChannel]
  exact h_assumptions

/-- **The log-update table**: every push (multiplicity `≠ 0`) carries a true update. -/
def row : GeneralFormalCircuit (F P) (RowIn L) unit where
  name := "log:" ++ toString t ++ ":" ++ toString L
  main := main t L ht hb
  elaborated := elaborated t L ht hb
  Spec _ _ _ := True
  ProverAssumptions r _ _ := ∀ k : Fin 4, r.prev[k].Ok
  channelsWithRequirements := [(logChannel t L).toRaw]
  soundness := soundness t L ht hb
  completeness := completeness t L ht hb

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

def rowInputOf (m : Var (Msg L) (F P)) : RowIn L (Cell (F P)) :=
  ⟨m.prev.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩, m.tail.map Slice.cell, m.ev.map Slice.cell,
    .multiplicity⟩

def component : Component (F P) where
  circuit := row t L ht hb
  generation := .demand { trigger := .pull, channel := logChannel t L, input m := pure (rowInputOf L m) }

/-! ## The pull a chunk row uses -/

namespace Pull

/-- The update's inputs and the claimed result (hint cells). -/
structure PIn (L : ℕ) (F : Type) where
  i : In L F
  o : Out F
deriving ProvableStruct

def main (x : Var (PIn L) (F P)) : Circuit (F P) (Var Out (F P)) := do
  (logChannel t L).pull ⟨x.i.prev, x.i.tail, x.i.ev, x.o.dig, x.o.tl⟩
  return x.o

instance elaborated : ElaboratedCircuit (F P) (PIn L) Out (main t L) := by
  elaborate_circuit

/-- **Pull one log update.** Sound for any cells (the spec is the guarantee); the honest prover's
claimed cells are the true update. -/
def circuit : GeneralFormalCircuit (F P) (PIn L) Out where
  main := main t L
  elaborated := elaborated t L
  Spec x o _ := LogAppend.Spec t x.i o
  ProverAssumptions x _ _ := LogAppend.Spec t x.i x.o
  ProverSpec x o _ := LogAppend.Spec t x.i o
  soundness := by
    circuit_proof_start [main, logChannel]
    exact h_holds
  completeness := by
    circuit_proof_start [main, logChannel]
    simp only [LogAppend.Spec] at h_assumptions ⊢
    tauto

end Pull

end FlashVerify.Pilot.LogTable
