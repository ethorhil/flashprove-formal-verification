import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Contract.LaneFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The generic frame wrapper, step side (Layers; frame-wrapper item 6)

A lane's step circuit on its carried cells `C` is wrapped to one on `FrC C` (the lane's cells plus
the frame handle cells): the wrapped step runs the lane's step on the inner cells and copies the
handle cells (no new constraint). Its position duty on the framed sequence `withFrame L Fr` follows
from the lane's (`posDuty_frame`; the frame is fixed by `withFrame_segment`), and its interactions
are the lane's (`frameStep_N`).

1. `frameStep`: the wrapped step circuit.
2. `posDuty_frame`: the lane's `PosDuty` gives the wrapped one.
3. `frameStep_N`, `frameStep_assumptions`: the `MKind` side conditions carry over.
4. `frameHint`, `framePad`: hint and padding for the wrapped step.
-/

namespace FlashVerify.Pilot.ChunkVmFrame

open FlashVerify.Contract
open FlashVerify.Contract.Join
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmM
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {C H : TypeMap} [ProvableType C] [ProvableType H] {q : ℕ}

def frameMain (step : GeneralFormalCircuit (F P) (StepA C H q) C) (r : Var (StepA (FrC C) H q) (F P)) :
    Circuit (F P) (Var (FrC C) (F P)) := do
  let o ← step ⟨r.en, r.k, r.x.x, r.h, r.aux⟩
  return ⟨o, r.x.h⟩

instance frameElaborated (step : GeneralFormalCircuit (F P) (StepA C H q) C) :
    ElaboratedCircuit (F P) (StepA (FrC C) H q) (FrC C) (frameMain step) := by
  elaborate_circuit

/-- **The wrapped step**: the lane's step on the inner cells, the handle cells copied. -/
def frameStep (step : GeneralFormalCircuit (F P) (StepA C H q) C) :
    GeneralFormalCircuit (F P) (StepA (FrC C) H q) (FrC C) where
  main := frameMain step
  elaborated := frameElaborated step
  Assumptions a d := step.Assumptions ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ d
  Spec a o d := step.Spec ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ o.x d ∧ o.h = a.x.h
  ProverAssumptions a d hint := step.ProverAssumptions ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ d hint
  ProverSpec a o hint := step.ProverSpec ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ o.x hint
  channelsWithRequirements := step.channelsWithRequirements
  soundness := by
    circuit_proof_start [frameMain]
    -- the handle part `o.h = a.x.h` is closed by the tactic (copied cells)
    exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩
  completeness := by
    circuit_proof_start [frameMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

/-! ## The `MKind` side conditions -/

theorem frameStep_assumptions {step : GeneralFormalCircuit (F P) (StepA C H q) C}
    (h : ∀ a d, step.Assumptions a d) : ∀ a d, (frameStep step).Assumptions a d :=
  fun _ d => h _ d

/-- The wrapped step's interactions are the lane step's. -/
theorem frameStep_N (step : GeneralFormalCircuit (F P) (StepA C H q) C) (name : String)
    (h : ∀ off a, ∀ ia ∈ FlatOperation.interactions (step.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    ∀ off a, ∀ ia ∈ FlatOperation.interactions ((frameStep step).toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name := by
  intro off a ia hia
  apply h off ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ ia
  simpa [frameStep, frameMain, GeneralFormalCircuit.toSubcircuit,
    GeneralFormalCircuit.WithHint.toSubcircuit, Operations.toNested_toFlat, circuit_norm,
    Operations.toFlat] using hia

/-- The wrapped step's hint: the lane's, on the inner cells. -/
def frameHint (hint : Var (Msg C) (F P) → H (Cell (F P))) : Var (Msg (FrC C)) (F P) → H (Cell (F P)) :=
  fun m => hint ⟨m.k, m.d, m.x.x⟩

/-- The wrapped step's padding row: the lane's, with handle cells `0`. -/
def framePad (pad : StepA C H q (F P)) : StepA (FrC C) H q (F P) :=
  ⟨pad.en, pad.k, ⟨pad.x, Vector.replicate 32 0⟩, pad.h, pad.aux⟩

/-! ## The position duty -/

/-- **The wrapped step's position duty** on the framed sequence, from the lane step's: the inner
cells move by the lane's segment, the handle cells (copied) keep standing for the fixed frame. -/
theorem posDuty_frame {L : SeqSpec} {Fr : Type} (bf : Ledger.BlobFor Fr)
    {RC : C (F P) → L.σ → Prop} {At : ℕ → Vector (F P) q → Prop} {off : ℕ} {ρ : ℕ → ℕ} {n : ℕ}
    {step : GeneralFormalCircuit (F P) (StepA C H q) C} (hd : PosDuty L RC At off ρ n step) :
    PosDuty (withFrame L Fr) (frameRC RC bf) At off ρ n (frameStep step) := by
  rintro a o d ⟨hs, hh⟩ hen hk1 hkn hat ⟨t, f⟩ ⟨hx1, hx2⟩
  rcases hd ⟨a.en, a.k, a.x.x, a.h, a.aux⟩ o.x d hs hen hk1 hkn hat t hx1 with ⟨t', hr, hseg⟩ | hc
  · refine Or.inl ⟨(t', f), ⟨hr, ?_⟩, withFrame_segment.2 ⟨hseg, rfl⟩⟩
    rw [hh]
    exact hx2
  · exact Or.inr hc

end FlashVerify.Pilot.ChunkVmFrame
