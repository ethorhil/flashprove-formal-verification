import FlashVerify.Transcript.CallC
import FlashVerify.Transcript.Query

/-!
# One round of a transcript chain with the round counter as a cell

As `Transcript.Query` (`Chain.queryW` on `(N + 1) / 2` calls and the work gate), but the calls are
`CallC.circuit`: the hashed index (round `r + 1` of the chain, the second hashed word) is the input
word `x.idx`, so one circuit serves every round of a chain with the same shape.

The spec is `Query.Spec` at every `r` with `x.idx.toU.toNat = r + 1`. `Fmt.askOK` asks of the index
only `1 ≤ i` (Fmt/Rules5.lean); the form `idx = r + 1` gives that, and the index word's value is
below `2^64` by construction (`Word.toU`), so no range constraint is needed here. (A caller whose
counter is a field cell must still tie `r` to `idx` without wrap-around: `Pilot.RoundFactD`.)

* `spec_of`: from the calls' `CallC` specs and the gate's, via `Query.spec_of`.
* `Assumptions`: `idx` is `Ok` and `Query.Assumptions` hold at the round `r` with `idx = r + 1`.
-/

namespace FlashVerify.Transcript.QueryC
open Run.Blake2b
open FlashVerify.Transcript.Query (calls Gate GateSpec Output get_mapFinRange get0_mapFinRange
  ps_get0 gate_of)

section Circuit
open FlashVerify.Narrow
variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
  [p_48 : Fact (p > 2^48)]
set_option linter.unusedSectionVars false

def main (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (x : Var (CallC.Inputs n) (F p)) :
    Circuit (F p) (Var (Output w K) (F p)) := do
  let cs ← Circuit.mapFinRange (calls w K) (fun j => CallC.circuit n lab kind w j.val hn x)
    ⟨_, fun j o => CallC.localLength_eq n lab kind w j.val hn x o⟩
  Gate w hw ⟨((cs[0]'(NeZero.pos _))[0]).lo, x.nonce⟩
  return cs

instance elaborated (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) :
    ElaboratedCircuit (F p) (CallC.Inputs n) (Output w K) (main n lab kind w K hn hw) := by
  elaborate_circuit

/-- **The round's spec**: at every `r` with `idx = r + 1`, `Query.Spec` (FlashProve's
`Chain.queryW` from round `r` gives `⟨lab, next, r + 1⟩` and the verifier's blocks, read from the
calls' words; all output limbs below `2^32`). -/
def Spec {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (x : CallC.Inputs n (F p))
    (cs : Output w K (F p)) : Prop :=
  ∀ r : ℕ, x.idx.toU.toNat = r + 1 → Query.Spec lab r kind w K x.toCall cs

/-- **The round's spec from its sub-facts**: the calls' specs and the gate's. -/
theorem spec_of {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32))
    (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) (xv : CallC.Inputs n (F p))
    (cs : Output w K (F p))
    (hcs : ∀ j : Fin (calls w K), CallC.Spec lab kind w j xv cs[j])
    (hg : (cs[0]'(NeZero.pos _))[0].lo.val < 2 ^ 32 →
      GateSpec w ⟨(cs[0]'(NeZero.pos _))[0].lo, xv.nonce⟩) :
    Spec lab kind w K xv cs := by
  intro r hr
  apply Query.spec_of lab r kind w K hw hlab hk xv.toCall cs
  · intro j
    have h := hcs j
    unfold CallC.Spec at h
    rw [hr] at h
    exact h
  · exact hg

set_option maxHeartbeats 4000000 in
theorem soundness (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit.Soundness (F p) (main n lab kind w K hn hw) (fun _ _ => True)
      (fun x o _ => Spec lab kind w K x o) := by
  circuit_proof_start [main, CallC.circuit, Gate]
  obtain ⟨HC, HG⟩ := h_holds
  apply spec_of lab kind w K hw hlab hk
    ⟨⟨input_idx_lo, input_idx_hi⟩, input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩ _
  · intro j
    rw [get_mapFinRange (p := p)]
    exact HC j
  · rw [get0_mapFinRange (p := p)]
    exact HG

/-- The honest prover's inputs: the index word is `Ok`, it is `r + 1` for a round `r`, and
`Query.Assumptions` hold at `r` (`Ok` limbs, nonce 0 for `w = 0`, a nonce passing the work test). -/
def Assumptions {n : ℕ} (lab : ℕ) (kind : Fmt.Kind) (w : ℕ) (x : CallC.Inputs n (F p)) : Prop :=
  x.idx.Ok ∧ ∃ r : ℕ, x.idx.toU.toNat = r + 1 ∧ Query.Assumptions lab r kind w x.toCall

set_option maxHeartbeats 4000000 in
theorem completeness (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit.Completeness (F p) (main n lab kind w K hn hw)
      (fun x _ _ => Assumptions lab kind w x) (fun x o _ => Spec lab kind w K x o) := by
  circuit_proof_start [main, CallC.circuit, Gate]
  obtain ⟨hidx, r, hr, hQ⟩ := h_assumptions
  have hCA : CallC.Assumptions _ := ⟨hidx, Query.Assumptions.call hQ⟩
  have HC := fun j => h_env j hCA
  have H0 := HC ⟨0, NeZero.pos _⟩
  unfold CallC.Spec at H0
  rw [hr] at H0
  have G := gate_of lab r kind w hw _ hQ _ H0
  refine ⟨⟨hCA, ?_⟩, ?_⟩
  · rw [ps_get0 (p := p)]
    exact G
  · apply spec_of lab kind w K hw hlab hk
      ⟨⟨input_idx_lo, input_idx_hi⟩, input_rho, input_msg, ⟨input_nonce_lo, input_nonce_hi⟩⟩ _
    · intro j
      rw [get_mapFinRange (p := p)]
      exact HC j
    · rw [get0_mapFinRange (p := p)]
      intro _
      rw [ps_get0 (p := p)]
      exact G.2

/-- **One round of a transcript chain, counter as a cell** (`Fmt.Chain.queryW` at
`Fmt.formatHash`): as `Query.circuit`, with the hashed index `r + 1` the input word `idx`. Sound
for any witness; complete when `idx = r + 1` is `Ok` and `Query.Assumptions` hold at `r`. -/
def circuit (n lab : ℕ) (kind : Fmt.Kind) (w K : ℕ) (hn : 8 * n + 32 < 2 ^ 64)
    (hw : w = 0 ∨ (16 ≤ w ∧ w ≤ 32)) (hlab : lab < 2 ^ 48) (hk : kind ≠ .nothing ∨ w = 0) :
    GeneralFormalCircuit (F p) (CallC.Inputs n) (Output w K) where
  main := main n lab kind w K hn hw
  elaborated := elaborated n lab kind w K hn hw
  Spec x o _ := Spec lab kind w K x o
  ProverAssumptions x _ _ := Assumptions lab kind w x
  ProverSpec x o _ := Spec lab kind w K x o
  soundness := soundness n lab kind w K hn hw hlab hk
  completeness := completeness n lab kind w K hn hw hlab hk

end Circuit

end FlashVerify.Transcript.QueryC
