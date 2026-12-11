import FlashVerify.Narrow.GChip

/-!
# Export check for the G chip (measurement only)

A test ensemble: the `blake2b_g` chip, `bytes` and `byte_xor`, and a verifier that pulls `n` G
facts from the public input. Only the structural ensemble fields are proved; there is no
ensemble soundness theorem here. `lake exe export_g n` (FlashVerify/Narrow/ExportG.lean) prints
the Rust AIR over Goldilocks.
-/

namespace FlashVerify.Narrow.TestExport
open Air.Flat

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)] [p_32 : Fact (p > 2^32)]
set_option linter.unusedSectionVars false

@[reducible] def Public (n : ℕ) := ProvableVector GMsg n

def pullAll : List (Var GMsg (F p)) → VerifierM (F p) Unit
  | [] => pure ()
  | m :: ms => do Verifier.pull gChannel m; pullAll ms

omit p_large_enough in
theorem pullAll_guarantees : ∀ (ms : List (Var GMsg (F p))) (c : RawChannel (F p)),
    c ∈ (pullAll ms).operations.channelsWithGuarantees → c = gChannel.toRaw
  | [] => by simp [pullAll, circuit_norm]
  | m :: ms => by
    intro c hc
    simp only [pullAll, circuit_norm] at hc
    rcases hc with hc | hc
    · exact hc
    · exact pullAll_guarantees ms c hc

omit p_large_enough in
theorem pullAll_requirements : ∀ (ms : List (Var GMsg (F p))),
    (pullAll ms).operations.channelsWithRequirements = []
  | [] => by simp [pullAll, circuit_norm]
  | m :: ms => by
    simp only [pullAll, circuit_norm] at *
    exact pullAll_requirements ms

def verifier (n : ℕ) : Verifier.Program (F p) (Public n) where
  main input := pullAll input.toList
  Spec _ _ := True
  soundness _ _ := trivial

def ensemble (n : ℕ) : Ensemble (F p) (Public n) where
  tables := [gComponent, bytes.component, byteXor.component]
  unique_names := by simp [circuit_norm, gComponent, row, bytes, byteXor]
  channels := [gChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by simp [circuit_norm, gChannel, bytes, byteXor]
  verifier := verifier n
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · revert hc
        simp only [gComponent, row, rowElaborated, circuit_norm]
        intro h
        dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
        unfold ElaboratedCircuit.channelsWithGuarantees at h
        dsimp only at h
        simp only [List.mem_cons, or_self_left,
          List.mem_flatten, List.mem_ofFn] at h
        aesop
      · have hc' : c ∈ [gChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · simp [circuit_norm]
    · simp [circuit_norm]
  verifier_channels := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [pullAll_guarantees _ _ hc]; simp
    · have hc' : c ∈ (pullAll (varFromOffset (F := F p) (Public n) 0).toList).operations.channelsWithRequirements := hc
      rw [pullAll_requirements] at hc'; simp at hc'

end FlashVerify.Narrow.TestExport
