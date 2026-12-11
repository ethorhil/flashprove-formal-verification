import FlashVerify.Lane.Prox.RecordAssert

/-! A pad scan proved with abstract state and abstract coefficient circuit.
Specialization to a concrete row uses these theorems with `exact`. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure PadScanInput (pads : Nat) (R : TypeMap) (F : Type) where
  enabled : F
  oracle : F
  count : F
  pad : Vector (PadCells F) pads
  state : R F
deriving ProvableStruct

structure PadOracleInput (pads : Nat) (R : TypeMap) (F : Type) where
  enabled : F
  oracle : F
  oracleData : RowOracleCells pads F
  row : R F
deriving ProvableStruct

def padOracleView {pads : Nat} {R : TypeMap} {F : Type}
    (i : PadOracleInput pads R F) : PadScanInput pads R F :=
  ⟨i.enabled, i.oracle, i.oracleData.padCount, i.oracleData.pad, i.row⟩

theorem padOracleView_eval {pads : Nat} {R : TypeMap} [ProvableType R]
    (env : Environment (F P)) (i : PadOracleInput pads R (Expression (F P))) :
    eval env (padOracleView i) = padOracleView (eval env i) := by
  cases i with
  | mk en o data row =>
    cases data
    simp only [padOracleView, circuit_norm]

section
variable {R Q : TypeMap} [ProvableType R] [ProvableType Q]
variable (query : {F : Type} → F → PadCells F → R F → Q F)
variable (C : GeneralFormalCircuit (F P) Q Ext)
variable (constant : Circuit.ConstantLength (fun x : Var (ProvablePair field Q) (F P) =>
  computedZero C x))

def padScanMain (pads : Nat) (hp : pads ≤ P)
    (i : Var (PadScanInput pads R) (F P)) : Circuit (F P) Unit := do
  let active ← prefixCircuit pads hp i.count
  assertionScan pads (computedZero C) constant (Vector.ofFn fun k : Fin pads =>
    (i.enabled * active[k], query i.oracle i.pad[k] i.state))

instance padScanElaborated (pads : Nat) (hp : pads ≤ P) :
    ElaboratedCircuit (F P) (PadScanInput pads R) unit
      (padScanMain query C constant pads hp) := by
  elaborate_circuit_with {
    localLength _ := pads * 2 + pads * (computedZero C).localLength default
    channelsWithGuarantees := C.channelsWithGuarantees
    output _ _ := () }
    using (by
      refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro i
        simp only [padScanMain, assertionScan, prefixCircuit, circuit_norm]
        rfl
      · simp only [padScanMain, assertionScan, computedZero, prefixCircuit, circuit_norm]
        exact fun _ h => h)

def padScanSpec {pads : Nat} (i : PadScanInput pads R (F P)) (d : ProverData (F P)) : Prop :=
  i.enabled = 1 → ∀ k : Fin pads, k.val < i.count.val →
    C.Spec (query i.oracle i.pad[k] i.state) ⟨0, 0, 0⟩ d

variable (query_eval : ∀ (env : Environment (F P)) (o : Expression (F P))
    (p : PadCells (Expression (F P))) (r : R (Expression (F P))),
    eval env (query o p r) = query (env o) (eval env p) (eval env r))

def padScanHonest {pads : Nat} (i : PadScanInput pads R (F P))
    (d : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  ∀ k : Fin pads, (computedZero C).ProverAssumptions
    (i.enabled * (if k.val < i.count.val then 1 else 0),
      query i.oracle i.pad[k] i.state) d hint

include query_eval
theorem padScan_soundness (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit.Soundness (Input := PadScanInput pads R) (Output := unit)
      (F P) (padScanMain query C constant pads hp)
      (fun i d => ∀ k : Fin pads, C.Assumptions (query i.oracle i.pad[k] i.state) d)
      (fun i _ d => padScanSpec query C i d) := by
  circuit_proof_start [padScanMain, assertionScan, computedZero, prefixCircuit, eval_vector]
  obtain ⟨he, ho, hc, hpads, hr⟩ := h_input
  obtain ⟨hm, hz⟩ := h_holds
  have hquery (k : Fin pads) : eval env (query input_var_oracle input_var_pad[k.val] input_var_state) =
      query input_oracle input_pad[k.val] input_state := by
    rw [query_eval, ho, hr]
    have hread : eval env input_var_pad[k.val] = input_pad[k.val] := by
      have h := congrArg (fun ps : Vector (PadCells (F P)) pads => ps[k]) hpads
      simpa only [Fin.getElem_fin, Vector.getElem_map] using h
    simpa only [ProvableStruct.eval_eq_eval] using
      congrArg (fun p => query input_oracle p input_state) hread
  have hspec := hz (by
    intro j
    simpa only [hquery] using h_assumptions j)
  simp only [hquery] at hspec
  refine ⟨?_, ?_⟩
  · dsimp only [padScanSpec]
    intro hen k hk
    have h := hspec k
    have hm := hm k
    simp only [Fin.getElem_fin, circuit_norm] at hm h
    apply h
    simp only [hen, one_mul, hm, if_pos hk]
  · right
    intro k
    simpa only [Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm, hquery] using h_assumptions k

theorem padScan_completeness (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit.Completeness (Input := PadScanInput pads R) (Output := unit)
      (F P) (padScanMain query C constant pads hp)
      (fun i d hint => padScanHonest query C i d hint) (fun _ _ _ => True) := by
  circuit_proof_start [padScanMain, assertionScan, prefixCircuit, eval_vector]
  obtain ⟨he, ho, hc, hpads, hr⟩ := h_input
  obtain ⟨hm, hz⟩ := h_env
  intro k
  have hquery : eval env.toEnvironment
      (query input_var_oracle input_var_pad[k.val] input_var_state) =
      query input_oracle input_pad[k.val] input_state := by
    rw [query_eval, ho, hr]
    have hread : eval env.toEnvironment input_var_pad[k.val] = input_pad[k.val] := by
      have h := congrArg (fun ps : Vector (PadCells (F P)) pads => ps[k]) hpads
      simpa only [Fin.getElem_fin, Vector.getElem_map] using h
    simpa only [ProvableStruct.eval_eq_eval] using
      congrArg (fun p => query input_oracle p input_state) hread
  have hmask := hm k
  simp only [Fin.getElem_fin, circuit_norm] at hmask
  simpa only [padScanHonest, Vector.getElem_ofFn, Vector.getElem_map,
    Fin.getElem_fin, circuit_norm, hquery, hmask] using h_assumptions k

def padScan (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit (F P) (PadScanInput pads R) unit where
  main := padScanMain query C constant pads hp
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by
    simp only [padScanMain, assertionScan, computedZero, prefixCircuit, circuit_norm]
  Assumptions i d := ∀ k : Fin pads, C.Assumptions (query i.oracle i.pad[k] i.state) d
  Spec i _ d := padScanSpec query C i d
  ProverAssumptions i d hint := padScanHonest query C i d hint
  soundness := padScan_soundness query C constant query_eval pads hp
  completeness := padScan_completeness query C constant query_eval pads hp

def padOracleMain (pads : Nat) (hp : pads ≤ P)
    (i : Var (PadOracleInput pads R) (F P)) : Circuit (F P) Unit :=
  padScanMain query C constant pads hp (padOracleView i)

instance padOracleElaborated (pads : Nat) (hp : pads ≤ P) :
    ElaboratedCircuit (F P) (PadOracleInput pads R) unit
      (padOracleMain query C constant pads hp) := by
  elaborate_circuit_with {
    localLength _ := pads * 2 + pads * (computedZero C).localLength default
    channelsWithGuarantees := C.channelsWithGuarantees
    output _ _ := () }
    using (by
      refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro i
        simp only [padOracleMain, padScanMain, assertionScan, prefixCircuit, circuit_norm]
        rfl
      · simp only [padOracleMain, padScanMain, assertionScan, computedZero, prefixCircuit, circuit_norm]
        exact fun _ h => h)

theorem padOracle_soundness (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit.Soundness (Input := PadOracleInput pads R) (Output := unit)
      (F P) (padOracleMain query C constant pads hp)
      (fun i d => ∀ k : Fin pads,
        C.Assumptions (query i.oracle i.oracleData.pad[k] i.row) d)
      (fun i _ d => padScanSpec query C (padOracleView i) d) := by
  intro offset env vars input hi ha hh
  have hview : eval env (padOracleView vars) = padOracleView input :=
    (padOracleView_eval env vars).trans (congrArg padOracleView hi)
  exact padScan_soundness query C constant query_eval pads hp offset env
    (padOracleView vars) (padOracleView input) hview ha hh

theorem padOracle_completeness (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit.Completeness (Input := PadOracleInput pads R) (Output := unit)
      (F P) (padOracleMain query C constant pads hp)
      (fun i d hint => padScanHonest query C (padOracleView i) d hint)
      (fun _ _ _ => True) := by
  intro offset env vars henv input hi ha
  simp only [CircuitType.eval_expression_prover_to_verifier] at hi
  have hview : eval env.toEnvironment (padOracleView vars) = padOracleView input :=
    (padOracleView_eval env.toEnvironment vars).trans (congrArg padOracleView hi)
  exact padScan_completeness query C constant query_eval pads hp offset env
    (padOracleView vars) henv (padOracleView input)
    (by simpa only [CircuitType.eval_expression_prover_to_verifier] using hview) ha

def padOracle (pads : Nat) (hp : pads ≤ P) :
    GeneralFormalCircuit (F P) (PadOracleInput pads R) unit where
  main := padOracleMain query C constant pads hp
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by
    simp only [padOracleMain, padScanMain, assertionScan, computedZero, prefixCircuit, circuit_norm]
  Assumptions i d := ∀ k : Fin pads,
    C.Assumptions (query i.oracle i.oracleData.pad[k] i.row) d
  Spec i _ d := padScanSpec query C (padOracleView i) d
  ProverAssumptions i d hint := padScanHonest query C (padOracleView i) d hint
  soundness := padOracle_soundness query C constant query_eval pads hp
  completeness := padOracle_completeness query C constant query_eval pads hp
end
end FlashVerify.Lane.Prox.Record
