import FlashVerify.Lane.Prox.RecordPadScan
import FlashVerify.Lane.Prox.RecordShapeNat

/-! One member/oracle assertion. Its spec stays opaque in the enclosing scan. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure MemberEntryInput (pads members : Nat) (R : TypeMap) (F : Type) where
  enabled : F
  oracle : F
  memberCount : F
  member : Vector F members
  oracleData : RowOracleCells pads F
  state : R F
deriving ProvableStruct

section
variable {R Q : TypeMap} [ProvableType R] [ProvableType Q]
variable (query : {F : Type} → F → PadCells F → R F → Q F)
variable (C : GeneralFormalCircuit (F P) Q Ext)
variable (constant : Circuit.ConstantLength (fun x : Var (ProvablePair field Q) (F P) => computedZero C x))
variable (query_eval : ∀ (env : Environment (F P)) (o : Expression (F P))
    (p : PadCells (Expression (F P))) (r : R (Expression (F P))),
    eval env (query o p r) = query (env o) (eval env p) (eval env r))

def memberEntryMain (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P)
    (i : Var (MemberEntryInput pads members R) (F P)) : Circuit (F P) Unit := do
  let selected ← membership members hm ⟨i.memberCount, i.oracle, i.member⟩
  padOracle query C constant query_eval pads hp
    ⟨i.enabled * selected, i.oracle, i.oracleData, i.state⟩

instance memberEntryElaborated (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P) :
    ElaboratedCircuit (F P) (MemberEntryInput pads members R) unit
      (memberEntryMain query C constant query_eval pads members hp hm) := by
  elaborate_circuit_with {
    localLength _ := members * 2 + 3 + (pads * 2 + pads * (computedZero C).localLength default)
    channelsWithGuarantees := C.channelsWithGuarantees
    output _ _ := () }
    using (by
      refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro i
        simp only [memberEntryMain, membership, padOracle, circuit_norm, Nat.add_assoc]
        rfl
      · simp only [memberEntryMain, membership, padOracle, circuit_norm]
        exact fun _ h => h)

@[irreducible] def memberEntrySpec {pads members : Nat}
    (i : MemberEntryInput pads members R (F P)) (d : ProverData (F P)) : Prop :=
  i.enabled = 1 → (∃ j : Fin members, j.val < i.memberCount.val ∧ i.member[j] = i.oracle) →
    ∀ l : Fin pads, l.val < i.oracleData.padCount.val →
      C.Spec (query i.oracle i.oracleData.pad[l] i.state) ⟨0, 0, 0⟩ d

@[irreducible] def memberEntryHonest {pads members : Nat}
    (i : MemberEntryInput pads members R (F P)) (d : ProverData (F P))
    (hint : ProverHint (F P)) : Prop :=
  padScanHonest query C (padOracleView (⟨i.enabled *
    (if ∃ j : Fin members, j.val < i.memberCount.val ∧ i.member[j] = i.oracle then 1 else 0),
      i.oracle, i.oracleData, i.state⟩ : PadOracleInput pads R (F P))) d hint

theorem memberEntry_of_specs {pads members : Nat}
    (i : MemberEntryInput pads members R (F P)) (d : ProverData (F P)) (selected : F P)
    (hm : membershipSpec ⟨i.memberCount, i.oracle, i.member⟩ selected)
    (hp : padScanSpec query C
      (padOracleView (⟨i.enabled * selected, i.oracle, i.oracleData, i.state⟩ : PadOracleInput pads R (F P))) d) :
    memberEntrySpec query C i d := by
  unfold memberEntrySpec
  intro he hmem l hl
  unfold membershipSpec at hm
  rw [if_pos hmem] at hm
  exact hp (by simp only [padOracleView, he, hm, one_mul]) l hl

theorem memberEntry_soundness (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit.Soundness (Input := MemberEntryInput pads members R) (Output := unit)
      (F P) (memberEntryMain query C constant query_eval pads members hp hm)
      (fun i d => ∀ l : Fin pads, C.Assumptions (query i.oracle i.oracleData.pad[l] i.state) d)
      (fun i _ d => memberEntrySpec query C i d) := by
  circuit_proof_start [memberEntryMain, membership, padOracle, eval_vector]
  obtain ⟨he, ho, hmc, hmem, hc, hmask, hmain, hmaskrows, hpc, hpad, hr⟩ := h_input
  obtain ⟨hmems, hpads⟩ := h_holds
  let data : RowOracleCells pads (F P) :=
    ⟨input_oracleData_code, input_oracleData_maskCode, input_oracleData_mainRows,
      input_oracleData_maskRows, input_oracleData_padCount, input_oracleData_pad⟩
  let i : MemberEntryInput pads members R (F P) :=
    ⟨input_enabled, input_oracle, input_memberCount, input_member, data, eval env input_var_state⟩
  refine ⟨memberEntry_of_specs query C i env.data _ hmems (hpads h_assumptions), ?_⟩
  exact Or.inr h_assumptions

theorem memberEntry_honest_of_flag {pads members : Nat}
    (i : MemberEntryInput pads members R (F P)) (d : ProverData (F P))
    (hint : ProverHint (F P)) (selected : F P)
    (hm : membershipSpec ⟨i.memberCount, i.oracle, i.member⟩ selected)
    (hh : memberEntryHonest query C i d hint) :
    padScanHonest query C
      (padOracleView (⟨i.enabled * selected, i.oracle, i.oracleData, i.state⟩ : PadOracleInput pads R (F P))) d hint := by
  unfold membershipSpec at hm
  rw [hm]
  unfold memberEntryHonest at hh
  exact hh

theorem memberEntry_completeness (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit.Completeness (Input := MemberEntryInput pads members R) (Output := unit)
      (F P) (memberEntryMain query C constant query_eval pads members hp hm)
      (fun i d hint => memberEntryHonest query C i d hint) (fun _ _ _ => True) := by
  circuit_proof_start [memberEntryMain, membership, padOracle, eval_vector]
  obtain ⟨he, ho, hmc, hmem, hc, hmask, hmain, hmaskrows, hpc, hpad, hr⟩ := h_input
  let data : RowOracleCells pads (F P) :=
    ⟨input_oracleData_code, input_oracleData_maskCode, input_oracleData_mainRows,
      input_oracleData_maskRows, input_oracleData_padCount, input_oracleData_pad⟩
  let i : MemberEntryInput pads members R (F P) :=
    ⟨input_enabled, input_oracle, input_memberCount, input_member, data, eval env.toEnvironment input_var_state⟩
  exact memberEntry_honest_of_flag query C i env.data env.hint _ h_env.1 h_assumptions

def memberEntry (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit (F P) (MemberEntryInput pads members R) unit where
  main := memberEntryMain query C constant query_eval pads members hp hm
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by
    simp only [memberEntryMain, membership, padOracle, circuit_norm]
  Assumptions i d := ∀ l : Fin pads, C.Assumptions (query i.oracle i.oracleData.pad[l] i.state) d
  Spec i _ d := memberEntrySpec query C i d
  ProverAssumptions i d hint := memberEntryHonest query C i d hint
  soundness := memberEntry_soundness query C constant query_eval pads members hp hm
  completeness := memberEntry_completeness query C constant query_eval pads members hp hm
end
end FlashVerify.Lane.Prox.Record
