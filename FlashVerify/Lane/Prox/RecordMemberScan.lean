import FlashVerify.Lane.Prox.RecordMemberEntry

/-! Scan every present oracle that belongs to the selected group.  Selection
and membership are computed from cells before the proved per-oracle scan. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

structure MemberPadInput (oracleSlots pads members : Nat) (R : TypeMap) (F : Type) where
  enabled : F
  memberCount : F
  member : Vector F members
  oracleCount : F
  oracles : Vector (RowOracleCells pads F) oracleSlots
  state : R F
deriving ProvableStruct

section
variable {R Q : TypeMap} [ProvableType R] [ProvableType Q]
variable (query : {F : Type} → F → PadCells F → R F → Q F)
variable (C : GeneralFormalCircuit (F P) Q Ext)
variable (constant : Circuit.ConstantLength (fun x : Var (ProvablePair field Q) (F P) =>
  computedZero C x))
variable (query_eval : ∀ (env : Environment (F P)) (o : Expression (F P))
    (p : PadCells (Expression (F P))) (r : R (Expression (F P))),
    eval env (query o p r) = query (env o) (eval env p) (eval env r))

@[implicit_reducible] def memberEntryConstant (pads members : Nat) (hp : pads ≤ P) (hm : members ≤ P) :
    Circuit.ConstantLength (fun x : Var (MemberEntryInput pads members R) (F P) =>
      memberEntry query C constant query_eval pads members hp hm x) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro x n
  rfl

def memberPadMain (oracles pads members : Nat) (ho : oracles ≤ P)
    (hp : pads ≤ P) (hm : members ≤ P)
    (i : Var (MemberPadInput oracles pads members R) (F P)) : Circuit (F P) Unit := do
  let active ← prefixCircuit oracles ho i.oracleCount
  assertionScan oracles (memberEntry query C constant query_eval pads members hp hm)
    (memberEntryConstant query C constant query_eval pads members hp hm)
    (Vector.ofFn fun k : Fin oracles =>
      ⟨i.enabled * active[k], Expression.const (k.val : F P), i.memberCount, i.member, i.oracles[k], i.state⟩)

instance memberPadElaborated (oracles pads members : Nat) (ho : oracles ≤ P)
    (hp : pads ≤ P) (hm : members ≤ P) :
    ElaboratedCircuit (F P) (MemberPadInput oracles pads members R) unit
      (memberPadMain query C constant query_eval oracles pads members ho hp hm) := by
  elaborate_circuit

@[irreducible] def memberPadSpec {oracles pads members : Nat}
    (i : MemberPadInput oracles pads members R (F P)) (d : ProverData (F P)) : Prop :=
  i.enabled = 1 → ∀ k : Fin oracles, k.val < i.oracleCount.val →
    (∃ j : Fin members, j.val < i.memberCount.val ∧ i.member[j] = (k.val : F P)) →
    ∀ l : Fin pads, l.val < i.oracles[k].padCount.val →
      C.Spec (query (k.val : F P) i.oracles[k].pad[l] i.state) ⟨0, 0, 0⟩ d

variable (hC : ∀ i d, C.Assumptions i d)
include hC
theorem memberPad_soundness (oracles pads members : Nat) (ho : oracles ≤ P)
    (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit.Soundness (Input := MemberPadInput oracles pads members R) (Output := unit)
      (F P) (memberPadMain query C constant query_eval oracles pads members ho hp hm)
      (fun _ _ => True) (fun i _ d => memberPadSpec query C i d) := by
  circuit_proof_start [memberPadMain, assertionScan, memberEntry, prefixCircuit, eval_vector]
  obtain ⟨he, hmc, hmem, hoc, horacles, hr⟩ := h_input
  obtain ⟨ha, hpads⟩ := h_holds
  have horacle (k : Fin oracles) :
      ProvableStruct.eval (α := RowOracleCells pads) env
        (input_var_oracles.get k : RowOracleCells pads (Expression (F P))) =
        (input_oracles.get k : RowOracleCells pads (F P)) := by
    have h := congrArg (fun xs : Vector (RowOracleCells pads (F P)) oracles => xs.get k) horacles
    simpa only [vector_get_fin, Vector.getElem_map, Fin.getElem_fin,
      ProvableStruct.eval_eq_eval (α := RowOracleCells pads)] using h
  simp only [vector_get_fin] at horacle
  have hs := hpads (by intro k l; exact hC _ _)
  refine ⟨?_, ?_⟩
  · unfold memberPadSpec
    intro hen k hk hmember l hl
    dsimp only at hen hk hmember hl
    have hactive := ha k
    have hpad := hs k
    simp only [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map,
      Vector.getElem_mapRange, Vector.getElem_mapIdx, circuit_norm, horacle, hr] at hactive hpad
    unfold memberEntrySpec at hpad
    rw [if_pos hk] at hactive
    exact hpad (by simp only [hen, hactive, one_mul, mul_one]) hmember l hl
  · right
    intro k l
    exact hC _ _

def memberPadOracle {oracles pads members : Nat}
    (i : MemberPadInput oracles pads members R (F P)) (k : Fin oracles) :
    PadOracleInput pads R (F P) :=
  ⟨i.enabled * (if k.val < i.oracleCount.val then 1 else 0) *
      (if ∃ j : Fin members, j.val < i.memberCount.val ∧ i.member[j] = (k.val : F P)
        then 1 else 0),
    (k.val : F P), i.oracles[k], i.state⟩

@[irreducible] def memberPadHonest {oracles pads members : Nat}
    (i : MemberPadInput oracles pads members R (F P))
    (d : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  ∀ k : Fin oracles,
    padScanHonest query C (padOracleView (memberPadOracle i k)) d hint

omit hC in
theorem memberPad_completeness (oracles pads members : Nat) (ho : oracles ≤ P)
    (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit.Completeness (Input := MemberPadInput oracles pads members R) (Output := unit)
      (F P) (memberPadMain query C constant query_eval oracles pads members ho hp hm)
      (fun i d hint => memberPadHonest query C i d hint) (fun _ _ _ => True) := by
  circuit_proof_start [memberPadMain, assertionScan, memberEntry, prefixCircuit, eval_vector]
  obtain ⟨he, hmc, hmem, hoc, horacles, hr⟩ := h_input
  obtain ⟨ha, hpads⟩ := h_env
  unfold memberPadHonest at h_assumptions
  intro k
  have horacle : ProvableStruct.eval (α := RowOracleCells pads) env.toEnvironment
      (input_var_oracles.get k : RowOracleCells pads (Expression (F P))) =
      (input_oracles.get k : RowOracleCells pads (F P)) := by
    have h := congrArg (fun xs : Vector (RowOracleCells pads (F P)) oracles => xs.get k) horacles
    simpa only [vector_get_fin, Vector.getElem_map, Fin.getElem_fin,
      ProvableStruct.eval_eq_eval (α := RowOracleCells pads)] using h
  simp only [vector_get_fin] at horacle
  have hactive := ha k
  simp only [Fin.getElem_fin, Vector.getElem_map, Vector.getElem_mapRange,
    Vector.getElem_mapIdx, circuit_norm] at hactive
  simp only [Vector.getElem_ofFn, Fin.getElem_fin,
    Vector.getElem_map, Vector.getElem_mapRange, Vector.getElem_mapIdx, circuit_norm,
    horacle, hr, hactive]
  simpa only [memberEntryHonest, memberPadOracle, padOracleView, Fin.getElem_fin]
    using h_assumptions k

def memberPad (oracles pads members : Nat) (ho : oracles ≤ P)
    (hp : pads ≤ P) (hm : members ≤ P) :
    GeneralFormalCircuit (F P) (MemberPadInput oracles pads members R) unit where
  main := memberPadMain query C constant query_eval oracles pads members ho hp hm
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by
    simp only [memberPadMain, assertionScan, memberEntry, prefixCircuit, circuit_norm]
  Spec i _ d := memberPadSpec query C i d
  ProverAssumptions i d hint := memberPadHonest query C i d hint
  soundness := memberPad_soundness query C constant query_eval hC oracles pads members ho hp hm
  completeness := memberPad_completeness query C constant query_eval oracles pads members ho hp hm
end
end FlashVerify.Lane.Prox.Record
