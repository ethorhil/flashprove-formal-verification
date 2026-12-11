import FlashVerify.Lane.Prox.RecordRunPlacement
import FlashVerify.Lane.Prox.RecordSum

/-! # Exact summands of the row-coefficient fold -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem coeffs_get_outside (c : OnBytes.Coeffs) (j : Nat) (h : c.size ≤ j) :
    c.get j = OnBytes.zeroE := by
  cases c with
  | own v =>
    simp only [OnBytes.Coeffs.size] at h
    simp [OnBytes.Coeffs.get, Array.getD, show ¬j < v.size by omega]
  | stretch v start count =>
    simp only [OnBytes.Coeffs.size] at h
    simp [OnBytes.Coeffs.get, show ¬j < count by omega]

def runValue (r : OnBytes.Run) (o : Nat) (p : OnBytes.Part) (j : Nat) : OnBytes.E :=
  if r.oracle == o && r.part == p && r.first ≤ j && 0 < r.step &&
      (j - r.first) % r.step == 0 && (j - r.first) / r.step < r.coeffs.size then
    r.coeffs.get ((j - r.first) / r.step)
  else OnBytes.zeroE

theorem runValue_without_size (r : OnBytes.Run) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    runValue r o p j =
      if r.oracle = o ∧ r.part = p ∧ r.first ≤ j ∧ 0 < r.step ∧
          (j - r.first) % r.step = 0 then
        r.coeffs.get ((j - r.first) / r.step)
      else OnBytes.zeroE := by
  unfold runValue
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases h : r.oracle = o ∧ r.part = p ∧ r.first ≤ j ∧ 0 < r.step ∧
      (j - r.first) % r.step = 0
  · by_cases hc : (j - r.first) / r.step < r.coeffs.size
    · simp_all
    · rw [coeffs_get_outside _ _ (by omega)]
      simp_all
  · rw [if_neg h]
    split_ifs with hh
    · exfalso
      apply h
      tauto
    · rfl

structure RunContributionInput (own stretch : Nat) (F : Type) where
  oracle : F
  part : F
  index : F
  run : RunCells own stretch F
deriving ProvableStruct

def runContributionSmall {own stretch : Nat}
    (i : RunContributionInput own stretch (F P)) : Prop :=
  runPlacementSmall ⟨i.index, i.run.first, i.run.step⟩ ∧
    i.run.count.val < 2 ^ 32 ∧ i.run.start.val < 2 ^ 32

def runContributionMain (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P)
    (i : Var (RunContributionInput own stretch) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let placement ← runPlacement ⟨i.index, i.run.first, i.run.step⟩
  let coefficient ← coeffsGet own stretch ho hs
    ⟨placement.offset, i.run.isStretch, i.run.start, i.run.count,
      i.run.ownCount, i.run.stretchCount, i.run.ownData, i.run.stretchData⟩
  let sameOracle ← Gadgets.IsZeroField.circuit (i.run.oracle - i.oracle)
  let runMask ← Gadgets.IsZeroField.circuit (i.run.part - 1)
  let queryMask ← Gadgets.IsZeroField.circuit (i.part - 1)
  let samePart ← Gadgets.IsZeroField.circuit (runMask - queryMask)
  let route <== sameOracle * samePart * placement.enabled
  witnessEq (scaleExpr route coefficient)

instance runContributionElaborated (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    ElaboratedCircuit (F P) (RunContributionInput own stretch) Ext
      (runContributionMain own stretch ho hs) := by
  elaborate_circuit

def runContributionSpec {own stretch : Nat}
    (i : RunContributionInput own stretch (F P)) (o : Ext (F P)) : Prop :=
  element o = runValue (runAbs i.run) i.oracle.val (part i.part) i.index.val

theorem runContribution_value {own stretch : Nat}
    (i : RunContributionInput own stretch (F P))
    (placement : RunPlacementOutput (F P)) (c o : Ext (F P))
    (hp : runPlacementSpec ⟨i.index, i.run.first, i.run.step⟩ placement)
    (hc : element c = (runAbs i.run).coeffs.get placement.offset.val)
    (hv : toE o =
      if i.run.oracle = i.oracle ∧ part i.run.part = part i.part ∧ placement.enabled = 1 then
        toE c else 0) : runContributionSpec i o := by
  change enc (toE c) = _ at hc
  unfold runContributionSpec
  rw [runValue_without_size]
  change enc (toE o) = _
  rw [hv]
  have horacle := val_eq_iff i.run.oracle i.oracle
  by_cases hp' : i.run.first.val ≤ i.index.val ∧ 0 < i.run.step.val ∧
      (i.index.val - i.run.first.val) % i.run.step.val = 0
  · have hen : placement.enabled = 1 := by simpa only [hp', if_true] using hp.2.1
    have hq := hp.2.2.1 hen
    by_cases ho : i.run.oracle = i.oracle <;>
      by_cases hpart : part i.run.part = part i.part <;>
      simp_all [runAbs, enc_zero, ← hc]
  · have hen : placement.enabled = 0 := by simpa only [hp', if_false] using hp.2.1
    have hnot : ¬((runAbs i.run).oracle = i.oracle.val ∧
        (runAbs i.run).part = part i.part ∧ (runAbs i.run).first ≤ i.index.val ∧
        0 < (runAbs i.run).step ∧
        (i.index.val - (runAbs i.run).first) % (runAbs i.run).step = 0) := by
      intro h
      exact hp' ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    simp [hen, hnot, enc_zero]

theorem runContribution_soundness (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (runContributionMain own stretch ho hs)
      (fun _ _ => True) (fun i o _ => runContributionSpec i o) := by
  circuit_proof_start [runContributionMain, runPlacement, coeffsGet,
    Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hp, hc, horacle, hrunMask, hqueryMask, hpart, hroute, h0, h1, h2⟩ := h_holds
  apply runContribution_value _ _ _ _ hp hc.2
  simp only [scaleExpr, ext_eval] at h0 h1 h2
  simp only [circuit_norm] at h0 h1 h2
  simp only [sub_eq_zero] at horacle hrunMask hqueryMask hpart
  rw [hrunMask, hqueryMask] at hpart
  rw [horacle, hpart] at hroute
  have hen := hp.2.1
  dsimp only at hen
  rw [hen] at hroute
  rw [hroute] at h0 h1 h2
  by_cases he : input_run_oracle = input_oracle <;>
    by_cases hr : input_run_part = 1 <;>
    by_cases hq : input_part = 1 <;>
    by_cases hplace : input_run_first.val ≤ input_index.val ∧
        0 < input_run_step.val ∧
        (input_index.val - input_run_first.val) % input_run_step.val = 0 <;>
    apply Code.Cubic.ext <;>
    simp_all [he, hr, hq, hplace, scaleExpr, toE, part, circuit_norm, explicit_provable_type]

theorem runContribution_completeness (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit.Completeness (F P) (runContributionMain own stretch ho hs)
      (fun i _ _ => runContributionSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [runContributionMain, runPlacement, coeffsGet,
    Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hp, hc, hs⟩ := h_assumptions
  obtain ⟨hplace, hcoeff, horacle, hrunMask, hqueryMask, hpart, hroute, hout⟩ := h_env
  have hplace' := hplace hp
  have hoffset := hplace'.2.2.2
  simp_all [runContributionSmall, coeffsSmall]

def runContribution (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit (F P) (RunContributionInput own stretch) Ext where
  main := runContributionMain own stretch ho hs
  Assumptions _ _ := True
  Spec i o _ := runContributionSpec i o
  ProverAssumptions i _ _ := runContributionSmall i
  soundness := runContribution_soundness own stretch ho hs
  completeness := runContribution_completeness own stretch ho hs

end FlashVerify.Lane.Prox.Record
