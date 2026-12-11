import FlashVerify.Lane.Prox.RecordDivMod
import FlashVerify.Lane.Prox.RecordRun

/-!
# Run placement from cells

Division is totalised at a zero step by using divisor one and suppressing the
contribution. Indices below `first` use dividend zero and are suppressed too.
No run-coefficient evaluation is supplied by the caller. The 32-bit metadata
bounds are enforced constraints, and completeness is stated on that domain.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure RunPlacementInput (F : Type) where
  index : F
  first : F
  step : F
deriving ProvableStruct

structure RunPlacementOutput (F : Type) where
  enabled : F
  offset : F
deriving ProvableStruct

def runPlacementSmall (i : RunPlacementInput (F P)) : Prop :=
  i.index.val < 2 ^ 32 ∧ i.first.val < 2 ^ 32 ∧ i.step.val < 2 ^ 32

def runPlacementMain (i : Var RunPlacementInput (F P)) :
    Circuit (F P) (Var RunPlacementOutput (F P)) := do
  let below ← natLT ⟨i.index, i.first⟩
  let zeroStep ← Gadgets.IsZeroField.circuit i.step
  let dividend <== (1 - below) * (i.index - i.first)
  let divisor <== i.step + zeroStep
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.step
  let qr ← natDiv ⟨dividend, divisor⟩
  let aligned ← Gadgets.IsZeroField.circuit qr.r
  let enabled <== (1 - below) * (1 - zeroStep) * aligned
  return ⟨enabled, qr.q⟩

instance runPlacementElaborated :
    ElaboratedCircuit (F P) RunPlacementInput RunPlacementOutput runPlacementMain := by
  elaborate_circuit

def runPlacementSpec (i : RunPlacementInput (F P)) (o : RunPlacementOutput (F P)) : Prop :=
  runPlacementSmall i ∧
  (o.enabled = if i.first.val ≤ i.index.val ∧ 0 < i.step.val ∧
      (i.index.val - i.first.val) % i.step.val = 0 then 1 else 0) ∧
  (o.enabled = 1 → o.offset.val = (i.index.val - i.first.val) / i.step.val) ∧
  o.offset.val < 2 ^ 32

theorem field_sub_val (a b : F P) (h : b.val ≤ a.val) :
    (a - b).val = a.val - b.val := by
  have he : a - b = ((a.val - b.val : Nat) : F P) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [he, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) a.val_lt)]

theorem runPlacement_value (i : RunPlacementInput (F P))
    (below zs dividend divisor : F P) (qr : NatDivOutput (F P))
    (hb : natLTSpec ⟨i.index, i.first⟩ below)
    (hz : zs = if i.step = 0 then 1 else 0)
    (ha : dividend = (1 - below) * (i.index - i.first))
    (hd : divisor = i.step + zs) (hs : i.step.val < 2 ^ 32)
    (hq : natDivSpec ⟨dividend, divisor⟩ qr) :
    runPlacementSpec i
      ⟨(1 - below) * (1 - zs) * (if qr.r = 0 then 1 else 0), qr.q⟩ := by
  have hq32 : qr.q.val < 2 ^ 32 := by
    rw [hq.2.1]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hq.1.1
  refine ⟨⟨hb.1.1, hb.1.2, hs⟩, ?_, ?_, hq32⟩
  all_goals
    by_cases hbelow : i.index.val < i.first.val
    · have hb1 : below = 1 := by simpa only [hbelow, if_true] using hb.2
      rw [hb1]
      simp [Nat.not_le_of_lt hbelow]
    · have hb0 : below = 0 := by simpa only [hbelow, if_false] using hb.2
      rw [hb0]
      by_cases hstep : i.step = 0
      · simp_all
      · have hs0 : 0 < i.step.val := by
          have : i.step.val ≠ 0 := by
            intro h
            apply hstep
            exact (val_eq_iff i.step 0).1 (by simpa using h)
          omega
        have hdividend : dividend.val = i.index.val - i.first.val := by
          rw [ha, hb.2, if_neg hbelow, sub_zero, one_mul]
          exact field_sub_val _ _ (by omega)
        have hdivisor : divisor = i.step := by simp [hd, hz, hstep]
        have hrem : qr.r = 0 ↔ (i.index.val - i.first.val) % i.step.val = 0 := by
          rw [← val_eq_iff, ZMod.val_zero, hq.2.2, hdividend, hdivisor]
        have hquot := hq.2.1
        simp_all [show i.first.val ≤ i.index.val by omega]

theorem runPlacement_soundness :
    GeneralFormalCircuit.Soundness (F P) runPlacementMain (fun _ _ => True)
      (fun i o _ => runPlacementSpec i o) := by
  circuit_proof_start [runPlacementMain, natLT, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, natDiv]
  obtain ⟨hi, hf, hs⟩ := h_input
  obtain ⟨hb, hz, ha, hd, hs32, hqr, hr, hen⟩ := h_holds
  have hv := runPlacement_value
    (⟨input_index, input_first, input_step⟩ : RunPlacementInput (F P))
    _ _ _ _ _ hb hz ha hd hs32 hqr
  simpa only [hr, hen] using hv

theorem runPlacement_completeness :
    GeneralFormalCircuit.Completeness (F P) runPlacementMain
      (fun i _ _ => runPlacementSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [runPlacementMain, natLT, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, natDiv]
  obtain ⟨hi, hf, hs⟩ := h_input
  change input_index.val < 2 ^ 32 ∧ input_first.val < 2 ^ 32 ∧
    input_step.val < 2 ^ 32 at h_assumptions
  obtain ⟨hindex, hfirst, hstep⟩ := h_assumptions
  obtain ⟨hb, hz, ha, hd, hqr, hr, hen⟩ := h_env
  have hb' := (hb ⟨hindex, hfirst⟩).2
  have hdividend : ((1 - (if input_index.val < input_first.val then (1 : F P) else 0)) *
      (input_index - input_first)).val < 2 ^ 32 := by
    split_ifs with h
    · simp
    · rw [sub_zero, one_mul, field_sub_val _ _ (by omega)]
      omega
  have hdivisor : 0 < (input_step + (if input_step = 0 then (1 : F P) else 0)).val ∧
      (input_step + (if input_step = 0 then (1 : F P) else 0)).val < 2 ^ 32 := by
    by_cases hs0 : input_step = 0
    · norm_num [hs0, ZMod.val_one_eq_one_mod, P, Code.pGold_eq]
    · simp only [hs0, if_false, add_zero]
      refine ⟨?_, hstep⟩
      have : input_step.val ≠ 0 := by
        intro h
        exact hs0 ((val_eq_iff input_step 0).1 (by simpa using h))
      omega
  simp_all [natSmall, natDivSmall]

def runPlacement : GeneralFormalCircuit (F P) RunPlacementInput RunPlacementOutput where
  main := runPlacementMain
  Assumptions _ _ := True
  Spec i o _ := runPlacementSpec i o
  ProverAssumptions i _ _ := runPlacementSmall i
  soundness := runPlacement_soundness
  completeness := runPlacement_completeness

end FlashVerify.Lane.Prox.Record
