import FlashVerify.Lane.Prox.RecordTensorOrder

/-! Run shape arithmetic. The endpoint is proved in natural arithmetic
before its field encoding is used by placement checks. In particular a
wrapped product cannot make an out-of-range run pass. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure RunBoundsInput (F : Type) where
  enabled : F
  isStretch : F
  start : F
  count : F
  ownCount : F
  stretchCount : F
  first : F
  step : F
deriving ProvableStruct

def runSizeValue (own : Nat) (i : RunBoundsInput (F P)) : Nat :=
  if i.isStretch = 1 then i.count.val else min i.ownCount.val own

def runBoundsSpec (own stretch : Nat) (i : RunBoundsInput (F P)) (last : F P) : Prop :=
  i.enabled = 1 →
    (i.isStretch = 1 → i.start.val + i.count.val ≤ min i.stretchCount.val stretch) ∧
    0 < runSizeValue own i ∧ 1 ≤ i.step.val ∧
    last.val = i.first.val + i.step.val * (runSizeValue own i - 1)

def runBoundsMain (own stretch : Nat) (ho : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1)
    (i : Var RunBoundsInput (F P)) : Circuit (F P) (Expression (F P)) := do
  let no ← prefixCount own (by have := record_pow_lt 32 (by omega); omega) i.ownCount
  let ns ← prefixCount stretch (by have := record_pow_lt 32 (by omega); omega) i.stretchCount
  let tag ← Gadgets.IsZeroField.circuit (i.isStretch - 1)
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.start
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.count
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.first
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.step
  let inside ← natLT ⟨i.start + i.count, ns + 1⟩
  i.enabled * tag * (1 - inside) === 0
  let size <== (1 - tag) * no + tag * i.count
  let empty ← Gadgets.IsZeroField.circuit size
  i.enabled * empty === 0
  let zeroStep ← Gadgets.IsZeroField.circuit i.step
  i.enabled * zeroStep === 0
  let last <== i.first + i.step * (size - (1 - empty))
  return last

instance runBoundsElaborated (own stretch : Nat) (ho : own < 2 ^ 32)
    (hs : stretch < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) RunBoundsInput field (runBoundsMain own stretch ho hs) := by
  elaborate_circuit

theorem run_endpoint_bound (first step size : Nat)
    (hf : first < 2 ^ 32) (hs : step < 2 ^ 32) (hn : size < 2 ^ 32) :
    first + step * (size - 1) < P := by
  have hmul : step * (size - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 2) := by
    apply Nat.mul_le_mul <;> omega
  have hP : P = 18446744069414584321 := Code.pGold_eq
  omega

theorem runBounds_value (own stretch : Nat) (ho : own < 2 ^ 32)
    (hs : stretch < 2 ^ 32 - 1) (i : RunBoundsInput (F P))
    (no ns tag inside size empty zeroStep last : F P)
    (hno : no = ((min i.ownCount.val own : Nat) : F P))
    (hns : ns = ((min i.stretchCount.val stretch : Nat) : F P))
    (ht : tag = if i.isStretch = 1 then 1 else 0)
    (hstart : i.start.val < 2 ^ 32) (hcount : i.count.val < 2 ^ 32)
    (hfirst : i.first.val < 2 ^ 32) (hstep : i.step.val < 2 ^ 32)
    (hin : natLTSpec ⟨i.start + i.count, ns + 1⟩ inside)
    (hing : i.enabled * tag * (1 - inside) = 0)
    (hsize : size = (1 - tag) * no + tag * i.count)
    (he : empty = if size = 0 then 1 else 0) (heg : i.enabled * empty = 0)
    (hz : zeroStep = if i.step = 0 then 1 else 0) (hzg : i.enabled * zeroStep = 0)
    (hl : last = i.first + i.step * (size - (1 - empty))) : runBoundsSpec own stretch i last := by
  have hP := record_pow_lt 33 (by omega)
  have hsizeval : size.val = runSizeValue own i := by
    by_cases ht' : i.isStretch = 1
    · simp [hsize, ht, ht', runSizeValue]
    · have hn : min i.ownCount.val own < P := by omega
      simp [hsize, ht, ht', runSizeValue, hno, ZMod.val_natCast_of_lt hn]
  have hsize32 : size.val < 2 ^ 32 := by
    rw [hsizeval]
    unfold runSizeValue
    split_ifs <;> omega
  intro hen
  have he0 : empty = 0 := by simpa [hen] using heg
  have hz0 : zeroStep = 0 := by simpa [hen] using hzg
  have hszne : size ≠ 0 := by intro h; simp [h, he0] at he
  have hstepne : i.step ≠ 0 := by intro h; simp [h, hz0] at hz
  have hszpos : 0 < size.val :=
    Nat.pos_of_ne_zero (fun h => hszne (ZMod.val_injective P (by simpa using h)))
  have hsteppos : 0 < i.step.val :=
    Nat.pos_of_ne_zero (fun h => hstepne (ZMod.val_injective P (by simpa using h)))
  refine ⟨?_, by omega, by omega, ?_⟩
  · intro htag
    have hi : inside = 1 := by
      have h := hing
      simp only [hen, ht, htag, if_true, one_mul] at h
      linear_combination -h
    have hlt := compare_flag _ _ _ hin.2 hi
    have hnsP : min i.stretchCount.val stretch + 1 < P := by omega
    have hnsv : (ns + 1).val = min i.stretchCount.val stretch + 1 := by
      rw [hns, ← Nat.cast_one (R := F P), ← Nat.cast_add, ZMod.val_natCast_of_lt hnsP]
    rw [small_add_val _ _ hstart hcount, hnsv] at hlt
    omega
  · have hn : i.first.val + i.step.val * (size.val - 1) < P :=
      run_endpoint_bound _ _ _ hfirst hstep hsize32
    have hs1 : size - (1 : F P) = ((size.val - 1 : Nat) : F P) := by
      rw [Nat.cast_sub (by omega : 1 ≤ size.val), Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hl, he0, sub_zero, hs1]
    have heq : i.first + i.step * ((size.val - 1 : Nat) : F P) =
        ((i.first.val + i.step.val * (size.val - 1) : Nat) : F P) := by simp
    rw [heq, ZMod.val_natCast_of_lt hn, hsizeval]

theorem runBounds_soundness (own stretch : Nat) (ho : own < 2 ^ 32)
    (hs : stretch < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := RunBoundsInput) (Output := field) (F P)
      (runBoundsMain own stretch ho hs) (fun _ _ => True)
      (fun i o _ => runBoundsSpec own stretch i o) := by
  circuit_proof_start [runBoundsMain, prefixCount, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, natLT]
  obtain ⟨hno, hns, ht, hstart, hcount, hfirst, hstep, hin, hing, hsize, he, heg, hz, hzg, hl⟩ := h_holds
  simp only [sub_eq_zero] at ht
  exact runBounds_value own stretch ho hs
    (⟨input_enabled, input_isStretch, input_start, input_count, input_ownCount,
      input_stretchCount, input_first, input_step⟩ : RunBoundsInput (F P))
    _ _ _ _ _ _ _ _ hno hns ht hstart hcount hfirst hstep hin hing hsize he heg hz hzg hl

def runBoundsHonest (own stretch : Nat) (i : RunBoundsInput (F P)) : Prop :=
  IsBool i.enabled ∧ i.start.val < 2 ^ 32 ∧ i.count.val < 2 ^ 32 ∧
  i.first.val < 2 ^ 32 ∧ i.step.val < 2 ^ 32 ∧ i.start.val + i.count.val < 2 ^ 32 ∧
  (i.enabled = 1 →
    (i.isStretch = 1 → i.start.val + i.count.val ≤ min i.stretchCount.val stretch) ∧
    0 < runSizeValue own i ∧ 1 ≤ i.step.val)

theorem runBounds_complete_value (own stretch : Nat) (ho : own < 2 ^ 32)
    (hs : stretch < 2 ^ 32 - 1) (i : RunBoundsInput (F P))
    (no ns tag inside size empty zeroStep : F P)
    (ha : runBoundsHonest own stretch i)
    (hno : no = ((min i.ownCount.val own : Nat) : F P))
    (hns : ns = ((min i.stretchCount.val stretch : Nat) : F P))
    (ht : tag = if i.isStretch = 1 then 1 else 0)
    (hin : natSmall ⟨i.start + i.count, ns + 1⟩ →
      natLTSpec ⟨i.start + i.count, ns + 1⟩ inside)
    (hsize : size = (1 - tag) * no + tag * i.count)
    (he : empty = if size = 0 then 1 else 0)
    (hz : zeroStep = if i.step = 0 then 1 else 0) :
    i.start.val < 2 ^ 32 ∧ i.count.val < 2 ^ 32 ∧
    i.first.val < 2 ^ 32 ∧ i.step.val < 2 ^ 32 ∧
    natSmall ⟨i.start + i.count, ns + 1⟩ ∧
    i.enabled * tag * (1 - inside) = 0 ∧ i.enabled * empty = 0 ∧ i.enabled * zeroStep = 0 := by
  obtain ⟨hen, hstart, hcount, hfirst, hstep, hsum, hactive⟩ := ha
  have hP := record_pow_lt 33 (by omega)
  have hnsP : min i.stretchCount.val stretch + 1 < P := by omega
  have hnsv : (ns + 1).val = min i.stretchCount.val stretch + 1 := by
    rw [hns, ← Nat.cast_one (R := F P), ← Nat.cast_add, ZMod.val_natCast_of_lt hnsP]
  have hsmall : natSmall ⟨i.start + i.count, ns + 1⟩ := by
    exact ⟨by simpa only [small_add_val _ _ hstart hcount] using hsum, by rw [hnsv]; omega⟩
  have hsizeval : size.val = runSizeValue own i := by
    by_cases ht' : i.isStretch = 1
    · simp [hsize, ht, ht', runSizeValue]
    · have hn : min i.ownCount.val own < P := by omega
      simp [hsize, ht, ht', runSizeValue, hno, ZMod.val_natCast_of_lt hn]
  refine ⟨hstart, hcount, hfirst, hstep, hsmall, ?_, ?_, ?_⟩
  all_goals
    rcases hen with hzero | hone
    · simp [hzero]
    · obtain ⟨hinside, hpos, hstepPos⟩ := hactive hone
      solve
      | by_cases htag : i.isStretch = 1
        · have hlt : (i.start + i.count).val < (ns + 1).val := by
            rw [small_add_val _ _ hstart hcount, hnsv]
            exact Nat.lt_succ_of_le (hinside htag)
          have hflag := (hin hsmall).2
          simp only [hone, ht, htag, if_true, one_mul, hflag, if_pos hlt, sub_self]
        · simp [ht, htag]
      | have hne : size ≠ 0 := by
          intro hz
          have hv := congrArg ZMod.val hz
          rw [hsizeval, ZMod.val_zero] at hv
          omega
        simp [he, hne]
      | have hne : i.step ≠ 0 := by
          intro hz
          rw [hz, ZMod.val_zero] at hstepPos
          omega
        simp [hz, hne]

theorem runBounds_completeness (own stretch : Nat) (ho : own < 2 ^ 32)
    (hs : stretch < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := RunBoundsInput) (Output := field) (F P)
      (runBoundsMain own stretch ho hs) (fun i _ _ => runBoundsHonest own stretch i) (fun _ _ _ => True) := by
  circuit_proof_start [runBoundsMain, prefixCount, Gadgets.IsZeroField.circuit,
    Gadgets.ToBits.rangeCheck, natLT]
  obtain ⟨hno, hns, ht, hin, hsize, he, hz, hl⟩ := h_env
  simp only [sub_eq_zero] at ht
  have h := runBounds_complete_value own stretch ho hs
    (⟨input_enabled, input_isStretch, input_start, input_count, input_ownCount,
      input_stretchCount, input_first, input_step⟩ : RunBoundsInput (F P))
    _ _ _ _ _ _ _ h_assumptions hno hns ht hin hsize he hz
  obtain ⟨hstart, hcount, hfirst, hstep, hsmall, hing, heg, hzg⟩ := h
  exact ⟨hstart, hcount, hfirst, hstep, hsmall, hing, hsize, heg, hzg, hl⟩

def runBounds (own stretch : Nat) (ho : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) RunBoundsInput field where
  main := runBoundsMain own stretch ho hs
  Spec i o _ := runBoundsSpec own stretch i o
  ProverAssumptions i _ _ := runBoundsHonest own stretch i
  soundness := runBounds_soundness own stretch ho hs
  completeness := runBounds_completeness own stretch ho hs

def runBoundsView {own stretch : Nat} {F : Type} (en : F) (r : RunCells own stretch F) :
    RunBoundsInput F := ⟨en, r.isStretch, r.start, r.count, r.ownCount, r.stretchCount, r.first, r.step⟩

theorem runBounds_upstream {own stretch : Nat} (en : F P) (r : RunCells own stretch (F P))
    (last : F P) (h : runBoundsSpec own stretch (runBoundsView en r) last) (he : en = 1) :
    Own.coeffsInside (runAbs r).coeffs = true ∧ 0 < (runAbs r).coeffs.size ∧
      1 ≤ (runAbs r).step ∧ last.val = (runAbs r).first + (runAbs r).step * ((runAbs r).coeffs.size - 1) := by
  obtain ⟨hin, hsize, hstep, hlast⟩ := h he
  have hins : (if r.isStretch = 1 then r.start.val + r.count.val ≤ min r.stretchCount.val stretch else True) := by
    by_cases hc : r.isStretch = 1
    · simpa only [if_pos hc] using hin hc
    · simp only [if_neg hc]
  by_cases ht : r.isStretch = 1 <;>
    simpa [runBoundsView, runSizeValue, runAbs, ht, Own.coeffsInside, OnBytes.Coeffs.size] using
      And.intro hins (And.intro hsize (And.intro hstep hlast))

end FlashVerify.Lane.Prox.Record
