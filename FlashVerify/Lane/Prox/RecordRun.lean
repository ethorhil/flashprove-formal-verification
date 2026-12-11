import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordNat

/-!
# Coefficient-vector reads for runs

The tag, index, slice offset, lengths, and data are all cells. Only the
container capacities are layout parameters. This computes Coeffs.get; the run
placement/divisibility test and the surrounding row fold are separate work.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure CoeffsInput (own stretch : Nat) (F : Type) where
  index : F
  isStretch : F
  start : F
  count : F
  ownCount : F
  stretchCount : F
  ownData : Vector (Ext F) own
  stretchData : Vector F stretch
deriving ProvableStruct

def coeffsAbs {own stretch : Nat} (i : CoeffsInput own stretch (F P)) : OnBytes.Coeffs :=
  if i.isStretch = 1 then
    .stretch ((i.stretchData.toList.take i.stretchCount.val).toArray.map OnBytes.Slice.ofF)
      i.start.val i.count.val
  else .own ((i.ownData.toList.take i.ownCount.val).toArray.map element)

def runCoeffsInput {own stretch : Nat} (index : F P) (r : RunCells own stretch (F P)) :
    CoeffsInput own stretch (F P) :=
  ⟨index, r.isStretch, r.start, r.count, r.ownCount, r.stretchCount, r.ownData, r.stretchData⟩

theorem runCoeffsInput_abs {own stretch : Nat} (index : F P) (r : RunCells own stretch (F P)) :
    coeffsAbs (runCoeffsInput index r) = (runAbs r).coeffs := rfl

def baseExt {F : Type} [Zero F] (x : F) : Ext F := ⟨x, 0, 0⟩

theorem baseExt_element (x : F P) :
    element (baseExt x) = OnBytes.ofF (OnBytes.Slice.ofF x) := rfl

theorem baseExt_eval {n : Nat} (env : Environment (F P))
    (data : Vector (Expression (F P)) n) :
    eval env (data.map baseExt) = (data.map (Expression.eval env)).map baseExt := by
  rw [eval_vector]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_map]
  change eval env (⟨data[k], 0, 0⟩ : Ext (Expression (F P))) =
    (⟨Expression.eval env data[k], 0, 0⟩ : Ext (F P))
  rw [ProvableStruct.eval_eq_eval, ext_eval]
  rfl

theorem baseExt_prefix {n : Nat} (data : Vector (F P) n) (count : Nat) (j : Nat) :
    (((data.map baseExt).toList.take count).toArray.map element).getD j OnBytes.zeroE =
      OnBytes.ofF (((data.toList.take count).toArray.map OnBytes.Slice.ofF).getD j 0) := by
  by_cases hj : j < min count n
  · simp [Array.getD, List.getElem?_take, hj, show j < n by omega,
      show j < count by omega, baseExt_element]
  · simp [Array.getD, List.getElem?_take, hj, baseExt_element]
    by_cases hn : j < n <;> by_cases hc : j < count <;> simp_all
    all_goals rfl

def coeffsSmall {own stretch : Nat} (i : CoeffsInput own stretch (F P)) : Prop :=
  i.index.val < 2 ^ 32 ∧ i.count.val < 2 ^ 32 ∧ i.start.val < 2 ^ 32

def coeffsGetMain (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P)
    (i : Var (CoeffsInput own stretch) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let take ← natLT ⟨i.index, i.count⟩
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.start
  let ownValue ← prefixRead own ho ⟨i.ownCount, i.index, i.ownData⟩
  let stretchValue ← prefixRead stretch hs
    ⟨i.stretchCount, i.start + i.index, i.stretchData.map baseExt⟩
  let tag ← Gadgets.IsZeroField.circuit (i.isStretch - 1)
  witnessEq ⟨tag * take * stretchValue.c0 + (1 - tag) * ownValue.c0,
    tag * take * stretchValue.c1 + (1 - tag) * ownValue.c1,
    tag * take * stretchValue.c2 + (1 - tag) * ownValue.c2⟩

instance coeffsGetElaborated (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    ElaboratedCircuit (F P) (CoeffsInput own stretch) Ext (coeffsGetMain own stretch ho hs) := by
  elaborate_circuit

def coeffsGetSpec {own stretch : Nat} (i : CoeffsInput own stretch (F P))
    (o : Ext (F P)) : Prop :=
  coeffsSmall i ∧ element o = (coeffsAbs i).get i.index.val

theorem small_add_val (a b : F P) (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) :
    (a + b).val = a.val + b.val := by
  rw [ZMod.val_add, Nat.mod_eq_of_lt (show a.val + b.val < P by
    have := record_pow_lt 33 (by omega)
    omega)]

/-- Value-level composition of the two independently computed vector reads. -/
theorem coeffsGet_value {own stretch : Nat} (i : CoeffsInput own stretch (F P))
    (a b o : Ext (F P)) (hsmall : coeffsSmall i)
    (ha : prefixReadSpec ⟨i.ownCount, i.index, i.ownData⟩ a)
    (hb : prefixReadSpec ⟨i.stretchCount, i.start + i.index, i.stretchData.map baseExt⟩ b)
    (hout : toE o = if i.isStretch = 1 then
      (if i.index.val < i.count.val then toE b else 0) else toE a) :
    element o = (coeffsAbs i).get i.index.val := by
  change enc (toE o) = _
  rw [hout]
  by_cases ht : i.isStretch = 1
  · simp only [ht, if_true, coeffsAbs, OnBytes.Coeffs.get]
    by_cases hc : i.index.val < i.count.val
    · simp only [hc, if_true]
      change element b = _
      rw [hb, baseExt_prefix, small_add_val _ _ hsmall.2.2 hsmall.1]
    · simp [hc, enc_zero]
  · simpa only [ht, if_false, coeffsAbs, OnBytes.Coeffs.get] using ha

theorem coeffsGet_soundness (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit.Soundness (Input := CoeffsInput own stretch) (Output := Ext) (F P)
      (coeffsGetMain own stretch ho hs) (fun _ _ => True)
      (fun i o _ => coeffsGetSpec i o) := by
  circuit_proof_start [coeffsGetMain, natLT, Gadgets.ToBits.rangeCheck,
    prefixRead, Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hi, htag, hstart, hcount, hown, hstretch, hownData, hstretchData⟩ := h_input
  obtain ⟨hlt, hstartBound, hownRead, hstretchRead, htagValue, h0, h1, h2⟩ := h_holds
  let input : CoeffsInput own stretch (F P) :=
    ⟨input_index, input_isStretch, input_start, input_count,
      input_ownCount, input_stretchCount, input_ownData, input_stretchData⟩
  have hsmall : coeffsSmall input := ⟨hlt.1.1, hlt.1.2, hstartBound⟩
  refine ⟨hsmall, ?_⟩
  apply coeffsGet_value input _ _ _ hsmall hownRead
  · simpa only [input, baseExt_eval, hstretchData] using hstretchRead
  · simp only [sub_eq_zero] at htagValue
    rw [htagValue, hlt.2] at h0 h1 h2
    by_cases ht : input_isStretch = 1 <;>
      by_cases hc : input_index.val < input_count.val <;>
      apply Code.Cubic.ext <;> simp_all [input, toE, circuit_norm, explicit_provable_type]
    all_goals split_ifs <;> first | omega | rfl

theorem coeffsGet_completeness (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit.Completeness (Input := CoeffsInput own stretch) (Output := Ext) (F P)
      (coeffsGetMain own stretch ho hs) (fun i _ _ => coeffsSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [coeffsGetMain, natLT, Gadgets.ToBits.rangeCheck,
    prefixRead, Gadgets.IsZeroField.circuit, witnessEq]
  obtain ⟨hi, hc, hs⟩ := h_assumptions
  simp_all [natSmall, Nat.add_comm]

def coeffsGet (own stretch : Nat) (ho : own ≤ P) (hs : stretch ≤ P) :
    GeneralFormalCircuit (F P) (CoeffsInput own stretch) Ext where
  main := coeffsGetMain own stretch ho hs
  Assumptions _ _ := True
  Spec i o _ := coeffsGetSpec i o
  ProverAssumptions i _ _ := coeffsSmall i
  soundness := coeffsGet_soundness own stretch ho hs
  completeness := coeffsGet_completeness own stretch ho hs

end FlashVerify.Lane.Prox.Record
