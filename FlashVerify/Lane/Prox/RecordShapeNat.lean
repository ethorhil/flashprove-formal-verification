import FlashVerify.Lane.Prox.RecordNat
import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordDense
import FlashVerify.Lane.Prox.RecordRow

/-! Numeric metadata used in row shape checks. No logarithm or shape value
is supplied by the caller: ceilLog2 is a sum of 32 computed comparisons. -/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem ceilLog2_threshold (n k : Nat) :
    k < OnBytes.ceilLog2 n ↔ 2 ^ k < n := by
  by_cases hn : n ≤ 1
  · have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [OnBytes.ceilLog2, if_pos hn]
    omega
  · rw [OnBytes.ceilLog2, if_neg hn, Nat.lt_add_one_iff,
      Nat.le_log2 (by omega : n - 1 ≠ 0)]
    omega

theorem ceilLog2_bound (n : Nat) (hn : n < 2 ^ 32) : OnBytes.ceilLog2 n ≤ 32 := by
  by_cases h : n ≤ 1
  · simp [OnBytes.ceilLog2, h]
  · have hl : (n - 1).log2 < 32 := (Nat.log2_lt (by omega : n - 1 ≠ 0)).2 (by omega)
    simp only [OnBytes.ceilLog2, if_neg h]
    omega

theorem threshold_sum (count cap : Nat) :
    ((List.range cap).map fun k => if k < count then 1 else 0).sum = min count cap := by
  induction cap with
  | zero => simp
  | succ cap ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split_ifs <;> omega

theorem ceilLog2_sum (n : Nat) (hn : n < 2 ^ 32) :
    ((List.range 32).map fun k => if 2 ^ k < n then 1 else 0).sum =
      OnBytes.ceilLog2 n := by
  simp_rw [← ceilLog2_threshold]
  rw [threshold_sum, Nat.min_eq_left (ceilLog2_bound n hn)]

def logThresholds : Vector (Expression (F P)) 32 :=
  Vector.ofFn fun k => Expression.const ((2 ^ k.val : Nat) : F P)

def ceilLog2Main (i : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i
  let flags ← Circuit.map logThresholds fun v => natLT ⟨v, i⟩
  let result <== cellSum flags.toList
  return result

instance ceilLog2Elaborated : ElaboratedCircuit (F P) field field ceilLog2Main := by
  elaborate_circuit

theorem ceilLog2_flags_value (env : Environment (F P))
    (flags : Vector (Expression (F P)) 32) (i : F P) (hi : i.val < 2 ^ 32)
    (hf : ∀ k : Fin 32, env flags[k] = if 2 ^ k.val < i.val then 1 else 0) :
    env (cellSum flags.toList) = (OnBytes.ceilLog2 i.val : F P) := by
  rw [cellSum_eval, ← ceilLog2_sum i.val hi, cast_nat_list_sum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkn : k < 32 := by simpa using hk
    simpa using hf ⟨k, hkn⟩

theorem ceilLog2_soundness :
    GeneralFormalCircuit.Soundness (Input := field) (Output := field) (F P) ceilLog2Main
      (fun _ _ => True) (fun i o _ => i.val < 2 ^ 32 ∧ o = (OnBytes.ceilLog2 i.val : F P)) := by
  circuit_proof_start [ceilLog2Main, Gadgets.ToBits.rangeCheck, natLT]
  obtain ⟨hi, hf, ho⟩ := h_holds
  refine ⟨hi, ho.trans (ceilLog2_flags_value env _ input hi ?_)⟩
  intro k
  have h := (hf k).2
  have hk : 2 ^ k.val < P := record_pow_lt k.val (by omega)
  simpa only [logThresholds, Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm,
    Vector.getElem_mapIdx, ZMod.val_natCast_of_lt hk] using h

theorem ceilLog2_completeness :
    GeneralFormalCircuit.Completeness (Input := field) (Output := field) (F P) ceilLog2Main
      (fun i _ _ => i.val < 2 ^ 32) (fun _ _ _ => True) := by
  circuit_proof_start [ceilLog2Main, Gadgets.ToBits.rangeCheck, natLT]
  refine ⟨h_assumptions, ?_⟩
  refine ⟨?_, ?_⟩
  · intro k
    have hk32 : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) k.isLt
    have hkP : 2 ^ k.val < P := record_pow_lt k.val (by omega)
    simpa only [natSmall, logThresholds, Vector.getElem_ofFn, Fin.getElem_fin,
      circuit_norm, ZMod.val_natCast_of_lt hkP] using And.intro hk32 h_assumptions
  · simpa only [Nat.add_comm] using h_env.2

def ceilLog2Circuit : GeneralFormalCircuit (F P) field field where
  main := ceilLog2Main
  Assumptions _ _ := True
  Spec i o _ := i.val < 2 ^ 32 ∧ o = (OnBytes.ceilLog2 i.val : F P)
  ProverAssumptions i _ _ := i.val < 2 ^ 32
  soundness := ceilLog2_soundness
  completeness := ceilLog2_completeness

/-- `a < 2^b` without constructing `2^b` in the field, where it could wrap.
The index is checked to be 32 bits; the exponent is an unrestricted cell. -/
def variableRangeMain (i : Var NatCompare (F P)) : Circuit (F P) Unit := do
  let bits ← Gadgets.toBits 32 (record_pow_lt 32 (by omega)) i.a
  let mask ← prefixCircuit 32 (by norm_num [P, Code.pGold_eq]) i.b
  Circuit.forEach (bits.zip mask) fun v => v.1 * (1 - v.2) === 0

instance variableRangeElaborated : ElaboratedCircuit (F P) NatCompare unit variableRangeMain := by
  elaborate_circuit

theorem variableRange_value (a b : F P) (ha : a.val < 2 ^ 32)
    (hz : ∀ k : Fin 32, b.val ≤ k.val →
      (Utils.Bits.fieldToBits 32 a)[k] = 0) : a.val < 2 ^ b.val := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  by_cases hk32 : k < 32
  · have h := hz ⟨k, hk32⟩ hk
    simp only [Fin.getElem_fin] at h
    rw [Utils.Bits.getElem_fieldToBits, Nat.shiftRight_eq_div_pow] at h
    apply Bool.eq_false_iff.mpr
    intro hbad
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbad
    have hmod := of_decide_eq_true hbad
    simp [hmod] at h
  · apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))

theorem variableRange_soundness :
    GeneralFormalCircuit.Soundness (Input := NatCompare) (Output := unit)
      (F P) variableRangeMain (fun _ _ => True)
      (fun i _ _ => i.a.val < 2 ^ 32 ∧ i.a.val < 2 ^ i.b.val) := by
  circuit_proof_start [variableRangeMain, Gadgets.toBits, prefixCircuit]
  obtain ⟨ha, hb⟩ := h_input
  obtain ⟨hbits, hm, hz⟩ := h_holds
  refine ⟨hbits.1, variableRange_value input_a input_b hbits.1 ?_⟩
  intro k hk
  have h := hz k
  have hmask := hm k
  simp only [Fin.getElem_fin, Vector.getElem_zip, eval_vector, Vector.getElem_map, Vector.getElem_mapRange,
    Vector.getElem_mapIdx, circuit_norm] at h hmask
  rw [hmask, if_neg (by omega), sub_zero, mul_one] at h
  have hbit := congrArg (fun v : Vector (F P) 32 => v[k]) hbits.2
  simpa only [Vector.getElem_map, Vector.getElem_mapRange, Fin.getElem_fin,
    circuit_norm, h] using hbit.symm

theorem variableRange_completeness :
    GeneralFormalCircuit.Completeness (Input := NatCompare) (Output := unit)
      (F P) variableRangeMain
      (fun i _ _ => i.a.val < 2 ^ 32 ∧ i.a.val < 2 ^ i.b.val) (fun _ _ _ => True) := by
  circuit_proof_start [variableRangeMain, Gadgets.toBits, prefixCircuit]
  obtain ⟨ha, hb⟩ := h_input
  obtain ⟨hbound, hrange⟩ := h_assumptions
  obtain ⟨hbits, hm⟩ := h_env
  refine ⟨hbound, ?_⟩
  intro k
  have hbit := congrArg (fun v : Vector (F P) 32 => v[k]) (hbits hbound).2
  have hmask := hm k
  simp only [Fin.getElem_fin, Vector.getElem_zip, Vector.getElem_map, Vector.getElem_mapRange,
    Vector.getElem_mapIdx, circuit_norm] at hbit hmask ⊢
  rw [hbit, hmask]
  by_cases hk : k.val < input_b.val
  · simp [hk]
  · have hlt : input_a.val < 2 ^ k.val :=
      lt_of_lt_of_le hrange (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hk, Utils.Bits.getElem_fieldToBits, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hlt]

def variableRange : GeneralFormalCircuit (F P) NatCompare unit where
  main := variableRangeMain
  Assumptions _ _ := True
  Spec i _ _ := i.a.val < 2 ^ 32 ∧ i.a.val < 2 ^ i.b.val
  ProverAssumptions i _ _ := i.a.val < 2 ^ 32 ∧ i.a.val < 2 ^ i.b.val
  soundness := variableRange_soundness
  completeness := variableRange_completeness

structure ScalarReadInput (n : Nat) (F : Type) where
  count : F
  index : F
  data : Vector F n
deriving ProvableStruct

def scalarReadMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let x ← prefixRead n hn ⟨i.count, i.index, i.data.map baseExt⟩
  return x.c0

instance scalarReadElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) field (scalarReadMain n hn) := by
  elaborate_circuit

theorem scalarRead_value {n : Nat} (i : ScalarReadInput n (F P)) (x : Ext (F P))
    (h : prefixReadSpec ⟨i.count, i.index, i.data.map baseExt⟩ x) :
    x.c0 = (i.data.toList.take i.count.val).getD i.index.val 0 := by
  have he := congrArg (fun e => (decode e).c0) h
  simp only [prefixReadSpec] at h
  by_cases hi : i.index.val < min i.count.val n
  · simp [prefixReadSpec, Array.getD, List.getElem?_take, hi, show i.index.val < n by omega,
      show i.index.val < i.count.val by omega, decode, element_read, toE,
      baseExt, List.getD_eq_getElem?_getD] at he ⊢
    exact he
  · have hout : x.c0 = 0 := by
      simpa [prefixReadSpec, Array.getD, List.getElem?_take, hi, decode, element_read,
        toE, baseExt] using he
    rw [hout]
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

theorem scalarRead_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := ScalarReadInput n) (Output := field) (F P) (scalarReadMain n hn)
      (fun _ => True) (fun i o => o = (i.data.toList.take i.count.val).getD i.index.val 0) := by
  circuit_proof_start [scalarReadMain, prefixRead]
  obtain ⟨hc, hi, hd⟩ := h_input
  rw [baseExt_eval, hd] at h_holds
  exact scalarRead_value ⟨input_count, input_index, input_data⟩ _ h_holds

theorem scalarRead_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := ScalarReadInput n) (Output := field) (F P)
      (scalarReadMain n hn) (fun _ => True) := by
  circuit_proof_start [scalarReadMain, prefixRead]

def scalarRead (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) (ScalarReadInput n) field where
  main := scalarReadMain n hn
  Spec i o := o = (i.data.toList.take i.count.val).getD i.index.val 0
  soundness := scalarRead_soundness n hn
  completeness := scalarRead_completeness n hn

def cellProduct : List (Expression (F P)) → Expression (F P)
  | [] => 1
  | x :: xs => x * cellProduct xs

theorem cellProduct_eval (env : Environment (F P)) :
    ∀ xs : List (Expression (F P)), env (cellProduct xs) = (xs.map env).prod
  | [] => rfl
  | x :: xs => by simp [cellProduct, cellProduct_eval env xs, circuit_norm]

def membershipProduct {n : Nat} (i : ScalarReadInput n (F P)) : F P :=
  ((List.finRange n).map fun k =>
    if k.val < i.count.val then i.data[k] - i.index else 1).prod

def membershipSpec {n : Nat} (i : ScalarReadInput n (F P)) (o : F P) : Prop :=
  o = if ∃ k : Fin n, k.val < i.count.val ∧ i.data[k] = i.index then 1 else 0

theorem membershipProduct_zero {n : Nat} (i : ScalarReadInput n (F P)) :
    membershipProduct i = 0 ↔ ∃ k : Fin n, k.val < i.count.val ∧ i.data[k] = i.index := by
  unfold membershipProduct
  simp only [List.prod_eq_zero_iff, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hc : k.val < i.count.val
    · exact ⟨k, hc, sub_eq_zero.mp (by simpa only [hc, if_true] using hk)⟩
    · simp [hc] at hk
  · rintro ⟨k, hc, he⟩
    exact ⟨k, by simp [hc, he]⟩

def membershipExpr {n : Nat} (mask : Vector (Expression (F P)) n)
    (i : ScalarReadInput n (Expression (F P))) : Expression (F P) :=
  cellProduct ((List.finRange n).map fun k =>
    (1 : Expression (F P)) + mask[k] * (i.data[k] - i.index - 1))

theorem membershipExpr_value {n : Nat} (env : Environment (F P))
    (mask : Vector (Expression (F P)) n) (count key : F P)
    (data : Vector (Expression (F P)) n)
    (hm : prefixSpec count (mask.map (Expression.eval env)))
    (keyExpr countExpr : Expression (F P)) (hk : env keyExpr = key) :
    env (membershipExpr mask ⟨countExpr, keyExpr, data⟩) =
      membershipProduct ⟨count, key, data.map (Expression.eval env)⟩ := by
  rw [membershipExpr, cellProduct_eval]
  unfold membershipProduct
  simp only [List.map_map, Function.comp_def]
  apply congrArg (fun xs : List (F P) => xs.prod)
  apply List.map_congr_left
  intro k _
  have h := hm k
  simp only [Vector.getElem_map, Fin.getElem_fin] at h
  simp only [Fin.getElem_fin, Vector.getElem_map, Expression.eval, hk, h]
  split_ifs <;> ring

def membershipMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let mask ← prefixCircuit n hn i.count
  let value <== membershipExpr mask i
  Gadgets.IsZeroField.circuit value

instance membershipElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) field (membershipMain n hn) := by
  elaborate_circuit

theorem membership_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := ScalarReadInput n) (Output := field) (F P) (membershipMain n hn)
      (fun _ => True) membershipSpec := by
  circuit_proof_start [membershipMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨hc, hi, hd⟩ := h_input
  obtain ⟨hm, hv, hz⟩ := h_holds
  have he := membershipExpr_value env _ input_count input_index input_var_data hm
    input_var_index input_var_count hi
  dsimp only at he
  rw [hd] at he
  rw [hv, he] at hz
  simpa only [membershipSpec, membershipProduct_zero] using hz

theorem membership_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := ScalarReadInput n) (Output := field) (F P)
      (membershipMain n hn) (fun _ => True) := by
  circuit_proof_start [membershipMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  exact h_env.2.1

def membership (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) (ScalarReadInput n) field where
  main := membershipMain n hn
  Spec := membershipSpec
  soundness := membership_soundness n hn
  completeness := membership_completeness n hn

def prefixCountMain (n : Nat) (hn : n ≤ P) (i : Expression (F P)) :
    Circuit (F P) (Expression (F P)) := do
  let mask ← prefixCircuit n hn i
  let count <== cellSum mask.toList
  return count

instance prefixCountElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) field field (prefixCountMain n hn) := by
  elaborate_circuit

theorem prefixCount_value {n : Nat} (env : Environment (F P)) (count : F P)
    (mask : Vector (Expression (F P)) n)
    (hm : prefixSpec count (mask.map (Expression.eval env))) :
    env (cellSum mask.toList) = ((min count.val n : Nat) : F P) := by
  rw [cellSum_eval, ← threshold_sum count.val n, cast_nat_list_sum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkn : k < n := by simpa using hk
    simpa using hm ⟨k, hkn⟩

theorem prefixCount_soundness (n : Nat) (hn : n ≤ P) :
    Soundness (Input := field) (Output := field) (F P) (prefixCountMain n hn)
      (fun _ => True) (fun i o => o = ((min i.val n : Nat) : F P)) := by
  circuit_proof_start [prefixCountMain, prefixCircuit]
  exact h_holds.2.trans (prefixCount_value env input _ h_holds.1)

theorem prefixCount_completeness (n : Nat) (hn : n ≤ P) :
    Completeness (Input := field) (Output := field) (F P) (prefixCountMain n hn)
      (fun _ => True) := by
  circuit_proof_start [prefixCountMain, prefixCircuit]
  simpa only [Nat.add_comm] using h_env.2

def prefixCount (n : Nat) (hn : n ≤ P) : FormalCircuit (F P) field field where
  main := prefixCountMain n hn
  Spec i o := o = ((min i.val n : Nat) : F P)
  soundness := prefixCount_soundness n hn
  completeness := prefixCount_completeness n hn

end FlashVerify.Lane.Prox.Record
