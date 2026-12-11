import FlashVerify.Lane.Prox.RecordTensorPairs
import FlashVerify.Lane.Prox.RecordDistinct

/-! Tensor ordering with cell-valued metadata. Capacities are fixed, while
prefix lengths, dense positions and slice offsets are computed from cells.
No template or predicate-valued input is used. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure TensorGeometryInput (F : Type) where
  enabled : F
  pairs : F
  dense : F
  values : F
  first : F
deriving ProvableStruct

def tensorGeometrySpec (p d v : Nat) (i : TensorGeometryInput (F P)) : Prop :=
  i.enabled = 1 → min i.pairs.val p ≤ 63 ∧
    (min i.dense.val d = 0 ∨ i.first.val + 2 ^ min i.dense.val d ≤ min i.values.val v)

def tensorGeometrySmall (d : Nat) (i : TensorGeometryInput (F P)) : Prop :=
  IsBool i.enabled ∧ i.first.val < 2 ^ 32 ∧
    (min i.dense.val d ≠ 0 → i.first.val + 2 ^ min i.dense.val d < 2 ^ 32)

def tensorGeometryMain (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) (i : Var TensorGeometryInput (F P)) : Circuit (F P) Unit := do
  let np ← prefixCount p (by have := record_pow_lt 32 (by omega); omega) i.pairs
  let nd ← prefixCount d (by have := record_pow_lt 32 (by omega); omega) i.dense
  let nv ← prefixCount v (by have := record_pow_lt 32 (by omega); omega) i.values
  let pairFits ← natLT ⟨np, 64⟩
  i.enabled * (1 - pairFits) === 0
  let power ← scalarRead (d + 1) (by have := record_pow_lt 32 (by omega); omega)
    ⟨Expression.const ((d + 1 : Nat) : F P), nd,
      Vector.ofFn fun k : Fin (d + 1) => Expression.const ((2 ^ k.val : Nat) : F P)⟩
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.first
  let empty ← Gadgets.IsZeroField.circuit nd
  let fits ← natLT ⟨(1 - empty) * (i.first + power), nv + 1⟩
  i.enabled * (1 - fits) === 0

instance tensorGeometryElaborated (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) TensorGeometryInput unit (tensorGeometryMain p d v hp hd hv) := by
  elaborate_circuit

theorem tensorGeometry_power (d : Nat) (hd : d ≤ 31) (count n power : F P)
    (hn : n = ((min count.val d : Nat) : F P))
    (hr : power =
      ((Vector.ofFn fun k : Fin (d + 1) => ((2 ^ k.val : Nat) : F P)).toList.take
        ((d + 1 : Nat) : F P).val).getD n.val 0) :
    power = ((2 ^ min count.val d : Nat) : F P) := by
  have hP := record_pow_lt 32 (by omega)
  have hdP : d + 1 < P := by omega
  have hmin : min count.val d < P := by omega
  rw [hn, ZMod.val_natCast_of_lt hmin, ZMod.val_natCast_of_lt hdP] at hr
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take,
    Vector.getElem?_toList, show min count.val d < d + 1 by omega] using hr

theorem flag_one (a b : F P) (h : b = if a = 0 then 1 else 0) :
    b = 1 ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [h, ha]

theorem gate_flag (en b : F P) (hen : en = 1) (hz : en * (1 - b) = 0) : b = 1 := by
  rw [hen, one_mul] at hz
  linear_combination -hz

theorem compare_flag (a b : F P) (flag : F P)
    (h : flag = if a.val < b.val then 1 else 0) (hflag : flag = 1) : a.val < b.val := by
  by_contra hn
  simp [hn, hflag] at h

theorem tensorGeometry_value (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) (i : TensorGeometryInput (F P))
    (np nd nv pairFits power empty fits : F P)
    (hnp : np = ((min i.pairs.val p : Nat) : F P))
    (hnd : nd = ((min i.dense.val d : Nat) : F P))
    (hnv : nv = ((min i.values.val v : Nat) : F P))
    (hpf : natLTSpec ⟨np, 64⟩ pairFits) (hpg : i.enabled * (1 - pairFits) = 0)
    (hpow : power = ((2 ^ min i.dense.val d : Nat) : F P))
    (hfirst : i.first.val < 2 ^ 32)
    (he : empty = if nd = 0 then 1 else 0)
    (hfit : natLTSpec ⟨(1 - empty) * (i.first + power), nv + 1⟩ fits)
    (hfg : i.enabled * (1 - fits) = 0) : tensorGeometrySpec p d v i := by
  have hP := record_pow_lt 33 (by omega)
  have hnpP : min i.pairs.val p < P := by omega
  have hndP : min i.dense.val d < P := by omega
  have hnvP : min i.values.val v + 1 < P := by omega
  have hpw : 2 ^ min i.dense.val d < 2 ^ 32 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hpwP : 2 ^ min i.dense.val d < P := by omega
  intro hen
  have hpl := compare_flag _ _ _ hpf.2 (gate_flag _ _ hen hpg)
  have hsl := compare_flag _ _ _ hfit.2 (gate_flag _ _ hen hfg)
  constructor
  · rw [hnp, ZMod.val_natCast_of_lt hnpP] at hpl
    have h64 : (64 : F P).val = 64 :=
      ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq])
    rw [h64] at hpl
    omega
  · by_cases hz : min i.dense.val d = 0
    · exact Or.inl hz
    · right
      have hndne : nd ≠ 0 := by
        intro h
        have h' := congrArg ZMod.val h
        rw [hnd, ZMod.val_natCast_of_lt hndP, ZMod.val_zero] at h'
        exact hz h'
      rw [he, if_neg hndne, sub_zero, one_mul, hpow, hnv] at hsl
      have hadd := small_add_val i.first ((2 ^ min i.dense.val d : Nat) : F P)
        hfirst (by rw [ZMod.val_natCast_of_lt hpwP]; exact hpw)
      have hright : (((min i.values.val v : Nat) : F P) + 1).val = min i.values.val v + 1 := by
        rw [← Nat.cast_one (R := F P), ← Nat.cast_add, ZMod.val_natCast_of_lt hnvP]
      rw [hadd, ZMod.val_natCast_of_lt hpwP, hright] at hsl
      omega

theorem tensorGeometry_soundness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := TensorGeometryInput) (Output := unit) (F P)
      (tensorGeometryMain p d v hp hd hv) (fun _ _ => True)
      (fun i _ _ => tensorGeometrySpec p d v i) := by
  circuit_proof_start [tensorGeometryMain, prefixCount, scalarRead, natLT,
    Gadgets.ToBits.rangeCheck, Gadgets.IsZeroField.circuit]
  obtain ⟨hnp, hnd, hnv, hpf, hpg, hpow, hfirst, hempty, hfit, hfg⟩ := h_holds
  simp only [Vector.map_ofFn, circuit_norm, sub_eq_zero] at hpow hempty
  exact tensorGeometry_value p d v hp hd hv
    (⟨input_enabled, input_pairs, input_dense, input_values, input_first⟩ : TensorGeometryInput (F P))
    _ _ _ _ _ _ _ hnp hnd hnv hpf hpg
    (tensorGeometry_power d hd input_dense _ _ hnd hpow) hfirst hempty hfit hfg

theorem tensorGeometry_complete_value (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) (i : TensorGeometryInput (F P))
    (np nd nv pairFits power empty fits : F P)
    (ha : tensorGeometrySmall d i ∧ tensorGeometrySpec p d v i)
    (hnp : np = ((min i.pairs.val p : Nat) : F P))
    (hnd : nd = ((min i.dense.val d : Nat) : F P))
    (hnv : nv = ((min i.values.val v : Nat) : F P))
    (hpf : natSmall ⟨np, 64⟩ → natLTSpec ⟨np, 64⟩ pairFits)
    (hpower : power = ((2 ^ min i.dense.val d : Nat) : F P))
    (he : empty = if nd = 0 then 1 else 0)
    (hfit : natSmall ⟨(1 - empty) * (i.first + power), nv + 1⟩ →
      natLTSpec ⟨(1 - empty) * (i.first + power), nv + 1⟩ fits) :
    natSmall ⟨np, 64⟩ ∧ i.enabled * (1 - pairFits) = 0 ∧ i.first.val < 2 ^ 32 ∧
    natSmall ⟨(1 - empty) * (i.first + power), nv + 1⟩ ∧ i.enabled * (1 - fits) = 0 := by
    obtain ⟨hsmall, hspec⟩ := ha
    have hP := record_pow_lt 33 (by omega)
    have hnpP : min i.pairs.val p < P := by omega
    have hndP : min i.dense.val d < P := by omega
    have hnvP : min i.values.val v + 1 < P := by omega
    have hpw : 2 ^ min i.dense.val d < 2 ^ 32 :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    have hpwP : 2 ^ min i.dense.val d < P := by omega
    have hndzero : nd = 0 ↔ min i.dense.val d = 0 := by
      constructor
      · intro hz
        have h := congrArg ZMod.val hz
        simpa only [hnd, ZMod.val_natCast_of_lt hndP, ZMod.val_zero] using h
      · intro hz
        simp [hnd, hz]
    have hempty : empty = if min i.dense.val d = 0 then (1 : F P) else 0 := by
      simpa only [hndzero] using he
    have hright : (((min i.values.val v : Nat) : F P) + 1).val = min i.values.val v + 1 := by
      rw [← Nat.cast_one (R := F P), ← Nat.cast_add, ZMod.val_natCast_of_lt hnvP]
    have hpfsmall : natSmall ⟨np, 64⟩ := by
      simp only [natSmall, hnp, ZMod.val_natCast_of_lt hnpP]
      constructor
      · omega
      · rw [ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq] : 64 < P)]
        norm_num
    have hfitsmall : natSmall ⟨(1 - empty) * (i.first + power), nv + 1⟩ := by
      simp only [natSmall, hempty, hpower, hnv, hright]
      constructor
      · split_ifs with hz
        · simp
        · simp only [sub_zero, one_mul, small_add_val _ _ hsmall.2.1
            (by rw [ZMod.val_natCast_of_lt hpwP]; exact hpw), ZMod.val_natCast_of_lt hpwP]
          exact hsmall.2.2 hz
      · omega
    refine ⟨hpfsmall, ?_, hsmall.2.1, hfitsmall, ?_⟩
    · have hflag := (hpf hpfsmall).2
      rcases hsmall.1 with hzero | hone
      · simp [hzero]
      · have hle := (hspec hone).1
        have hlt : np.val < (64 : F P).val := by
          rw [hnp, ZMod.val_natCast_of_lt hnpP]
          rw [ZMod.val_ofNat_of_lt (by norm_num [P, Code.pGold_eq] : 64 < P)]
          change min i.pairs.val p < 64
          exact Nat.lt_succ_of_le hle
        rw [hflag, if_pos hlt]
        simp
    · have hflag := (hfit hfitsmall).2
      rcases hsmall.1 with hzero | hone
      · simp [hzero]
      · have hlt : ((1 - empty) * (i.first + power)).val < (nv + 1).val := by
          rw [hempty, hpower, hnv, hright]
          by_cases hz : min i.dense.val d = 0
          · simp [hz]
          · rw [if_neg hz, sub_zero, one_mul,
              small_add_val _ _ hsmall.2.1
                (by rw [ZMod.val_natCast_of_lt hpwP]; exact hpw),
              ZMod.val_natCast_of_lt hpwP]
            have := (hspec hone).2.resolve_left hz
            omega
        rw [hflag, if_pos hlt]
        simp

theorem tensorGeometry_completeness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := TensorGeometryInput) (Output := unit) (F P)
      (tensorGeometryMain p d v hp hd hv)
      (fun i _ _ => tensorGeometrySmall d i ∧ tensorGeometrySpec p d v i) (fun _ _ _ => True) := by
  circuit_proof_start [tensorGeometryMain, prefixCount, scalarRead, natLT,
    Gadgets.ToBits.rangeCheck, Gadgets.IsZeroField.circuit]
  obtain ⟨hnp, hnd, hnv, hpf, hpow, hempty, hfit⟩ := h_env
  simp only [Vector.map_ofFn, circuit_norm] at hpow
  exact tensorGeometry_complete_value p d v hp hd hv
    (⟨input_enabled, input_pairs, input_dense, input_values, input_first⟩ : TensorGeometryInput (F P))
    _ _ _ _ _ _ _ h_assumptions hnp hnd hnv hpf
    (tensorGeometry_power d hd input_dense _ _ hnd hpow) hempty hfit

def tensorGeometry (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) : GeneralFormalCircuit (F P) TensorGeometryInput unit where
  main := tensorGeometryMain p d v hp hd hv
  Spec i _ _ := tensorGeometrySpec p d v i
  ProverAssumptions i _ _ := tensorGeometrySmall d i ∧ tensorGeometrySpec p d v i
  soundness := tensorGeometry_soundness p d v hp hd hv
  completeness := tensorGeometry_completeness p d v hp hd hv

structure TensorOrderInput (p d v : Nat) (F : Type) where
  enabled : F
  tensor : TensorCells p d v F
deriving ProvableStruct

def tensorOrderMain (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) (i : Var (TensorOrderInput p d v) (F P)) : Circuit (F P) Unit := do
  tensorGeometry p d v hp hd hv ⟨i.enabled, i.tensor.pairCount,
    i.tensor.denseCount, i.tensor.valueCount, i.tensor.first⟩
  tensorPairs p d (by have := record_pow_lt 32 (by omega); omega)
    (by have := record_pow_lt 32 (by omega); omega) (tensorPairsView i.enabled i.tensor)
  distinct d (by have := record_pow_lt 32 (by omega); omega)
    ⟨i.enabled, i.tensor.denseCount, i.tensor.denseVars⟩

instance tensorOrderElaborated (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) (TensorOrderInput p d v) unit (tensorOrderMain p d v hp hd hv) := by
  elaborate_circuit

theorem denseVars_nodup {p d v : Nat} (t : TensorCells p d v (F P))
    (h : distinctSpec (⟨1, t.denseCount, t.denseVars⟩ : DistinctInput d (F P))) :
    (tensorAbs t).denseVars.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b hab
  have ha : a.val < d := by have := a.isLt; simp [tensorAbs] at this; omega
  have hb : b.val < d := by have := b.isLt; simp [tensorAbs] at this; omega
  have hac : a.val < t.denseCount.val := by have := a.isLt; simp [tensorAbs] at this; omega
  have hbc : b.val < t.denseCount.val := by have := b.isLt; simp [tensorAbs] at this; omega
  have heq : t.denseVars[a.val] = t.denseVars[b.val] := by
    apply ZMod.val_injective
    simpa only [tensorAbs, List.get_eq_getElem, List.getElem_map,
      List.getElem_take, Vector.getElem_toList] using hab
  have hs := h rfl ⟨a.val, ha⟩ ⟨b.val, hb⟩ hac hbc heq
  exact Fin.ext (congrArg (fun k : Fin d => k.val) hs)

theorem tensorOrder_value {p d v : Nat} (i : TensorOrderInput p d v (F P))
    (hg : tensorGeometrySpec p d v
      ⟨i.enabled, i.tensor.pairCount, i.tensor.denseCount, i.tensor.valueCount, i.tensor.first⟩)
    (hp : tensorPairsSpec (tensorPairsView i.enabled i.tensor))
    (hd : distinctSpec (⟨i.enabled, i.tensor.denseCount, i.tensor.denseVars⟩ : DistinctInput d (F P))) :
    i.enabled = 1 → Own.tensorInOrder (tensorAbs i.tensor) = true := by
  intro he
  obtain ⟨hvars, hslice⟩ := hg he
  have hpairs : tensorPairsGood i.tensor := hp he
  have hn : (tensorAbs i.tensor).denseVars.Nodup :=
    denseVars_nodup i.tensor (fun _ => hd he)
  simp only [Own.tensorInOrder, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, tensorPair_prefix _ hpairs⟩, hn⟩
  · simpa [tensorAbs] using hvars
  · rcases hslice with hz | hs
    · have hz' : (tensorAbs i.tensor).denseVars = [] := by
        apply List.eq_nil_iff_length_eq_zero.mpr
        simpa [tensorAbs] using hz
      simp [hz']
    · have hs' : (tensorAbs i.tensor).first + 2 ^ (tensorAbs i.tensor).denseVars.length ≤
          (tensorAbs i.tensor).values.size := by simpa [tensorAbs] using hs
      simp [hs']

theorem tensorOrder_soundness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := TensorOrderInput p d v) (Output := unit) (F P)
      (tensorOrderMain p d v hp hd hv) (fun _ _ => True)
      (fun i _ _ => i.enabled = 1 → Own.tensorInOrder (tensorAbs i.tensor) = true) := by
  circuit_proof_start [tensorOrderMain, tensorGeometry, tensorPairs, distinct]
  obtain ⟨hg, hpairs, hdistinct⟩ := h_holds
  rw [tensorPairsView_eval] at hpairs
  simp only [circuit_norm, h_input] at hpairs
  exact tensorOrder_value
    (⟨input_enabled, ⟨⟨input_tensor_scalar_c0, input_tensor_scalar_c1, input_tensor_scalar_c2⟩,
      input_tensor_pairCount, input_tensor_denseCount, input_tensor_valueCount,
      input_tensor_factors, input_tensor_denseVars, input_tensor_first, input_tensor_data⟩⟩ :
      TensorOrderInput p d v (F P)) hg hpairs hdistinct

def tensorOrderHonest {p d v : Nat} (i : TensorOrderInput p d v (F P)) : Prop :=
  (tensorGeometrySmall d
    ⟨i.enabled, i.tensor.pairCount, i.tensor.denseCount, i.tensor.valueCount, i.tensor.first⟩ ∧
  tensorGeometrySpec p d v
    ⟨i.enabled, i.tensor.pairCount, i.tensor.denseCount, i.tensor.valueCount, i.tensor.first⟩) ∧
  (IsBool i.enabled ∧ tensorPairsSpec (tensorPairsView i.enabled i.tensor)) ∧
  (IsBool i.enabled ∧ distinctSpec
    (⟨i.enabled, i.tensor.denseCount, i.tensor.denseVars⟩ : DistinctInput d (F P)))

theorem tensorOrder_completeness (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := TensorOrderInput p d v) (Output := unit) (F P)
      (tensorOrderMain p d v hp hd hv) (fun i _ _ => tensorOrderHonest i) (fun _ _ _ => True) := by
  circuit_proof_start [tensorOrderMain, tensorGeometry, tensorPairs, distinct, tensorPairsView_eval]
  exact h_assumptions

def tensorOrder (p d v : Nat) (hp : p < 2 ^ 32) (hd : d ≤ 31)
    (hv : v < 2 ^ 32 - 1) : GeneralFormalCircuit (F P) (TensorOrderInput p d v) unit where
  main := tensorOrderMain p d v hp hd hv
  Spec i _ _ := i.enabled = 1 → Own.tensorInOrder (tensorAbs i.tensor) = true
  ProverAssumptions i _ _ := tensorOrderHonest i
  soundness := tensorOrder_soundness p d v hp hd hv
  completeness := tensorOrder_completeness p d v hp hd hv

end FlashVerify.Lane.Prox.Record
