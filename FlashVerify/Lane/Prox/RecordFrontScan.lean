import FlashVerify.Lane.Prox.RecordFrontContains

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def orderSpec {n : Nat} (i : ScalarReadInput n (F P)) : Prop :=
  ∀ k : Fin (n - 1), k.val + 1 < i.count.val →
    (i.data[k.val]'(by omega)).val < 2 ^ 32 ∧
    (i.data[k.val + 1]'(by omega)).val < 2 ^ 32 ∧
    (i.data[k.val]'(by omega)).val < (i.data[k.val + 1]'(by omega)).val

def orderMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) Unit := do
  let active ← prefixCircuit n hn i.count
  Circuit.forEach (Vector.ofFn fun k : Fin (n - 1) =>
    (active[k.val + 1]'(by omega), i.data[k.val]'(by omega),
      i.data[k.val + 1]'(by omega))) fun z => do
    let rises ← natLT ⟨z.1 * z.2.1, z.1 * z.2.2⟩
    rises === z.1

instance orderElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) unit (orderMain n hn) := by
  elaborate_circuit

theorem order_value {n : Nat} (i : ScalarReadInput n (F P))
    (active : Vector (F P) n) (ha : prefixSpec i.count active)
    (rises : Vector (F P) (n - 1))
    (hs : ∀ k : Fin (n - 1), natLTSpec
      ⟨active[k.val + 1]'(by omega) * i.data[k.val]'(by omega),
       active[k.val + 1]'(by omega) * i.data[k.val + 1]'(by omega)⟩ rises[k] ∧
      rises[k] = active[k.val + 1]'(by omega)) : orderSpec i := by
  intro k hk
  have ha' : active[k.val + 1]'(by omega) = 1 := by
    simpa only [Fin.getElem_fin, if_pos hk] using ha ⟨k.val + 1, by omega⟩
  have h := hs k
  simp only [ha', one_mul, natLTSpec, natSmall] at h
  refine ⟨h.1.1.1, h.1.1.2, ?_⟩
  by_contra hn
  simp only [hn, if_false] at h
  exact zero_ne_one (h.1.2.symm.trans h.2)

theorem order_soundness (n : Nat) (hn : n ≤ P) :
    FormalAssertion.Soundness (F P) (orderMain n hn) (fun _ => True) orderSpec := by
  circuit_proof_start [orderMain, prefixCircuit, natLT]
  obtain ⟨ha, hs⟩ := h_holds
  obtain ⟨hc, hi, hd⟩ := h_input
  let rises : Vector (F P) (n - 1) := Vector.ofFn fun k =>
    1 - env.get (i₀ + n * 2 + k.val * 97 + 32 + 32 + 32)
  apply order_value (⟨input_count, input_index, input_data⟩ : ScalarReadInput n (F P))
    _ ha rises
  intro k
  simpa only [rises, ← hd, eval_vector, Vector.getElem_map,
    Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm] using hs k

theorem order_completeness (n : Nat) (hn : n ≤ P) :
    FormalAssertion.Completeness (F P) (orderMain n hn) (fun _ => True) orderSpec := by
  circuit_proof_start [orderMain, prefixCircuit, natLT]
  obtain ⟨ha, hs⟩ := h_env
  obtain ⟨hc, hi, hd⟩ := h_input
  try simp only [Vector.getElem_ofFn, Fin.getElem_fin, ← hd, eval_vector,
    Vector.getElem_map] at hs
  simp only [prefixSpec, eval_vector, Vector.getElem_map, Fin.getElem_fin] at ha
  intro k
  have hact := ha ⟨k.val + 1, by omega⟩
  by_cases hk : k.val + 1 < input_count.val
  · have hp := h_spec k hk
    simp only [← hd, Vector.getElem_map] at hp
    have hsmall : natSmall ⟨Expression.eval env.toEnvironment (input_var_data[k.val]'(by omega)),
        Expression.eval env.toEnvironment (input_var_data[k.val + 1]'(by omega))⟩ := ⟨hp.1, hp.2.1⟩
    simp only [if_pos hk] at hact
    have hread := hs k (by simpa only [hact, one_mul] using hsmall)
    refine ⟨by simpa only [hact, one_mul] using hsmall, ?_⟩
    simpa only [natLTSpec, hact, one_mul, if_pos hp.2.2] using hread.2
  · simp only [if_neg hk] at hact
    have hsmall : natSmall ⟨(0 : F P), 0⟩ := by simp [natSmall]
    have hread := hs k (by simpa only [hact, zero_mul] using hsmall)
    refine ⟨by simpa only [hact, zero_mul] using hsmall, ?_⟩
    simpa only [natLTSpec, hact, zero_mul, lt_self_iff_false, if_false] using hread.2

def order (n : Nat) (hn : n ≤ P) : FormalAssertion (F P) (ScalarReadInput n) where
  main := orderMain n hn
  Spec := orderSpec
  soundness := order_soundness n hn
  completeness := order_completeness n hn

structure MaskInput (F : Type) where
  guard : F
  sampled : F
  answers : F
  spent : F
deriving ProvableStruct

def maskSpec (i : MaskInput (F P)) : Prop :=
  i.guard ≠ 0 → i.sampled ≠ 1 ∧ i.answers = 0 ∧ i.spent ≠ 1

def maskMain (i : Var MaskInput (F P)) : Circuit (F P) Unit := do
  let sampled ← Gadgets.IsZeroField.circuit (i.sampled - 1)
  let spent ← Gadgets.IsZeroField.circuit (i.spent - 1)
  i.guard * sampled === 0
  i.guard * i.answers === 0
  i.guard * spent === 0

instance maskElaborated : ElaboratedCircuit (F P) MaskInput unit maskMain := by
  elaborate_circuit

theorem mask_soundness : FormalAssertion.Soundness (F P) maskMain
    (fun _ => True) maskSpec := by
  circuit_proof_start [maskMain, Gadgets.IsZeroField.circuit]
  obtain ⟨hs, ht, hgs, hga, hgt⟩ := h_holds
  intro hg
  have hs0 := (mul_eq_zero.mp hgs).resolve_left hg
  have ht0 := (mul_eq_zero.mp hgt).resolve_left hg
  refine ⟨?_, (mul_eq_zero.mp hga).resolve_left hg, ?_⟩
  · intro h
    change input_sampled = 1 at h
    simp [h] at hs
    exact one_ne_zero (hs.symm.trans hs0)
  · intro h
    change input_spent = 1 at h
    simp [h] at ht
    exact one_ne_zero (ht.symm.trans ht0)

theorem mask_completeness : FormalAssertion.Completeness (F P) maskMain
    (fun _ => True) maskSpec := by
  circuit_proof_start [maskMain, Gadgets.IsZeroField.circuit]
  obtain ⟨hs, ht⟩ := h_env
  by_cases hg : input_guard = 0
  · simp [hg]
  · obtain ⟨hsn, ha, htn⟩ := h_spec hg
    simp_all [sub_eq_zero]

def mask : FormalAssertion (F P) MaskInput where
  main := maskMain
  Spec := maskSpec
  soundness := mask_soundness
  completeness := mask_completeness

def noSamplesSpec {n : Nat} (i : ScalarReadInput n (F P)) : Prop :=
  ∀ k : Fin n, k.val < i.count.val → i.data[k] ≠ 1

def noSamplesMain (n : Nat) (hn : n ≤ P) (i : Var (ScalarReadInput n) (F P)) :
    Circuit (F P) Unit := do
  let active ← prefixCircuit n hn i.count
  Circuit.forEach (Vector.ofFn fun k : Fin n => (active[k], i.data[k])) fun z => do
    let sample ← Gadgets.IsZeroField.circuit (z.2 - 1)
    z.1 * sample === 0

instance noSamplesElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (ScalarReadInput n) unit (noSamplesMain n hn) := by
  elaborate_circuit

theorem noSamples_soundness (n : Nat) (hn : n ≤ P) :
    FormalAssertion.Soundness (F P) (noSamplesMain n hn) (fun _ => True) noSamplesSpec := by
  circuit_proof_start [noSamplesMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨hc, hi, hd⟩ := h_input
  obtain ⟨ha, hs⟩ := h_holds
  simp only [prefixSpec, eval_vector, Vector.getElem_map, Fin.getElem_fin] at ha
  intro k hk he
  have hact := ha k
  have h := hs k
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, ← hd, eval_vector,
    Vector.getElem_map] at h
  simp only [Fin.getElem_fin] at hact he
  have he' : Expression.eval env input_var_data[k.val] = 1 := by
    simpa only [← hd, Vector.getElem_map] using he
  simp [hact, hk, he'] at h
  exact one_ne_zero (h.1.symm.trans h.2)

theorem noSamples_completeness (n : Nat) (hn : n ≤ P) :
    FormalAssertion.Completeness (F P) (noSamplesMain n hn) (fun _ => True) noSamplesSpec := by
  circuit_proof_start [noSamplesMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨hc, hi, hd⟩ := h_input
  obtain ⟨ha, hs⟩ := h_env
  simp only [prefixSpec, eval_vector, Vector.getElem_map, Fin.getElem_fin] at ha
  intro k
  have hact := ha k
  have h := hs k
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, ← hd, eval_vector,
    Vector.getElem_map] at h
  by_cases hk : k.val < input_count.val
  · have hn := h_spec k hk
    simp only [Fin.getElem_fin] at hact hn
    simp only [← hd, Vector.getElem_map] at hn
    simp_all [sub_eq_zero]
  · simp_all

def noSamples (n : Nat) (hn : n ≤ P) : FormalAssertion (F P) (ScalarReadInput n) where
  main := noSamplesMain n hn
  Spec := noSamplesSpec
  soundness := noSamples_soundness n hn
  completeness := noSamples_completeness n hn

theorem mask_of_spec {w : FrontSize} (frame : OnBytes.Oracle)
    (x : FrontOracleCells w (F P)) (guard : F P) (hg : guard ≠ 0)
    (h : maskSpec ⟨guard, x.sampled, x.shape.answers, x.spentAsMask⟩) :
    (frontOracleAbs frame x).sampled = false ∧
      (frontOracleAbs frame x).shape.answers = 0 ∧
      (frontOracleAbs frame x).spentAsMask = false := by
  obtain ⟨hs, ha, ht⟩ := h hg
  change x.shape.answers = 0 at ha
  simp only [frontOracleAbs, shapeAbs, ha, ZMod.val_zero, decide_eq_false hs,
    decide_eq_false ht, and_self]

theorem noSamples_of_spec {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P))
    (h : noSamplesSpec ⟨x.rowCount, 0, x.rows.map (·.kind)⟩) :
    (frontGroupAbs frame x).rows.all (fun r => r.kind != .sample) = true := by
  apply Array.all_eq_true.mpr
  intro k hk
  have hsize : k < min x.rowCount.val w.rows := by
    simpa only [frontGroupAbs_row_count] using hk
  have hk' : k < w.rows := by omega
  have hcount : k < x.rowCount.val := by omega
  have hn := h ⟨k, hk'⟩ hcount
  simp only [Vector.getElem_map, Fin.getElem_fin] at hn
  simp [frontGroupAbs, hk', hcount, rowAbs, hn]
  split <;> simp

theorem order_of_spec {w : FrontSize} (frame : OnBytes.Group)
    (x : FrontGroupCells w (F P)) (h : orderSpec ⟨x.memberCount, 0, x.members⟩) :
    (List.range ((frontGroupAbs frame x).members.size - 1)).all (fun k =>
      decide ((frontGroupAbs frame x).members.getD k 0 <
        (frontGroupAbs frame x).members.getD (k + 1) 0)) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hsize : k < min x.memberCount.val w.members - 1 := by
    simpa only [List.mem_range, frontGroupAbs_member_count] using hk
  have hk' : k < w.members - 1 := by omega
  have hcount : k + 1 < x.memberCount.val := by omega
  have hv := (h ⟨k, hk'⟩ hcount).2.2
  have hk0 : k < w.members := by omega
  have hk1 : k + 1 < w.members := by omega
  simpa [frontGroupAbs, Array.getD, List.getD_eq_getElem?_getD, hk0, hk1,
    hcount, show k < x.memberCount.val by omega] using hv

end FlashVerify.Lane.Prox.RecordFront
