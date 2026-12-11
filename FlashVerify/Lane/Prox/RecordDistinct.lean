import FlashVerify.Lane.Prox.RecordShapeNat
import FlashVerify.Lane.Prox.RecordAssert

/-! Distinctness of a cell-counted prefix.  Pairwise index comparisons keep
the empty-vector case uniform and never choose a layout from witness values. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure DistinctInput (n : Nat) (F : Type) where
  enabled : F
  count : F
  data : Vector F n
deriving ProvableStruct

def distinctSpec {n : Nat} (i : DistinctInput n (F P)) : Prop :=
  i.enabled = 1 → ∀ k l : Fin n, k.val < i.count.val → l.val < i.count.val →
    i.data[k] = i.data[l] → k = l

def distinctMain (n : Nat) (hn : n ≤ P) (i : Var (DistinctInput n) (F P)) : Circuit (F P) Unit := do
  let mask ← prefixCircuit n hn i.count
  let slots := Vector.ofFn fun k : Fin n => #v[Expression.const (k.val : F P), i.data[k], mask[k]]
  Circuit.forEach slots fun a =>
    Circuit.forEach slots fun b => do
      let sameSlot ← Gadgets.IsZeroField.circuit (a[0] - b[0])
      let sameValue ← Gadgets.IsZeroField.circuit (a[1] - b[1])
      i.enabled * a[2] * b[2] * (1 - sameSlot) * sameValue === 0

instance distinctElaborated (n : Nat) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (DistinctInput n) unit (distinctMain n hn) := by
  elaborate_circuit

theorem fin_cast_ne {n : Nat} (hn : n ≤ P) {k l : Fin n} (h : k ≠ l) :
    (k.val : F P) ≠ (l.val : F P) := by
  intro he
  apply h
  apply Fin.ext
  have hv := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le k.isLt hn),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le l.isLt hn)] using hv

theorem distinct_soundness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (Input := DistinctInput n) (Output := unit)
      (F P) (distinctMain n hn) (fun _ _ => True) (fun i _ _ => distinctSpec i) := by
  circuit_proof_start [distinctMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨he, hc, hd⟩ := h_input
  obtain ⟨hm, hpairs⟩ := h_holds
  intro hen k l hk hl hvalue
  dsimp only at hen
  have hread (j : Fin n) : env (input_var_data.get j) = input_data.get j := by
    have h := congrArg (fun xs : Vector (F P) n => xs.get j) hd
    simpa only [vector_get_fin, Vector.getElem_map, Fin.getElem_fin] using h
  simp only [vector_get_fin] at hread
  by_contra hne
  obtain ⟨hslot, hval, hz⟩ := hpairs k l
  have hmk := hm k
  have hml := hm l
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm, hread k, hread l]
    at hslot hval hz hmk hml hvalue
  simp only [sub_eq_zero, if_neg (fin_cast_ne hn hne)] at hslot
  simp only [sub_eq_zero, hvalue, if_true] at hval
  rw [if_pos hk] at hmk
  rw [if_pos hl] at hml
  have bad : (1 : F P) = 0 := by
    simpa only [hen, hmk, hml, hslot, hval, one_mul, mul_one, sub_zero] using hz
  exact one_ne_zero bad

theorem distinct_complete_value {n : Nat} (hn : n ≤ P) (i : DistinctInput n (F P))
    (hb : IsBool i.enabled) (hs : distinctSpec i) (k l : Fin n) :
    i.enabled * (if k.val < i.count.val then 1 else 0) *
      (if l.val < i.count.val then 1 else 0) *
      (1 - if (k.val : F P) = (l.val : F P) then 1 else 0) *
      (if i.data[k] = i.data[l] then 1 else 0) = 0 := by
  rcases hb with hb | hb
  · simp [hb]
  · by_cases hk : k.val < i.count.val
    · by_cases hl : l.val < i.count.val
      · by_cases hkl : k = l
        · subst l; simp
        · have hv : i.data[k] ≠ i.data[l] := fun he => hkl (hs hb k l hk hl he)
          simp only [Fin.getElem_fin] at hv
          simp [hb, hk, hl, hv, fin_cast_ne hn hkl]
      · simp [hl]
    · simp [hk]

theorem distinct_completeness (n : Nat) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (Input := DistinctInput n) (Output := unit)
      (F P) (distinctMain n hn) (fun i _ _ => IsBool i.enabled ∧ distinctSpec i)
      (fun _ _ _ => True) := by
  circuit_proof_start [distinctMain, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨he, hc, hd⟩ := h_input
  obtain ⟨hm, hpairs⟩ := h_env
  intro k l
  have hread (j : Fin n) : env.toEnvironment (input_var_data.get j) = input_data.get j := by
    have h := congrArg (fun xs : Vector (F P) n => xs.get j) hd
    simpa only [vector_get_fin, Vector.getElem_map, Fin.getElem_fin] using h
  simp only [vector_get_fin] at hread
  obtain ⟨hslot, hval⟩ := hpairs k l
  have hmk := hm k
  have hml := hm l
  simp only [Vector.getElem_ofFn, Fin.getElem_fin, circuit_norm, sub_eq_zero, hread k, hread l]
    at hslot hval hmk hml ⊢
  rw [hslot, hval, hmk, hml]
  simpa only [Fin.getElem_fin] using distinct_complete_value hn
    (⟨input_enabled, input_count, input_data⟩ : DistinctInput n (F P))
    h_assumptions.1 h_assumptions.2 k l

def distinct (n : Nat) (hn : n ≤ P) : GeneralFormalCircuit (F P) (DistinctInput n) unit where
  main := distinctMain n hn
  Spec i _ _ := distinctSpec i
  ProverAssumptions i _ _ := IsBool i.enabled ∧ distinctSpec i
  soundness := distinct_soundness n hn
  completeness := distinct_completeness n hn
end FlashVerify.Lane.Prox.Record
