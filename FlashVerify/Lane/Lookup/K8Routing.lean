import FlashVerify.Lane.Lookup.K8Claims

/-! Fixed-layout array routing for K8 guards. The operands are expressions
in the same input vector, not independently witnessed copies. The route is
part of the public layout. Binding this vector to the K8 record is still an
obligation of the enclosing chunk. -/
namespace FlashVerify.Lane.Lookup.K8Claims
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 40000
set_option Elab.async false

structure GuardArray (n : Nat) (F : Type) where
  values : Vector (Ext F) n
deriving ProvableStruct

def routePairs {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : Var (GuardArray n) (ZMod Code.pGold)) : Vector (Var Pair (ZMod Code.pGold)) k :=
  r.map fun ab => ⟨i.values[ab.1], i.values[ab.2]⟩

def routedEqMain {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : Var (GuardArray n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var (ProvableVector Ext k) (ZMod Code.pGold)) :=
  Circuit.map (routePairs r i) fun ab => nonzeroEqCircuit ab

instance routedEqElaborated {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    ElaboratedCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k)
      (routedEqMain r) := by elaborate_circuit

def RoutedEq {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : GuardArray n (ZMod Code.pGold)) : Prop :=
  ∀ j : Fin k, toE i.values[(r[j]).1] = toE i.values[(r[j]).2] ∧
    toE i.values[(r[j]).1] ≠ 0

theorem routedEq_soundness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (routedEqMain r)
      (fun _ _ => True) (fun i _ _ => RoutedEq r i) := by
  circuit_proof_start [routedEqMain, nonzeroEqCircuit]
  intro j
  have h := h_holds j
  simpa [routePairs, RoutedEq, NonzeroEq, circuit_norm, explicit_provable_type,
    ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using h

theorem routedEq_completeness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (routedEqMain r)
      (fun i _ _ => RoutedEq r i) (fun _ _ _ => True) := by
  circuit_proof_start [routedEqMain, nonzeroEqCircuit]
  intro j
  have h := h_assumptions j
  simpa [routePairs, NonzeroEq, circuit_norm, explicit_provable_type,
    ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using h

def routedEqCircuit {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k) where
  main := routedEqMain r
  ProverAssumptions i _ _ := RoutedEq r i
  Spec i _ _ := RoutedEq r i
  soundness := routedEq_soundness r
  completeness := routedEq_completeness r

def routedDifferentMain {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : Var (GuardArray n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var (ProvableVector Ext k) (ZMod Code.pGold)) :=
  Circuit.map (routePairs r i) fun ab => differentCircuit ab

instance routedDifferentElaborated {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    ElaboratedCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k)
      (routedDifferentMain r) := by elaborate_circuit

def RoutedDifferent {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : GuardArray n (ZMod Code.pGold)) : Prop :=
  ∀ j : Fin k, toE i.values[(r[j]).1] ≠ toE i.values[(r[j]).2]

theorem routedDifferent_soundness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (routedDifferentMain r)
      (fun _ _ => True) (fun i _ _ => RoutedDifferent r i) := by
  circuit_proof_start [routedDifferentMain, differentCircuit]
  intro j
  have h := h_holds j
  simpa [routePairs, RoutedDifferent, circuit_norm, explicit_provable_type,
    ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using h

theorem routedDifferent_completeness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (routedDifferentMain r)
      (fun i _ _ => RoutedDifferent r i) (fun _ _ _ => True) := by
  circuit_proof_start [routedDifferentMain, differentCircuit]
  intro j
  have h := h_assumptions j
  simpa [routePairs, circuit_norm, explicit_provable_type,
    ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using h

def routedDifferentCircuit {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    GeneralFormalCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k) where
  main := routedDifferentMain r
  ProverAssumptions i _ _ := RoutedDifferent r i
  Spec i _ _ := RoutedDifferent r i
  soundness := routedDifferent_soundness r
  completeness := routedDifferent_completeness r

/-- The equation loop's pair products, all selected from one input array.
No copies of the source operands are witnessed. -/
def routedMulMain {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : Var (GuardArray n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var (ProvableVector Ext k) (ZMod Code.pGold)) :=
  Circuit.map (routePairs r i) fun ab => E3.Mul ab

instance routedMulElaborated {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    ElaboratedCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k)
      (routedMulMain r) := by elaborate_circuit

def RoutedProduct {n k : Nat} (r : Vector (Fin n × Fin n) k)
    (i : GuardArray n (ZMod Code.pGold)) (o : Vector (Ext (ZMod Code.pGold)) k) : Prop :=
  ∀ j : Fin k, toE o[j] = toE i.values[(r[j]).1] * toE i.values[(r[j]).2]

theorem routedMul_soundness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    Soundness (ZMod Code.pGold) (routedMulMain r) (fun _ => True) (RoutedProduct r) := by
  circuit_proof_start [routedMulMain, E3.Mul, mulSpec]
  intro j
  have h := h_holds j
  simpa [routePairs, circuit_norm, explicit_provable_type,
    ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using h

theorem routedMul_completeness {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    Completeness (ZMod Code.pGold) (routedMulMain r) (fun _ => True) := by
  circuit_proof_start [routedMulMain, E3.Mul]

def routedMulCircuit {n k : Nat} (r : Vector (Fin n × Fin n) k) :
    FormalCircuit (ZMod Code.pGold) (GuardArray n) (ProvableVector Ext k) where
  main := routedMulMain r
  Spec := RoutedProduct r
  soundness := routedMul_soundness r
  completeness := routedMul_completeness r

/-- Exact `p / J`, `p % J` order of upstream `tieRight`. -/
def rightRoutes (J k : Nat) [NeZero J] : Vector (Fin (k + J) × Fin (k + J)) (J * k) :=
  Vector.ofFn fun p =>
    let hc : p.val / J < k := (Nat.div_lt_iff_lt_mul (NeZero.pos J)).2
      (by simpa [Nat.mul_comm] using p.isLt)
    (⟨p.val / J, by omega⟩, ⟨k + p.val % J, Nat.add_lt_add_left
      (Nat.mod_lt _ (NeZero.pos J)) k⟩)

def rightInput {J k : Nat} (lo : Vector (Ext (ZMod Code.pGold)) J)
    (gam : Vector (Ext (ZMod Code.pGold)) k) : GuardArray (k + J) (ZMod Code.pGold) :=
  ⟨gam ++ lo⟩

theorem right_div_lt {J k : Nat} [NeZero J] (p : Fin (J * k)) : p.val / J < k :=
  (Nat.div_lt_iff_lt_mul (NeZero.pos J)).2 (by simpa [Nat.mul_comm] using p.isLt)

set_option maxHeartbeats 200000 in
theorem right_product {J k : Nat} [NeZero J]
    (lo : Vector (Ext (ZMod Code.pGold)) J) (gam : Vector (Ext (ZMod Code.pGold)) k)
    (o : Vector (Ext (ZMod Code.pGold)) (J * k))
    (h : RoutedProduct (rightRoutes J k) (rightInput lo gam) o) (p : Fin (J * k)) :
    OnBytes.Slice.ofE (toE o[p]) = Fmt.Fld.two.mulE
      (OnBytes.Slice.ofE (toE (gam[p.val / J]'(right_div_lt p))))
      (OnBytes.Slice.ofE (toE (lo[p.val % J]'(Nat.mod_lt _ (NeZero.pos J))))) := by
  have hp := h p
  have hc : p.val / J < k := (Nat.div_lt_iff_lt_mul (NeZero.pos J)).2
    (by simpa [Nat.mul_comm] using p.isLt)
  have hm : p.val % J < J := Nat.mod_lt _ (NeZero.pos J)
  simp [rightRoutes, rightInput, hc, show ¬k + p.val % J < k by omega] at hp
  exact E3.mul_words (i := ⟨gam[p.val / J], lo[p.val % J]⟩) hp

end FlashVerify.Lane.Lookup.K8Claims
