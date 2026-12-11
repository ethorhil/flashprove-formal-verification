import FlashVerify.Lane.Prox.RecordSelect

/-! Small assertion boundaries for row scans.  Their proofs never normalize
the coefficient evaluator inside a scan. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem vector_get_fin {α : Type} {n : Nat} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val]'i.isLt := rfl

structure GatedExt (F : Type) where
  enabled : F
  value : Ext F
deriving ProvableStruct

def gatedZeroMain (i : Var GatedExt (F P)) : Circuit (F P) Unit := do
  i.enabled * i.value.c0 === 0
  i.enabled * i.value.c1 === 0
  i.enabled * i.value.c2 === 0

instance gatedZeroElaborated : ElaboratedCircuit (F P) GatedExt unit gatedZeroMain := by
  elaborate_circuit

theorem gatedZero_soundness :
    GeneralFormalCircuit.Soundness (Input := GatedExt) (Output := unit)
      (F P) gatedZeroMain (fun _ _ => True)
      (fun i _ _ => i.enabled = 1 → toE i.value = 0) := by
  circuit_proof_start [gatedZeroMain]
  intro h
  simp only [h, one_mul] at h_holds
  exact Code.Cubic.ext h_holds.1 h_holds.2.1 h_holds.2.2

theorem gatedZero_completeness :
    GeneralFormalCircuit.Completeness (Input := GatedExt) (Output := unit)
      (F P) gatedZeroMain
      (fun i _ _ => IsBool i.enabled ∧ (i.enabled = 1 → toE i.value = 0))
      (fun _ _ _ => True) := by
  circuit_proof_start [gatedZeroMain]
  rcases h_assumptions.1 with h | h
  · simp [h]
  · have hz := h_assumptions.2 h
    have h0 := congrArg Code.Cubic.c0 hz
    have h1 := congrArg Code.Cubic.c1 hz
    have h2 := congrArg Code.Cubic.c2 hz
    simpa only [toE, h, one_mul] using And.intro h0 (And.intro h1 h2)

def gatedZero : GeneralFormalCircuit (F P) GatedExt unit where
  main := gatedZeroMain
  Spec i _ _ := i.enabled = 1 → toE i.value = 0
  ProverAssumptions i _ _ := IsBool i.enabled ∧ (i.enabled = 1 → toE i.value = 0)
  soundness := gatedZero_soundness
  completeness := gatedZero_completeness

section Computed
variable {I : TypeMap} [ProvableType I]

def computedZeroMain (C : GeneralFormalCircuit (F P) I Ext)
    (i : Var (ProvablePair field I) (F P)) : Circuit (F P) Unit := do
  let v ← C i.2
  gatedZero ⟨i.1, v⟩

instance computedZeroElaborated (C : GeneralFormalCircuit (F P) I Ext) :
    ElaboratedCircuit (F P) (ProvablePair field I) unit (computedZeroMain C) := by
  elaborate_circuit_with {
    localLength i := C.localLength i.2
    channelsWithGuarantees := C.channelsWithGuarantees
    output _ _ := () }
    using (by
      refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro i
        simp only [computedZeroMain, gatedZero, circuit_norm]
        rfl
      · simp only [computedZeroMain, gatedZero, circuit_norm]
        exact fun _ h => h)

theorem computedZero_soundness (C : GeneralFormalCircuit (F P) I Ext) :
    GeneralFormalCircuit.Soundness (Input := ProvablePair field I) (Output := unit)
      (F P) (computedZeroMain C) (fun i d => C.Assumptions i.2 d)
      (fun i _ d => i.1 = 1 → C.Spec i.2 ⟨0, 0, 0⟩ d) := by
  circuit_proof_start [computedZeroMain, gatedZero]
  have heval := congrArg Prod.fst h_input
  have hival := congrArg Prod.snd h_input
  dsimp only at heval hival
  simp only [← heval, ← hival] at h_assumptions ⊢
  obtain ⟨hc, hz⟩ := h_holds
  refine ⟨?_, Or.inr h_assumptions⟩
  intro he
  have hzero := hz he
  have h0 := congrArg Code.Cubic.c0 hzero
  have h1 := congrArg Code.Cubic.c1 hzero
  have h2 := congrArg Code.Cubic.c2 hzero
  simp only [toE] at h0 h1 h2
  have hv : ProvableStruct.eval env (C.output input_var.2 i₀) = (⟨0, 0, 0⟩ : Ext (F P)) := by
    cases hvv : ProvableStruct.eval env (C.output input_var.2 i₀) with
    | mk a b c =>
      rw [hvv] at h0 h1 h2
      dsimp only at h0 h1 h2
      simp only [h0, h1, h2]
      rfl
  simpa only [hv] using hc h_assumptions

theorem computedZero_completeness (C : GeneralFormalCircuit (F P) I Ext) :
    GeneralFormalCircuit.Completeness (Input := ProvablePair field I) (Output := unit)
      (F P) (computedZeroMain C)
      (fun i d hint => C.ProverAssumptions i.2 d hint ∧ C.Assumptions i.2 d ∧
        IsBool i.1 ∧ ∀ v, C.Spec i.2 v d → i.1 = 1 → toE v = 0)
      (fun _ _ _ => True) := by
  circuit_proof_start [computedZeroMain, gatedZero]
  have heval := congrArg Prod.fst h_input
  have hival := congrArg Prod.snd h_input
  dsimp only at heval hival
  simp only [← heval, ← hival] at h_assumptions
  refine ⟨h_assumptions.1, h_assumptions.2.2.1, ?_⟩
  exact h_assumptions.2.2.2 _ ((h_env.1 h_assumptions.1).1 h_assumptions.2.1)

def computedZero (C : GeneralFormalCircuit (F P) I Ext) :
    GeneralFormalCircuit (F P) (ProvablePair field I) unit where
  main := computedZeroMain C
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by simp only [computedZeroMain, gatedZero, circuit_norm]
  Assumptions i d := C.Assumptions i.2 d
  Spec i _ d := i.1 = 1 → C.Spec i.2 ⟨0, 0, 0⟩ d
  ProverAssumptions i d hint := C.ProverAssumptions i.2 d hint ∧ C.Assumptions i.2 d ∧
    IsBool i.1 ∧ ∀ v, C.Spec i.2 v d → i.1 = 1 → toE v = 0
  soundness := computedZero_soundness C
  completeness := computedZero_completeness C
end Computed

section Scan
variable {I : TypeMap} [ProvableType I]

def assertionScanMain (n : Nat) (C : GeneralFormalCircuit (F P) I unit)
    (constant : Circuit.ConstantLength (fun x : Var I (F P) => C x))
    (i : Var (ProvableVector I n) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach i (fun x => C x) constant

instance assertionScanElaborated (n : Nat) (C : GeneralFormalCircuit (F P) I unit)
    (constant : Circuit.ConstantLength (fun x : Var I (F P) => C x)) :
    ElaboratedCircuit (F P) (ProvableVector I n) unit (assertionScanMain n C constant) := by
  elaborate_circuit_with {
    localLength _ := n * C.localLength default
    channelsWithGuarantees := C.channelsWithGuarantees
    output _ _ := () }
    using (by
      refine ⟨?_, fun _ _ => rfl, ?_⟩
      · intro i
        simp only [assertionScanMain, circuit_norm]
        rfl
      · intro channel hc
        simp only [assertionScanMain, circuit_norm, List.mem_flatten, List.mem_ofFn] at hc
        obtain ⟨l, ⟨k, rfl⟩, hc⟩ := hc
        exact hc)

theorem assertionScan_soundness (n : Nat) (C : GeneralFormalCircuit (F P) I unit)
    (constant : Circuit.ConstantLength (fun x : Var I (F P) => C x)) :
    GeneralFormalCircuit.Soundness (Input := ProvableVector I n) (Output := unit)
      (F P) (assertionScanMain n C constant) (fun i d => ∀ k : Fin n, C.Assumptions i[k] d)
      (fun i _ d => ∀ k : Fin n, C.Spec i[k] () d) := by
  circuit_proof_start [assertionScanMain]
  have hread (k : Fin n) : eval env input_var[k] = input[k] := by
    simpa only [Fin.getElem_fin, eval_vector] using
      (getElem_eval_vector env input_var k.val k.isLt).trans
        (congrArg (fun xs => xs[k]) h_input)
  constructor
  · intro k
    simpa only [← Fin.getElem_fin, hread k] using
      h_holds k (by simpa only [← Fin.getElem_fin, hread k] using h_assumptions k)
  · intro k
    exact Or.inr (by simpa only [← Fin.getElem_fin, hread k] using h_assumptions k)

theorem assertionScan_completeness (n : Nat) (C : GeneralFormalCircuit (F P) I unit)
    (constant : Circuit.ConstantLength (fun x : Var I (F P) => C x)) :
    GeneralFormalCircuit.Completeness (Input := ProvableVector I n) (Output := unit)
      (F P) (assertionScanMain n C constant)
      (fun i d hint => ∀ k : Fin n, C.ProverAssumptions i[k] d hint)
      (fun _ _ _ => True) := by
  circuit_proof_start [assertionScanMain]
  intro k
  have hread := getElem_eval_vector env.toEnvironment input_var k.val k.isLt
  rw [h_input] at hread
  simpa only [Fin.getElem_fin, ← hread] using h_assumptions k

def assertionScan (n : Nat) (C : GeneralFormalCircuit (F P) I unit)
    (constant : Circuit.ConstantLength (fun x : Var I (F P) => C x)) :
    GeneralFormalCircuit (F P) (ProvableVector I n) unit where
  main := assertionScanMain n C constant
  channelsWithRequirements := C.channelsWithRequirements
  requirementsChannelsLawful := by
    simp only [assertionScanMain, circuit_norm]
    intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hl
    simpa only [← hk] using hx
  Assumptions i d := ∀ k : Fin n, C.Assumptions i[k] d
  Spec i _ d := ∀ k : Fin n, C.Spec i[k] () d
  ProverAssumptions i d hint := ∀ k : Fin n, C.ProverAssumptions i[k] d hint
  soundness := assertionScan_soundness n C constant
  completeness := assertionScan_completeness n C constant
end Scan

end FlashVerify.Lane.Prox.Record
