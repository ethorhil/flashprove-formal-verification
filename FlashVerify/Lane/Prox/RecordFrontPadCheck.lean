import FlashVerify.Lane.Prox.RecordFrontPad

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

structure PadStep (F : Type) where
  guard : F
  part : F
  index : F
  mask : F
  want : F
deriving ProvableStruct

def padStepSpec (i : PadStep (F P)) : Prop :=
  i.guard ≠ 0 → (if i.part = 1 then (1 : F P) else 0) = i.mask ∧ i.index = i.want

def padStepMain (i : Var PadStep (F P)) : Circuit (F P) Unit := do
  let mask ← Gadgets.IsZeroField.circuit (i.part - 1)
  i.guard * (mask - i.mask) === 0
  i.guard * (i.index - i.want) === 0

instance padStepElaborated : ElaboratedCircuit (F P) PadStep unit padStepMain := by
  elaborate_circuit

theorem padStep_soundness : FormalAssertion.Soundness (F P) padStepMain
    (fun _ => True) padStepSpec := by
  circuit_proof_start [padStepMain, Gadgets.IsZeroField.circuit]
  obtain ⟨hm, hp, hi⟩ := h_holds
  change input_guard ≠ 0 → _
  intro hg
  refine ⟨?_, sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hg)⟩
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hg)
  rw [hm] at he
  simpa only [sub_eq_zero] using he

theorem padStep_completeness : FormalAssertion.Completeness (F P) padStepMain
    (fun _ => True) padStepSpec := by
  circuit_proof_start [padStepMain, Gadgets.IsZeroField.circuit]
  rw [h_env]
  by_cases hg : input_guard = 0
  · simp [hg]
  · have hs := h_spec hg
    change (if input_part = 1 then (1 : F P) else 0) = input_mask ∧
      input_index = input_want at hs
    simpa only [sub_eq_zero, hs.1, hs.2, sub_self, mul_zero, and_self] using
      (show True from trivial)

def padStep : FormalAssertion (F P) PadStep where
  main := padStepMain
  Spec := padStepSpec
  soundness := padStep_soundness
  completeness := padStep_completeness

def codeLengths (codes : Array OnBytes.Code) : Vector Nat codes.size :=
  ⟨codes.map (·.ell), by simp⟩

theorem codeLengths_getD (codes : Array OnBytes.Code) (index : Nat) :
    (codeLengths codes).toList.getD index 0 = (codes.getD index default).ell := by
  by_cases hi : index < codes.size
  · simp [codeLengths, Array.getD, List.getD_eq_getElem?_getD, hi]
  · simp [codeLengths, Array.getD, List.getD_eq_getElem?_getD, hi]
    rfl

structure PadInput (pads : Nat) (F : Type) where
  guard : F
  shape : ShapeCells F
  count : F
  data : Vector (PadCells F) pads
deriving ProvableStruct

def padAbs {pads : Nat} (i : PadInput pads (F P)) : List (OnBytes.Part × Nat) :=
  (i.data.toList.take i.count.val).map fun p => (part p.part, p.index.val)

def padOk {pads : Nat} (codes : OnBytes.Codes) (i : PadInput pads (F P)) : Prop :=
  (VerifiableInference.Desc.Own.padMade codes (shapeAbs i.shape)).map
    (fun ps => ps.map fun p => (p.part, p.index)) = some (padAbs i)

def padInputOf {w : FrontSize} {F : Type} (guard : F) (o : FrontOracleCells w F) :
    PadInput w.pads F := ⟨guard, o.shape, o.padCount, o.pads⟩

theorem padOk_front {w : FrontSize} (codes : OnBytes.Codes) (frame : OnBytes.Oracle)
    (o : FrontOracleCells w (F P)) (guard : F P)
    (h : padOk codes (padInputOf guard o)) :
    (match VerifiableInference.Desc.Own.padMade codes (frontOracleAbs frame o).shape with
    | none => false
    | some ps => (frontOracleAbs frame o).pad == ps.map fun p => (p.part, p.index)) = true := by
  unfold padOk at h
  cases hp : VerifiableInference.Desc.Own.padMade codes (shapeAbs o.shape) with
  | none => simp [padInputOf, hp] at h
  | some ps =>
    simp only [padInputOf, hp, Option.map_some, Option.some.injEq] at h
    simp only [frontOracleAbs, hp, beq_iff_eq]
    exact h.symm

end FlashVerify.Lane.Prox.RecordFront
