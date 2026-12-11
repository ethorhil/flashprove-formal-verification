import FlashVerify.Lane.Prox.RecordFrontPadList

namespace FlashVerify.Lane.Prox.RecordFront

open FlashVerify.E3 PartState Record

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gateShape {F : Type} [Mul F] (enabled : F) (s : ShapeCells F) : ShapeCells F :=
  ⟨enabled * s.code, enabled * s.mainRows, enabled * s.mainDeg,
    enabled * s.maskRows, enabled * s.maskCode, enabled * s.answers⟩

def gatePad {n : Nat} (enabled : F P) (i : PadInput n (F P)) : PadInput n (F P) :=
  ⟨i.guard, gateShape enabled i.shape, enabled * i.count, i.data⟩

def guardPadSpec {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P)) : Prop :=
  publicNatSmall (codeLengths codes.base) ∧ publicNatSmall (codeLengths codes.mask) ∧
  (i.guard ≠ 0 → padShapeSmall codes i.shape ∧ padOk codes i)

theorem gatePad_one {n : Nat} (i : PadInput n (F P)) : gatePad 1 i = i := by
  cases i
  simp [gatePad, gateShape]

theorem gatePad_zero {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P))
    (hb : publicNatSmall (codeLengths codes.base))
    (hz : publicNatSmall (codeLengths codes.mask)) :
    padShapeSmall codes (gatePad 0 i).shape ∧ padOk codes (gatePad 0 i) := by
  constructor
  · refine ⟨hb, hz, ?_, ?_, ?_⟩ <;>
      simp [gatePad, gateShape, shapeAbs, padRows, padEach]
  · apply (padOk_iff codes (gatePad 0 i)).mpr
    simp [gatePad, gateShape, shapeAbs]

theorem guardPad_value {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P))
    (absent : F P) (ha : absent = if i.guard = 0 then 1 else 0)
    (hs : padShapeSmall codes (gatePad (1 - absent) i).shape ∧
      padOk codes (gatePad (1 - absent) i)) : guardPadSpec codes i := by
  refine ⟨hs.1.1, hs.1.2.1, ?_⟩
  intro hg
  simpa only [ha, if_neg hg, sub_zero, gatePad_one] using hs

theorem guardPad_reverse {n : Nat} (codes : OnBytes.Codes) (i : PadInput n (F P))
    (absent : F P) (ha : absent = if i.guard = 0 then 1 else 0)
    (hs : guardPadSpec codes i) :
    padShapeSmall codes (gatePad (1 - absent) i).shape ∧
      padOk codes (gatePad (1 - absent) i) := by
  by_cases hg : i.guard = 0
  · simpa only [ha, if_pos hg, sub_self] using gatePad_zero codes i hs.1 hs.2.1
  · simpa only [ha, if_neg hg, sub_zero, gatePad_one] using hs.2.2 hg

def guardPadMain (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P)
    (i : Var (PadInput n) (F P)) : Circuit (F P) Unit := do
  let absent ← Gadgets.IsZeroField.circuit i.guard
  padList codes n hn hb hz
    ⟨i.guard, gateShape (1 - absent) i.shape, (1 - absent) * i.count, i.data⟩

instance guardPadElaborated (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    ElaboratedCircuit (F P) (PadInput n) unit (guardPadMain codes n hn hb hz) := by
  elaborate_circuit

theorem guardPad_soundness (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Soundness (F P) (guardPadMain codes n hn hb hz) (fun _ => True)
      (guardPadSpec codes) := by
  circuit_proof_start [guardPadMain, Gadgets.IsZeroField.circuit, padList, gateShape]
  obtain ⟨ha, hs⟩ := h_holds
  exact guardPad_value codes
    ⟨input_guard,
      ⟨input_shape_code, input_shape_mainRows, input_shape_mainDeg, input_shape_maskRows,
        input_shape_maskCode, input_shape_answers⟩, input_count, input_data⟩ _ ha hs

theorem guardPad_completeness (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion.Completeness (F P) (guardPadMain codes n hn hb hz) (fun _ => True)
      (guardPadSpec codes) := by
  circuit_proof_start [guardPadMain, Gadgets.IsZeroField.circuit, padList, gateShape]
  exact guardPad_reverse codes
    ⟨input_guard,
      ⟨input_shape_code, input_shape_mainRows, input_shape_mainDeg, input_shape_maskRows,
        input_shape_maskCode, input_shape_answers⟩, input_count, input_data⟩ _ h_env h_spec

def guardPad (codes : OnBytes.Codes) (n : Nat) (hn : n < P)
    (hb : codes.base.size < P) (hz : codes.mask.size < P) :
    FormalAssertion (F P) (PadInput n) where
  main := guardPadMain codes n hn hb hz
  Spec := guardPadSpec codes
  soundness := guardPad_soundness codes n hn hb hz
  completeness := guardPad_completeness codes n hn hb hz

end FlashVerify.Lane.Prox.RecordFront
