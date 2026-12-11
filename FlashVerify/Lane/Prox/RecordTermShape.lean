import FlashVerify.Lane.Prox.RecordPlaceFits

namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure TermShapeInput (w : RowContextSize) (p d v : Nat) (F : Type) where
  enabled : F
  context : RowContextCells w F
  group : RowGroupCells w.members F
  term : TermCells p d v F
deriving ProvableStruct

def termPlaceView {w : RowContextSize} {p d v : Nat} {F : Type} [Zero F] [One F]
    (i : TermShapeInput w p d v F) : PlaceFitsInput w F :=
  ⟨i.enabled, i.context, i.group, i.term.oracle, i.term.part, 1, i.term.tensor.pairCount, 0⟩

theorem termPlaceView_eval {w : RowContextSize} {p d v : Nat} (env : Environment (F P))
    (i : TermShapeInput w p d v (Expression (F P))) :
    ProvableStruct.eval env (termPlaceView i) = termPlaceView (ProvableStruct.eval env i) := by
  cases i
  simp only [termPlaceView, circuit_norm]

def termShapeMain (w : RowContextSize) (p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1)
    (i : Var (TermShapeInput w p d v) (F P)) : Circuit (F P) Unit := do
  let n ← prefixCount p (by have := record_pow_lt 32 (by omega); omega) i.term.tensor.pairCount
  i.enabled * (i.term.tensor.pairCount - n) === 0
  tensorOrder p d v hp hd hv ⟨i.enabled, i.term.tensor⟩
  let _ ← placeFits w hb hm ho hn (termPlaceView i)
  return ()

instance termShapeElaborated (w : RowContextSize) (p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    ElaboratedCircuit (F P) (TermShapeInput w p d v) unit
      (termShapeMain w p d v hb hm ho hn hp hd hv) := by
  elaborate_circuit

def termShapeSpec {w : RowContextSize} {p d v : Nat} (i : TermShapeInput w p d v (F P)) : Prop :=
  i.enabled = 1 →
    (Own.tensorInOrder (tensorAbs i.term.tensor) &&
      Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group) i.term.oracle.val
        (part i.term.part) (tensorAbs i.term.tensor).vars 0) = true

theorem termShape_soundness (w : RowContextSize) (p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Soundness (Input := TermShapeInput w p d v) (Output := unit) (F P)
      (termShapeMain w p d v hb hm ho hn hp hd hv) (fun _ _ => True)
      (fun i _ _ => termShapeSpec i) := by
  circuit_proof_start [termShapeMain, prefixCount, tensorOrder, placeFits, termPlaceView_eval]
  obtain ⟨hn, hcount, horder, hplace⟩ := h_holds
  simp only [termPlaceView, circuit_norm, h_input] at hplace
  intro he
  change input_enabled = 1 at he
  obtain ⟨hbits, hfit, hvars⟩ := hplace he
  have hdims := hvars rfl
  dsimp only at hdims
  rw [he, one_mul, sub_eq_zero] at hcount
  have hcn := congrArg ZMod.val (hcount.trans hn)
  have hP := record_pow_lt 32 (by omega)
  have hcap : min input_term_tensor_pairCount.val p < P := by omega
  rw [ZMod.val_natCast_of_lt hcap] at hcn
  simp only [Bool.and_eq_true]
  refine ⟨horder he, ?_⟩
  simpa only [tensorAbs, OnBytes.Tensor.vars, List.length_map, List.length_take,
    Vector.length_toList, ← hdims, ← hcn, ZMod.val_zero] using hfit

def termShapeHonest {w : RowContextSize} {p d v : Nat} (i : TermShapeInput w p d v (F P)) : Prop :=
  IsBool i.enabled ∧ (i.enabled = 1 → i.term.tensor.pairCount.val ≤ p) ∧
  tensorOrderHonest (⟨i.enabled, i.term.tensor⟩ : TensorOrderInput p d v (F P)) ∧
  placeFitsHonest (termPlaceView i)

theorem termShape_completeness (w : RowContextSize) (p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit.Completeness (Input := TermShapeInput w p d v) (Output := unit) (F P)
      (termShapeMain w p d v hb hm ho hn hp hd hv)
      (fun i _ _ => termShapeHonest i) (fun _ _ _ => True) := by
  circuit_proof_start [termShapeMain, prefixCount, tensorOrder, placeFits, termPlaceView_eval]
  refine ⟨?_, h_assumptions.2.2.1, ?_⟩
  · have hb := h_assumptions.1
    change IsBool input_enabled at hb
    rcases hb with hz | hone
    · simp [hz]
    · have hc := h_assumptions.2.1 hone
      change input_term_tensor_pairCount.val ≤ p at hc
      rw [h_env.1, Nat.min_eq_left hc, ZMod.natCast_zmod_val]
      simp
  · simpa only [termPlaceView, circuit_norm, h_input] using h_assumptions.2.2.2

def termShape (w : RowContextSize) (p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (TermShapeInput w p d v) unit where
  main := termShapeMain w p d v hb hm ho hn hp hd hv
  Spec i _ _ := termShapeSpec i
  ProverAssumptions i _ _ := termShapeHonest i
  soundness := termShape_soundness w p d v hb hm ho hn hp hd hv
  completeness := termShape_completeness w p d v hb hm ho hn hp hd hv

structure SingleShapeInput (w : RowContextSize) (F : Type) where
  enabled : F
  context : RowContextCells w F
  group : RowGroupCells w.members F
  single : SingleCells F
deriving ProvableStruct

def singlePlaceView {w : RowContextSize} {F : Type} [Zero F] (i : SingleShapeInput w F) :
    PlaceFitsInput w F :=
  ⟨i.enabled, i.context, i.group, i.single.oracle, i.single.part, 0, 0, i.single.index⟩

theorem singlePlaceView_eval {w : RowContextSize} (env : Environment (F P))
    (i : SingleShapeInput w (Expression (F P))) :
    ProvableStruct.eval env (singlePlaceView i) = singlePlaceView (ProvableStruct.eval env i) := by
  cases i
  simp only [singlePlaceView, circuit_norm]

def singleShapeMain (w : RowContextSize)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (i : Var (SingleShapeInput w) (F P)) : Circuit (F P) Unit := do
  let _ ← placeFits w hb hm ho hn (singlePlaceView i)
  return ()

instance singleShapeElaborated (w : RowContextSize)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    ElaboratedCircuit (F P) (SingleShapeInput w) unit (singleShapeMain w hb hm ho hn) := by
  elaborate_circuit

def singleShapeSpec {w : RowContextSize} (i : SingleShapeInput w (F P)) : Prop :=
  i.enabled = 1 → Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group)
    i.single.oracle.val (part i.single.part)
    ((rowStatementAbs i.context).tableBits i.single.oracle.val (part i.single.part)) i.single.index.val = true

theorem singleShape_soundness (w : RowContextSize)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit.Soundness (Input := SingleShapeInput w) (Output := unit) (F P)
      (singleShapeMain w hb hm ho hn) (fun _ _ => True) (fun i _ _ => singleShapeSpec i) := by
  circuit_proof_start [singleShapeMain, placeFits, singlePlaceView_eval]
  simp only [singlePlaceView, circuit_norm, h_input] at h_holds
  intro he
  obtain ⟨hbits, hfit, _⟩ := h_holds he
  simpa only [hbits] using hfit

theorem singleShape_completeness (w : RowContextSize)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit.Completeness (Input := SingleShapeInput w) (Output := unit) (F P)
      (singleShapeMain w hb hm ho hn)
      (fun i _ _ => placeFitsHonest (singlePlaceView i)) (fun _ _ _ => True) := by
  circuit_proof_start [singleShapeMain, placeFits, singlePlaceView_eval]
  simpa only [singlePlaceView, circuit_norm, h_input] using h_assumptions

def singleShape (w : RowContextSize)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    GeneralFormalCircuit (F P) (SingleShapeInput w) unit where
  main := singleShapeMain w hb hm ho hn
  Spec i _ _ := singleShapeSpec i
  ProverAssumptions i _ _ := placeFitsHonest (singlePlaceView i)
  soundness := singleShape_soundness w hb hm ho hn
  completeness := singleShape_completeness w hb hm ho hn
end FlashVerify.Lane.Prox.Record
