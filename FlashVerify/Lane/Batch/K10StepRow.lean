import FlashVerify.Lane.Batch.K10ChunkSound
import FlashVerify.Leaf.Hash

/-!
# K10-C: chunk D's concrete step row

One `GeneralFormalCircuit` that lays every gadget `K10ChunkSound.StepDuty` names, and the proofs of
`StepDuty` and `stepA` for it, so that `kindD`/`soundnessD` run on a concrete `step`
(`soundnessD_row`).

**Layout** (offsets are the order of the sub-circuits in `stepMain`; every gadget reads cells the
row already has, so the only new cells are the gadgets' own local cells):

* input `KX (relE …).Cells VC`: the entry cut and, as the hint `a.h`, the step's round-view cells
  (`VC`, read by `rv`);
* `zeroC` on the phase cell `a.x.2` (0 cells);
* `K10ShapeRow.shapeC Q m`, `K10RowIn.groupC m` and the item list `itemsC m (itemsK K)` on the
  carried view cells `a.x.1.1.2` (`viewCells`);
* `K10Vals.FoldRow` on the **constant** fold cells `foldVals K` (the plan's operand tests `K.fold`);
* `handleC (handleOf (rowConst K))` on the 8 handle cells `a.x.1.1.1.2`: a comparison with the
  constant digest (0 cells, no hash);
* output (`outV`): core cells and rest copied, the hint's round-view cells copied into the exit's
  view cells, the handle and shape cells passed through, phase `1`.

The item cells are constants too (`itemsK K = (onesK K).map cellOf`: one item circuit per item of
the plan skeleton with every pair bit 1), laid beside the view cells' member ids and tables.

**Generic step** (`stepG`): the row is built over abstract gadgets (`SC GC IC FC HC ZC`), so its
soundness is a few lines; `stepRow` instantiates it. Combinators: `skipC`, `bothC`, `wrapC` (a
gadget on a map of the input).

**Side conditions** of the concrete row (all decidable on the plan constant, as `Bool`s or `Nat`
comparisons): `ConstOk Q.k Q.rows m`, `2 (m+1) < 2^32`, `(onesK K).all cellOkB` (numbers below `P`,
pair bits all set, at most 31 dense variables per tensor), `foldOkB K` (fold operands below `P`).
**Named hypothesis** `RvShaped Q rv` (the reading `rv` of the view cells gives `2 + k` rounds of
the right shapes): a property of the reading, not of any constraint; belongs to whoever fixes `VC`/`rv`
(chain composition 4.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10StepRow

open OnBytes
open VerifiableInference.Desc
open VerifiableInference.Desc.First.Close
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Kind KX StepIn EnIn ExIn Msg StepOK)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Lane.Batch.K10Cells (ShapeCells)
open FlashVerify.Lane.Batch.K10Wire (ItemCell ItemSpec ItemReads)
open FlashVerify.Lane.Batch.K10RowCheck (ItemV TenV RunV placeOf)
open FlashVerify.Lane.Batch.K10RowItems
open FlashVerify.Lane.Batch.K10RowIn (PlaceIn)
open FlashVerify.Lane.Batch.K10RowVals (RowK onesK CoversK rowConst KOk)
open ProofFile.Honest.K10.YesFree (ShapedAll)

theorem vc {a : ℕ} (h : a < P) : ((a : ℕ) : F P).val = a := ZMod.val_natCast_of_lt h

theorem p32 : 2 ^ 32 < P := FlashVerify.Transcript.Positions.pow_lt_P (le_refl 32)

/-! ## 1. Combinators -/

section Comb

variable {Y : TypeMap} [ProvableType Y]

/-- No cells, no constraints. -/
def skipMain (_ : Var Y (F P)) : Circuit (F P) Unit := pure ()

instance skipElab : ElaboratedCircuit (F P) Y unit (skipMain (Y := Y)) := by
  elaborate_circuit

def skipC : GeneralFormalCircuit (F P) Y unit where
  main := skipMain
  Spec _ _ _ := True
  soundness := by
    circuit_proof_start [skipMain]
  completeness := by
    circuit_proof_start [skipMain]

variable (A B : GeneralFormalCircuit (F P) Y unit)

/-- Two gadgets on the same cells. -/
def bothMain (y : Var Y (F P)) : Circuit (F P) Unit := do
  A y
  B y

instance bothElab : ElaboratedCircuit (F P) Y unit (bothMain A B) := by
  elaborate_circuit

def bothC : GeneralFormalCircuit (F P) Y unit where
  main := bothMain A B
  Assumptions y d := A.Assumptions y d ∧ B.Assumptions y d
  Spec y _ d := A.Spec y () d ∧ B.Spec y () d
  ProverAssumptions y d h := A.ProverAssumptions y d h ∧ B.ProverAssumptions y d h
  channelsWithRequirements := A.channelsWithRequirements ++ B.channelsWithRequirements
  soundness := by
    circuit_proof_start [bothMain]
    exact ⟨⟨h_holds.1 h_assumptions.1, h_holds.2 h_assumptions.2⟩, Or.inr h_assumptions.1,
      Or.inr h_assumptions.2⟩
  completeness := by
    circuit_proof_start [bothMain]
    exact h_assumptions

/-- A map of the input cells (`f`) with its reading on values (`g`). -/
structure InMap (Y I : TypeMap) [ProvableType Y] [ProvableType I] where
  f : Var Y (F P) → Var I (F P)
  g : Y (F P) → I (F P)
  hf : ∀ (env : Environment (F P)) (y : Var Y (F P)), eval env (f y) = g (eval env y)

variable {I : TypeMap} [ProvableType I] (G : GeneralFormalCircuit (F P) I unit) (w : InMap Y I)

/-- A gadget on a map of the input. -/
def wrapMain (y : Var Y (F P)) : Circuit (F P) Unit := G (w.f y)

instance wrapElab : ElaboratedCircuit (F P) Y unit (wrapMain G w) := by
  elaborate_circuit

def wrapC : GeneralFormalCircuit (F P) Y unit where
  main := wrapMain G w
  Assumptions y d := G.Assumptions (w.g y) d
  Spec y _ d := G.Spec (w.g y) () d
  ProverAssumptions y d h := G.ProverAssumptions (w.g y) d h
  channelsWithRequirements := G.channelsWithRequirements
  soundness := by
    circuit_proof_start [wrapMain]
    have e : eval env (w.f input_var) = w.g input := by rw [w.hf, h_input]
    first
      | (rw [e] at h_holds; exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩)
      | (simp only [e] at h_holds ⊢; exact ⟨h_holds h_assumptions, Or.inr h_assumptions⟩)
  completeness := by
    circuit_proof_start [wrapMain]
    rw [w.hf, h_input]
    exact h_assumptions

/-- A constant input (no cells read). -/
def constMap (x : I (F P)) : InMap Y I :=
  ⟨fun _ => ProvableType.const x, fun _ => x, fun _ _ => ProvableType.eval_const⟩

theorem skip_ll (y : Var Y (F P)) : (skipC (Y := Y)).localLength y = 0 := by
  rfl

theorem both_ll (y : Var Y (F P)) : (bothC A B).localLength y = A.localLength y + B.localLength y := by
  rfl

theorem wrap_ll (y : Var Y (F P)) : (wrapC G w).localLength y = G.localLength (w.f y) := by
  rfl

end Comb

/-! ## 2. Small gadgets: the phase cell is 0, the handle cells equal a constant -/

def zeroMain (x : Expression (F P)) : Circuit (F P) Unit := assertZero x

instance zeroElab : ElaboratedCircuit (F P) field unit zeroMain := by
  elaborate_circuit

def zeroC : GeneralFormalCircuit (F P) field unit where
  main := zeroMain
  Spec x _ _ := x = 0
  ProverAssumptions x _ _ := x = 0
  soundness := by
    circuit_proof_start [zeroMain]
    exact h_holds
  completeness := by
    circuit_proof_start [zeroMain]
    exact h_assumptions

def handleMain (W : K10RowCut.RowHandle (F P)) (x : Var K10RowCut.RowHandle (F P)) :
    Circuit (F P) Unit :=
  assertEquals (M := K10RowCut.RowHandle) x (ProvableType.const W)

instance handleElab (W : K10RowCut.RowHandle (F P)) :
    ElaboratedCircuit (F P) K10RowCut.RowHandle unit (handleMain W) := by
  elaborate_circuit

/-- **The handle comparison**: the 8 handle cells equal the constant `W` (no cells). -/
def handleC (W : K10RowCut.RowHandle (F P)) : GeneralFormalCircuit (F P) K10RowCut.RowHandle unit where
  main := handleMain W
  Spec x _ _ := x = W
  ProverAssumptions x _ _ := x = W
  soundness := by
    circuit_proof_start [handleMain]
    rw [← ProvableStruct.eval_eq_eval, ProvableType.eval_const] at h_holds
    exact congrArg K10RowCut.RowHandle.dig h_holds
  completeness := by
    circuit_proof_start [handleMain]
    rw [← ProvableStruct.eval_eq_eval, ProvableType.eval_const, h_assumptions]

theorem zero_ll (x : Var field (F P)) : zeroC.localLength x = 0 := by
  rfl

theorem handle_ll (W : K10RowCut.RowHandle (F P)) (x : Var K10RowCut.RowHandle (F P)) :
    (handleC W).localLength x = 0 := by
  rfl

/-! ## 3. The generic step row -/

theorem eval_fst {M N : TypeMap} [ProvableType M] [ProvableType N] (env : Environment (F P))
    (p : Var (ProvablePair M N) (F P)) : (eval env p).1 = eval env p.1 := by
  rw [CircuitType.eval_var_provablePair]

theorem eval_snd {M N : TypeMap} [ProvableType M] [ProvableType N] (env : Environment (F P))
    (p : Var (ProvablePair M N) (F P)) : (eval env p).2 = eval env p.2 := by
  rw [CircuitType.eval_var_provablePair]

theorem kx_eval {C H : TypeMap} [ProvableType C] [ProvableType H] (env : Environment (F P))
    (k : Expression (F P)) (x : C (Expression (F P))) (h : H (Expression (F P))) :
    ProvableStruct.eval env ({ k := k, x := x, h := h } : KX C H (Expression (F P))) =
      { k := Expression.eval env k, x := eval env x, h := eval env h } := by
  first
    | rfl
    | simp [circuit_norm]
    | simp [circuit_norm, explicit_provable_type]

/-- A sub-circuit's length through its elaborated instance. -/
theorem ell {I O : TypeMap} [ProvableType I] [ProvableType O] (G : GeneralFormalCircuit (F P) I O)
    (x : Var I (F P)) : G.elaborated.localLength x = G.localLength x := rfl

section Step

variable (CC : TypeMap) [ProvableType CC] (VC : TypeMap) [ProvableType VC] (n : ℕ)

/-- Chunk D's cut cells, spelled out (`K10OutCut.OCells`). -/
abbrev CT : TypeMap :=
  ProvablePair (ProvablePair (K10CoreView.CoreCells (K10RowCut.CoreH (K10OutCut.CO CC VC)) n)
    Serial.RestCut) field

/-- **The exit cells**: core copied, the hint's round-view cells, handle, shape and rest passed
through, phase `one`. -/
def outV {T : Type} (a : KX (CT CC VC n) VC T) (one : T) : CT CC VC n T :=
  (((((a.x.1.1.1.1.1, a.h), a.x.1.1.1.2), a.x.1.1.2), a.x.1.2), one)

variable {FI : TypeMap} [ProvableType FI]
  (ZC : GeneralFormalCircuit (F P) field unit)
  (SC GC IC : GeneralFormalCircuit (F P) (ShapeCells n) unit)
  (FC : GeneralFormalCircuit (F P) FI unit) (fv : FI (F P))
  (HC : GeneralFormalCircuit (F P) K10RowCut.RowHandle unit)

def stepMain (a : Var (KX (CT CC VC n) VC) (F P)) : Circuit (F P) (Var (CT CC VC n) (F P)) := do
  ZC a.x.2
  SC a.x.1.1.2
  GC a.x.1.1.2
  IC a.x.1.1.2
  FC (ProvableType.const fv)
  HC a.x.1.1.1.2
  return outV CC VC n a 1

instance stepElab : ElaboratedCircuit (F P) (KX (CT CC VC n) VC) (CT CC VC n)
    (stepMain CC VC n ZC SC GC IC FC fv HC) := by
  elaborate_circuit

def StepAssm (a : KX (CT CC VC n) VC (F P)) (d : ProverData (F P)) : Prop :=
  ZC.Assumptions a.x.2 d ∧ SC.Assumptions a.x.1.1.2 d ∧ GC.Assumptions a.x.1.1.2 d ∧
    IC.Assumptions a.x.1.1.2 d ∧ FC.Assumptions fv d ∧ HC.Assumptions a.x.1.1.1.2 d

/-- **What the row says**: each gadget's spec on its cells, and the exit cells. -/
def StepSpec (a : KX (CT CC VC n) VC (F P)) (o : CT CC VC n (F P)) (d : ProverData (F P)) :
    Prop :=
  ZC.Spec a.x.2 () d ∧ SC.Spec a.x.1.1.2 () d ∧ GC.Spec a.x.1.1.2 () d ∧
    IC.Spec a.x.1.1.2 () d ∧ FC.Spec fv () d ∧ HC.Spec a.x.1.1.1.2 () d ∧ o = outV CC VC n a 1

def StepPre (a : KX (CT CC VC n) VC (F P)) (d : ProverData (F P)) (h : ProverHint (F P)) : Prop :=
  ZC.ProverAssumptions a.x.2 d h ∧ SC.ProverAssumptions a.x.1.1.2 d h ∧
    GC.ProverAssumptions a.x.1.1.2 d h ∧ IC.ProverAssumptions a.x.1.1.2 d h ∧
    FC.ProverAssumptions fv d h ∧ HC.ProverAssumptions a.x.1.1.1.2 d h

set_option maxHeartbeats 1000000 in
theorem step_soundness :
    GeneralFormalCircuit.Soundness (F P) (stepMain CC VC n ZC SC GC IC FC fv HC)
      (StepAssm CC VC n ZC SC GC IC FC fv HC) (StepSpec CC VC n ZC SC GC IC FC fv HC) := by
  circuit_proof_start [stepMain, StepAssm, StepSpec, outV]
  rw [kx_eval] at h_input
  obtain ⟨-, hx, hh⟩ := FlashVerify.Pilot.ChunkVm.KX.mk.inj h_input
  have c2 : Expression.eval env input_var_x.2 = input_x.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env input_var_x)).trans
      (ProvableType.eval_field env _)).symm
  have cV : ProvableStruct.eval env input_var_x.1.1.2 = input_x.1.1.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.1.1.2) (CircuitType.eval_var_provablePair env input_var_x)).trans
      ((congrArg (fun z => z.1.2) (CircuitType.eval_var_provablePair env input_var_x.1)).trans
      ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env input_var_x.1.1)).trans
      (ProvableStruct.eval_eq_eval env _)))).symm
  have cH : ProvableStruct.eval env input_var_x.1.1.1.2 = input_x.1.1.1.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.1.1.1.2) (CircuitType.eval_var_provablePair env input_var_x)).trans
      ((congrArg (fun z => z.1.1.2) (CircuitType.eval_var_provablePair env input_var_x.1)).trans
      ((congrArg (fun z => z.1.2) (CircuitType.eval_var_provablePair env input_var_x.1.1)).trans
      ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env input_var_x.1.1.1)).trans
      (ProvableStruct.eval_eq_eval env _))))).symm
  have d1 : (eval env input_var_x).1.1.1.1.1 = eval env input_var_x.1.1.1.1.1 :=
    (congrArg (fun z => z.1.1.1.1.1) (CircuitType.eval_var_provablePair env input_var_x)).trans
      ((congrArg (fun z => z.1.1.1.1) (CircuitType.eval_var_provablePair env input_var_x.1)).trans
      ((congrArg (fun z => z.1.1.1) (CircuitType.eval_var_provablePair env input_var_x.1.1)).trans
      ((congrArg (fun z => z.1.1) (CircuitType.eval_var_provablePair env input_var_x.1.1.1)).trans
      (congrArg (fun z => z.1) (CircuitType.eval_var_provablePair env input_var_x.1.1.1.1)))))
  have d5 : (eval env input_var_x).1.2 = ProvableStruct.eval env input_var_x.1.2 :=
    (congrArg (fun z => z.1.2) (CircuitType.eval_var_provablePair env input_var_x)).trans
      ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env input_var_x.1)).trans
      (ProvableStruct.eval_eq_eval env _))
  rw [c2, cV, cH] at h_holds
  rw [c2, cV, cH]
  obtain ⟨hZ, hS, hG, hI, hF, hH⟩ := h_holds
  obtain ⟨aZ, aS, aG, aI, aF, aH⟩ := h_assumptions
  refine ⟨⟨hZ aZ, hS aS, hG aG, hI aI, hF aF, hH aH, ?_⟩, Or.inr aZ, Or.inr aS, Or.inr aG,
    Or.inr aI, Or.inr aF, Or.inr aH⟩
  rw [← hx, ← hh]
  exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.ext d1.symm rfl) rfl) rfl) d5.symm) rfl

set_option maxHeartbeats 1000000 in
theorem step_completeness :
    GeneralFormalCircuit.Completeness (F P) (stepMain CC VC n ZC SC GC IC FC fv HC)
      (StepPre CC VC n ZC SC GC IC FC fv HC) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, StepPre]
  rw [kx_eval] at h_input
  obtain ⟨-, hx, -⟩ := FlashVerify.Pilot.ChunkVm.KX.mk.inj h_input
  have c2 : Expression.eval env.toEnvironment input_var_x.2 = input_x.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x)).trans
      (ProvableType.eval_field env.toEnvironment _)).symm
  have cV : ProvableStruct.eval env.toEnvironment input_var_x.1.1.2 = input_x.1.1.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.1.1.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x)).trans
      ((congrArg (fun z => z.1.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x.1)).trans
      ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x.1.1)).trans
      (ProvableStruct.eval_eq_eval env.toEnvironment _)))).symm
  have cH : ProvableStruct.eval env.toEnvironment input_var_x.1.1.1.2 = input_x.1.1.1.2 := by
    rw [← hx]
    exact ((congrArg (fun z => z.1.1.1.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x)).trans
      ((congrArg (fun z => z.1.1.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x.1)).trans
      ((congrArg (fun z => z.1.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x.1.1)).trans
      ((congrArg (fun z => z.2) (CircuitType.eval_var_provablePair env.toEnvironment input_var_x.1.1.1)).trans
      (ProvableStruct.eval_eq_eval env.toEnvironment _))))).symm
  rw [c2, cV, cH]
  exact h_assumptions

/-- **The generic step row.** -/
def stepG : GeneralFormalCircuit (F P) (KX (CT CC VC n) VC) (CT CC VC n) where
  main := stepMain CC VC n ZC SC GC IC FC fv HC
  elaborated := stepElab CC VC n ZC SC GC IC FC fv HC
  Assumptions := StepAssm CC VC n ZC SC GC IC FC fv HC
  Spec := StepSpec CC VC n ZC SC GC IC FC fv HC
  ProverAssumptions := StepPre CC VC n ZC SC GC IC FC fv HC
  channelsWithRequirements := ZC.channelsWithRequirements ++ SC.channelsWithRequirements ++
    GC.channelsWithRequirements ++ IC.channelsWithRequirements ++ FC.channelsWithRequirements ++
    HC.channelsWithRequirements
  soundness := step_soundness CC VC n ZC SC GC IC FC fv HC
  completeness := step_completeness CC VC n ZC SC GC IC FC fv HC

theorem stepG_ll (a : Var (KX (CT CC VC n) VC) (F P)) :
    (stepG CC VC n ZC SC GC IC FC fv HC).localLength a =
      ZC.localLength a.x.2 + SC.localLength a.x.1.1.2 + GC.localLength a.x.1.1.2 +
        IC.localLength a.x.1.1.2 + FC.localLength (ProvableType.const fv) +
        HC.localLength a.x.1.1.1.2 := by
  first
    | rfl
    | (simp only [stepG, circuit_norm, ell]; omega)

end Step

/-! ## 4. The item cells: one item circuit per item of the plan skeleton -/

section Items

variable (m : ℕ)

/-- A summand's cells in the view cells' member ids and tables, the rest constants. -/
def placeV (y : Var (ShapeCells (m + 1)) (F P)) (o p vars index : F P) : Var (PlaceIn (m + 1)) (F P) :=
  ⟨.const o, .const p, .const vars, .const index, y.mems.id, y.tb.hasMain, y.tb.hasMask, y.tb.tbMain,
    y.tb.tbMask, y.tb.pwMain, y.tb.pwMask⟩

theorem eval_placeV (env : Environment (F P)) (y : Var (ShapeCells (m + 1)) (F P))
    (o p vars index : F P) :
    eval env (placeV m y o p vars index) = placeOf (eval env y) o p vars index := by
  obtain ⟨fr, st, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, ms,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ := y
  simp [placeV, placeOf, circuit_norm, explicit_provable_type]

def placeMap (o p vars index : F P) : InMap (ShapeCells (m + 1)) (PlaceIn (m + 1)) :=
  ⟨fun y => placeV m y o p vars index, fun y => placeOf y o p vars index,
    fun env y => eval_placeV m env y o p vars index⟩

def runV (y : Var (ShapeCells (m + 1)) (F P)) (o p first step size : F P) :
    Var (RunIn (m + 1)) (F P) :=
  ⟨.const o, .const p, .const first, .const step, .const size, y.mems.id, y.tb.hasMain,
    y.tb.hasMask, y.tb.tbMain, y.tb.tbMask, y.tb.pwMain, y.tb.pwMask⟩

theorem eval_runV (env : Environment (F P)) (y : Var (ShapeCells (m + 1)) (F P))
    (o p first step size : F P) :
    eval env (runV m y o p first step size) = K10RowCheck.runOf (eval env y) o p first step size := by
  obtain ⟨fr, st, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, ms,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ := y
  simp [runV, K10RowCheck.runOf, circuit_norm, explicit_provable_type]

def runMap (o p first step size : F P) : InMap (ShapeCells (m + 1)) (RunIn (m + 1)) :=
  ⟨fun y => runV m y o p first step size, fun y => K10RowCheck.runOf y o p first step size,
    fun env y => eval_runV m env y o p first step size⟩

/-- **One item cell's circuit**, on the view cells. -/
def itemC : ItemCell → GeneralFormalCircuit (F P) (ShapeCells (m + 1)) unit
  | .place cv o p vars index => wrapC (placeC m cv) (placeMap m o p vars index)
  | .place0 cv o p vars => wrapC (place0C m cv) (placeMap m o p vars 0)
  | .ten0 x => wrapC tenC0 (constMap x)
  | .tenD k x => wrapC (tenCD k) (constMap x)
  | .run o p first step size => wrapC (runC m) (runMap m o p first step size)

/-- **The item cells' circuits**, one after the other. -/
def itemsC : List ItemCell → GeneralFormalCircuit (F P) (ShapeCells (m + 1)) unit
  | [] => skipC
  | c :: cs => bothC (itemC m c) (itemsC cs)

/-- An item circuit's assumption (a plan constant). -/
def ItemA : ItemCell → Prop
  | .place .. => 2 * (m + 1) < 2 ^ 32
  | .place0 .. => 2 * (m + 1) < 2 ^ 32
  | .ten0 _ => True
  | .tenD k _ => k + 1 < 32
  | .run .. => 2 * (m + 1) < 2 ^ 32

theorem itemC_spec {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} :
    ∀ c : ItemCell, (itemC m c).Spec y () d → ItemSpec m y d c
  | .place .., h => h
  | .place0 .., h => h
  | .ten0 _, h => h
  | .tenD .., h => h
  | .run .., h => h

theorem itemC_assume {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} :
    ∀ c : ItemCell, ItemA m c → (itemC m c).Assumptions y d
  | .place .., h => h
  | .place0 .., h => h
  | .ten0 _, h => h
  | .tenD .., h => h
  | .run .., h => h

theorem itemsC_spec {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} :
    ∀ cs : List ItemCell, (itemsC m cs).Spec y () d → ∀ c ∈ cs, ItemSpec m y d c
  | [], _, c, hc => by simp at hc
  | c' :: cs, h, c, hc => by
    have h' : (itemC m c').Spec y () d ∧ (itemsC m cs).Spec y () d := h
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact itemC_spec m c h'.1
    · exact itemsC_spec cs h'.2 c hc'

theorem itemsC_assume {y : ShapeCells (m + 1) (F P)} {d : ProverData (F P)} :
    ∀ cs : List ItemCell, (∀ c ∈ cs, ItemA m c) → (itemsC m cs).Assumptions y d
  | [], _ => trivial
  | c :: cs, h =>
    ⟨itemC_assume m c (h c List.mem_cons_self),
      itemsC_assume cs (fun c' hc' => h c' (List.mem_cons_of_mem c hc'))⟩

/-- An item circuit's cells (the gadgets' measured lengths). -/
def itemLen : ItemCell → ℕ
  | .place .. => 2 * (m + 1) + 96
  | .place0 .. => 2 * (m + 1)
  | .ten0 _ => 6
  | .tenD k _ => 103 + (k + 1) * (k + 1)
  | .run .. => 2 * (m + 1) + 194

theorem itemC_ll (y : Var (ShapeCells (m + 1)) (F P)) :
    ∀ c : ItemCell, (itemC m c).localLength y = itemLen m c
  | .place cv o p vars index => by
    rw [itemC, wrap_ll]
    exact ((placeC m cv).base.localLength_eq _ 0).symm.trans (K10RowIn.place_length m cv _ 0)
  | .place0 cv o p vars => by
    rw [itemC, wrap_ll]
    exact ((place0C m cv).base.localLength_eq _ 0).symm.trans (place0_length m cv _ 0)
  | .ten0 x => by
    rw [itemC, wrap_ll]
    exact (tenC0.base.localLength_eq _ 0).symm.trans (ten0_length _ 0)
  | .tenD k x => by
    rw [itemC, wrap_ll]
    exact ((tenCD k).base.localLength_eq _ 0).symm.trans (tenD_length k _ 0)
  | .run o p first step size => by
    rw [itemC, wrap_ll]
    exact ((runC m).base.localLength_eq _ 0).symm.trans (run_length m _ 0)

theorem itemsC_ll (y : Var (ShapeCells (m + 1)) (F P)) :
    ∀ cs : List ItemCell, (itemsC m cs).localLength y = (cs.map (itemLen m)).sum
  | [] => skip_ll y
  | c :: cs => by
    rw [itemsC, both_ll, itemC_ll, itemsC_ll y cs, List.map_cons, List.sum_cons]

end Items

/-! ## 5. The plan's item cells and their read -/

/-- A summand's cells (`place0C` at index 0, else `placeC`). -/
def placeCell (o p : ℕ) (vars : Option ℕ) (index : ℕ) : ItemCell :=
  if index = 0 then .place0 vars.isSome (o : F P) (p : F P) ((vars.getD 0 : ℕ) : F P)
  else .place vars.isSome (o : F P) (p : F P) ((vars.getD 0 : ℕ) : F P) (index : F P)

/-- A tensor's cells (`tenC0` without dense variables, else `tenCD`, every pair bit 1). -/
def tenCell (t : TenV) : List ℕ → ItemCell
  | [] => .ten0 ⟨(t.vars : F P)⟩
  | d :: ds => .tenD ds.length ⟨(t.vars : F P), (t.first : F P), (t.vsize : F P),
      ⟨((d :: ds).map fun x : ℕ => ((x : ℕ) : F P)).toArray, by simp⟩, Vector.replicate (ds.length + 1) 1⟩

/-- **An item's cells** (constants). -/
def cellOf : ItemV → ItemCell
  | .place o p vars index => placeCell o p vars index
  | .ten t => tenCell t t.dense
  | .run w => .run (w.o : F P) (w.p : F P) (w.first : F P) (w.step : F P) (w.size : F P)

/-- **The plan's item cells**: one per item of the skeleton with every pair bit 1. -/
def itemsK (K : RowK) : List ItemCell := (onesK K).map cellOf

/-- The decidable side condition on an item: its numbers below `P`, its pair bits all set (one per
dense variable), at most 31 dense variables. -/
def cellOkB : ItemV → Bool
  | .place o p vars index =>
    decide (o < P) && decide (p < P) && decide (vars.getD 0 < P) && decide (index < P)
  | .ten t =>
    decide (t.vars < P) && decide (t.first < P) && decide (t.vsize < P) &&
      t.dense.all (fun d => decide (d < P)) &&
      decide (t.pairOk = List.replicate t.dense.length true) && decide (t.dense.length ≤ 31)
  | .run w =>
    decide (w.o < P) && decide (w.p < P) && decide (w.first < P) && decide (w.step < P) &&
      decide (w.size < P)

theorem vec_toList {α : Type} {n : ℕ} (v : Vector α n) :
    (List.finRange n).map (fun i => v[i]) = v.toList := by
  apply List.ext_getElem <;> simp

theorem map_val_cast : ∀ (l : List ℕ), (∀ x ∈ l, x < P) → l.map (fun x : ℕ => ((x : ℕ) : F P).val) = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.map_cons, vc (h x List.mem_cons_self),
      map_val_cast l (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem reads_place {o p index : ℕ} {vars : Option ℕ} (ho : o < P) (hp : p < P)
    (hv : vars.getD 0 < P) (hi : index < P) :
    ItemReads (placeCell o p vars index) (.place o p vars index) := by
  have ev : (if vars.isSome then some (((vars.getD 0 : ℕ) : F P)).val else none) = vars := by
    rcases vars with _ | v
    · rfl
    · have hv' : v < P := hv
      show some ((v : F P)).val = some v
      rw [vc hv']
  unfold placeCell
  split_ifs with h0
  · subst h0
    show ItemV.place o p vars 0 = ItemV.place ((o : ℕ) : F P).val ((p : ℕ) : F P).val
      (if vars.isSome then some (((vars.getD 0 : ℕ) : F P)).val else none) 0
    rw [vc ho, vc hp, ev]
  · show ItemV.place o p vars index = ItemV.place ((o : ℕ) : F P).val ((p : ℕ) : F P).val
      (if vars.isSome then some (((vars.getD 0 : ℕ) : F P)).val else none) ((index : ℕ) : F P).val
    rw [vc ho, vc hp, ev, vc hi]

theorem dense_eq (l : List ℕ) (hl : ∀ x ∈ l, x < P) (n : ℕ) (v : Vector (F P) n)
    (hv : v.toList = l.map fun x : ℕ => ((x : ℕ) : F P)) :
    (List.finRange n).map (fun i => (v[i]).val) = l := by
  have e : (List.finRange n).map (fun i => (v[i]).val) =
      ((List.finRange n).map fun i => v[i]).map ZMod.val := by
    rw [List.map_map]
    rfl
  rw [e, vec_toList, hv, List.map_map]
  exact map_val_cast l hl

theorem pair_ones (n : ℕ) :
    (List.finRange n).map (fun i => decide ((Vector.replicate n (1 : F P))[i] = 1)) =
      List.replicate n true := by
  apply List.ext_getElem <;> simp

theorem reads_ten {t : TenV} (hv : t.vars < P) (hf : t.first < P) (hs : t.vsize < P)
    (hd : ∀ d ∈ t.dense, d < P) (hb : t.pairOk = List.replicate t.dense.length true) :
    ItemReads (tenCell t t.dense) (.ten t) := by
  obtain ⟨vars, first, vsize, dense, pairOk⟩ := t
  simp only at hv hf hs hd hb
  subst hb
  cases dense with
  | nil =>
    show ∃ t', _ = ItemV.ten t' ∧ _ ∧ _ ∧ _
    exact ⟨_, rfl, (vc hv).symm, rfl, rfl⟩
  | cons d ds =>
    show ∃ t', _ = ItemV.ten t' ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    exact ⟨_, rfl, (vc hv).symm, (vc hf).symm, (vc hs).symm,
      (dense_eq (d :: ds) hd _ _ (by simp)).symm, (pair_ones _).symm⟩

theorem reads_run {w : RunV} (h1 : w.o < P) (h2 : w.p < P) (h3 : w.first < P) (h4 : w.step < P)
    (h5 : w.size < P) : ItemReads (cellOf (.run w)) (.run w) := by
  obtain ⟨o, p, first, step, size⟩ := w
  simp only at h1 h2 h3 h4 h5
  show ItemV.run ⟨o, p, first, step, size⟩ = ItemV.run ⟨((o : ℕ) : F P).val, ((p : ℕ) : F P).val,
    ((first : ℕ) : F P).val, ((step : ℕ) : F P).val, ((size : ℕ) : F P).val⟩
  rw [vc h1, vc h2, vc h3, vc h4, vc h5]

/-- **Each item is read by its cells.** -/
theorem reads_cellOf {it : ItemV} (h : cellOkB it = true) : ItemReads (cellOf it) it := by
  cases it with
  | place o p vars index =>
    simp only [cellOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ho, hp⟩, hv⟩, hi⟩ := h
    exact reads_place ho hp hv hi
  | ten t =>
    simp only [cellOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hv, hf⟩, hs⟩, hd⟩, hb⟩, -⟩ := h
    exact reads_ten hv hf hs hd hb
  | run w =>
    simp only [cellOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact reads_run h1 h2 h3 h4 h5

theorem itemA_cellOf (m : ℕ) (hm : 2 * (m + 1) < 2 ^ 32) {it : ItemV} (h : cellOkB it = true) :
    ItemA m (cellOf it) := by
  cases it with
  | place o p vars index =>
    show ItemA m (placeCell o p vars index)
    unfold placeCell
    split_ifs
    · exact hm
    · exact hm
  | ten t =>
    simp only [cellOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨-, hl⟩ := h
    obtain ⟨vars, first, vsize, dense, pairOk⟩ := t
    cases dense with
    | nil => trivial
    | cons d ds =>
      show ds.length + 1 < 32
      simp only [List.length_cons] at hl
      omega
  | run w => exact hm

/-- **`CoversK`** for the plan's item cells. -/
theorem coversK_cells {K : RowK} (hKc : (onesK K).all cellOkB = true) : CoversK K (itemsK K) :=
  fun it hit => ⟨cellOf it, List.mem_map_of_mem hit, reads_cellOf (List.all_eq_true.1 hKc it hit)⟩

theorem itemA_cells (m : ℕ) (hm : 2 * (m + 1) < 2 ^ 32) {K : RowK}
    (hKc : (onesK K).all cellOkB = true) : ∀ c ∈ itemsK K, ItemA m c := by
  intro c hc
  obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hc
  exact itemA_cellOf m hm (List.all_eq_true.1 hKc it hit)

/-! ## 6. The plan's fold cells -/

def pairOf (q : ℕ × ℕ) : K10Vals.PairCells (F P) := ⟨(q.1 : F P), (q.2 : F P)⟩

def vecOf (l : List (ℕ × ℕ)) : ProvableVector K10Vals.PairCells l.length (F P) :=
  ⟨(l.map pairOf).toArray, by simp⟩

/-- **The plan's fold cells**: the operand tests `K.fold` as constants. -/
def foldVals (K : RowK) :
    K10Vals.FoldCells K.fold.eqs.length K.fold.les.length K.fold.nes.length (F P) :=
  ⟨vecOf K.fold.eqs, vecOf K.fold.les, vecOf K.fold.nes⟩

def okQ (q : ℕ × ℕ) : Bool := decide (q.1 < P) && decide (q.2 < P)

/-- The decidable side condition on the fold operands: all below `P`. -/
def foldOkB (K : RowK) : Bool :=
  K.fold.eqs.all okQ && K.fold.les.all okQ && K.fold.nes.all okQ

theorem read_vecOf (l : List (ℕ × ℕ)) (hl : l.all okQ = true) :
    (vecOf l).toList.map K10Vals.absPair = l := by
  have e : (vecOf l).toList = l.map pairOf := by simp [vecOf]
  rw [e, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro q hq
  have h := List.all_eq_true.1 hl q hq
  simp only [okQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q1, q2⟩ := q
  simp only [Function.comp_apply, pairOf, K10Vals.absPair, id_eq]
  rw [vc h.1, vc h.2]

theorem readTests_foldVals {K : RowK} (h : foldOkB K = true) :
    K10Vals.readTests (foldVals K) = K.fold := by
  simp only [foldOkB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only [K10Vals.readTests, foldVals]
  rw [read_vecOf _ h1, read_vecOf _ h2, read_vecOf _ h3]

/-! ## 7. The handle constant: the 32-byte digest as four words of two limbs -/

/-- Byte `j` of `b` as a cell. -/
def cellB (b : ByteArray) (j : ℕ) : F P := (((b.data.getD j 0).toNat : ℕ) : F P)

theorem cellB_val (b : ByteArray) (j : ℕ) : (cellB b j).val = (b.data.getD j 0).toNat :=
  vc (lt_trans (UInt8.toNat_lt _) (lt_trans (by norm_num) p32))

def dv (b : ByteArray) : Vector (F P) 32 := Vector.ofFn fun j => cellB b j.val

theorem toBA_dv {b : ByteArray} (hs : b.size = 32) : FlashVerify.Bytes.toBA (dv b) = b := by
  unfold FlashVerify.Bytes.toBA dv
  apply ByteArray.ext
  simp only
  apply Array.ext
  · simp only [Vector.size_toArray]
    exact hs.symm
  · intro j h1 h2
    simp only [Vector.toArray_map, Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
    have hj : j < b.data.size := h2
    have hv := cellB_val b j
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at hv
    have hb : (b.data[j]).toNat < 256 := UInt8.toNat_lt _
    apply UInt8.toNat_inj.1
    rw [FlashVerify.Bytes.u8_toNat (by rw [hv]; exact hb), hv]

def q0 {α : Type} (v : Vector α 32) : U64 α := ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]⟩
def q1 {α : Type} (v : Vector α 32) : U64 α :=
  ⟨v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]⟩
def q2 {α : Type} (v : Vector α 32) : U64 α :=
  ⟨v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23]⟩
def q3 {α : Type} (v : Vector α 32) : U64 α :=
  ⟨v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31]⟩

theorem vec32_q {α : Type} (v : Vector α 32) :
    #v[(q0 v).x0, (q0 v).x1, (q0 v).x2, (q0 v).x3, (q0 v).x4, (q0 v).x5, (q0 v).x6, (q0 v).x7,
      (q1 v).x0, (q1 v).x1, (q1 v).x2, (q1 v).x3, (q1 v).x4, (q1 v).x5, (q1 v).x6, (q1 v).x7,
      (q2 v).x0, (q2 v).x1, (q2 v).x2, (q2 v).x3, (q2 v).x4, (q2 v).x5, (q2 v).x6, (q2 v).x7,
      (q3 v).x0, (q3 v).x1, (q3 v).x2, (q3 v).x3, (q3 v).x4, (q3 v).x5, (q3 v).x6, (q3 v).x7] =
      v := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31], _ => rfl

theorem dv_lt (b : ByteArray) (j : ℕ) (hj : j < 32) : ((dv b)[j]'hj).val < 256 := by
  simp only [dv, Vector.getElem_ofFn]
  rw [cellB_val]
  exact UInt8.toNat_lt _

theorem norm_q0 (b : ByteArray) : (q0 (dv b)).Normalized :=
  ⟨dv_lt b 0 (by decide), dv_lt b 1 (by decide), dv_lt b 2 (by decide), dv_lt b 3 (by decide),
    dv_lt b 4 (by decide), dv_lt b 5 (by decide), dv_lt b 6 (by decide), dv_lt b 7 (by decide)⟩
theorem norm_q1 (b : ByteArray) : (q1 (dv b)).Normalized :=
  ⟨dv_lt b 8 (by decide), dv_lt b 9 (by decide), dv_lt b 10 (by decide), dv_lt b 11 (by decide),
    dv_lt b 12 (by decide), dv_lt b 13 (by decide), dv_lt b 14 (by decide), dv_lt b 15 (by decide)⟩
theorem norm_q2 (b : ByteArray) : (q2 (dv b)).Normalized :=
  ⟨dv_lt b 16 (by decide), dv_lt b 17 (by decide), dv_lt b 18 (by decide), dv_lt b 19 (by decide),
    dv_lt b 20 (by decide), dv_lt b 21 (by decide), dv_lt b 22 (by decide), dv_lt b 23 (by decide)⟩
theorem norm_q3 (b : ByteArray) : (q3 (dv b)).Normalized :=
  ⟨dv_lt b 24 (by decide), dv_lt b 25 (by decide), dv_lt b 26 (by decide), dv_lt b 27 (by decide),
    dv_lt b 28 (by decide), dv_lt b 29 (by decide), dv_lt b 30 (by decide), dv_lt b 31 (by decide)⟩

/-- The four words of a 32-byte string are its bytes. -/
theorem words_dv {b : ByteArray} (hs : b.size = 32) :
    FlashVerify.Transcript.Call.wordsBA [FlashVerify.G.toU (q0 (dv b)), FlashVerify.G.toU (q1 (dv b)),
      FlashVerify.G.toU (q2 (dv b)), FlashVerify.G.toU (q3 (dv b))] = b := by
  have e1 := FlashVerify.Leaf.bytes32_eq ⟨FlashVerify.G.toU (q0 (dv b)), FlashVerify.G.toU (q1 (dv b)),
    FlashVerify.G.toU (q2 (dv b)), FlashVerify.G.toU (q3 (dv b)), 0, 0, 0, 0⟩
  have e2 := FlashVerify.Bytes.bytes32_toBA (norm_q0 b) (norm_q1 b) (norm_q2 b) (norm_q3 b) 0 0 0 0
  rw [vec32_q, toBA_dv hs] at e2
  exact e1.symm.trans e2

/-- A 64-bit word as two 32-bit limb cells. -/
def wordOfU (u : UInt64) : FlashVerify.Narrow.Word (F P) :=
  ⟨((u.toNat % 2 ^ 32 : ℕ) : F P), ((u.toNat / 2 ^ 32 : ℕ) : F P)⟩

theorem toU_wordOfU (u : UInt64) : (wordOfU u).toU = u := by
  have h64 : u.toNat < 2 ^ 64 := u.toBitVec.isLt
  have h1 : u.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : u.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  unfold FlashVerify.Narrow.Word.toU FlashVerify.Narrow.Word.value wordOfU
  simp only
  rw [vc (lt_trans h1 p32), vc (lt_trans h2 p32), Nat.mod_add_div]
  exact UInt64.ofNat_toNat

/-- **The handle constant** of a 32-byte string. -/
def handleOf (b : ByteArray) : K10RowCut.RowHandle (F P) :=
  ⟨#v[wordOfU (FlashVerify.G.toU (q0 (dv b))), wordOfU (FlashVerify.G.toU (q1 (dv b))),
    wordOfU (FlashVerify.G.toU (q2 (dv b))), wordOfU (FlashVerify.G.toU (q3 (dv b)))]⟩

theorem absHandle_handleOf {b : ByteArray} (hs : b.size = 32) :
    K10RowCut.absHandle (handleOf b) = b := by
  show FlashVerify.Transcript.Call.wordsBA
    ([wordOfU (FlashVerify.G.toU (q0 (dv b))), wordOfU (FlashVerify.G.toU (q1 (dv b))),
      wordOfU (FlashVerify.G.toU (q2 (dv b))), wordOfU (FlashVerify.G.toU (q3 (dv b)))].map
        FlashVerify.Narrow.Word.toU) = b
  simp only [List.map_cons, List.map_nil, toU_wordOfU]
  exact words_dv hs

theorem absHandle_rowConst (K : RowK) :
    K10RowCut.absHandle (handleOf (rowConst K)) = rowConst K :=
  absHandle_handleOf (size_stateHash _)

/-! ## 8. The concrete row, its duties and chunk D's soundness on it -/

section Row

open FlashVerify.Lane.Batch.K10ChunkSound (relE Layout StepDuty kindD soundnessD CH aH)

variable (Q : Par) (ft : ℕ) (CC : TypeMap) [ProvableType CC] (VC : TypeMap) [ProvableType VC]
  (absCore : CC (F P) → Serial.FirstCore)
  (rv : VC (F P) → List Fmt.RoundView × List OpenedColumn) (m : ℕ) (K : RowK)

/-- **Chunk D's step row**: the generic row with the concrete gadgets. -/
noncomputable def stepRow :
    GeneralFormalCircuit (F P) (KX (relE Q ft CC VC absCore rv m K).Cells VC)
      (relE Q ft CC VC absCore rv m K).Cells :=
  stepG CC VC (m + 1) zeroC (K10ShapeRow.shapeC Q m) (K10RowIn.groupC m) (itemsC m (itemsK K))
    (K10Vals.FoldRow K.fold.eqs.length K.fold.les.length K.fold.nes.length) (foldVals K)
    (handleC (handleOf (rowConst K)))

/-- **Where the row's hint cells hold what it checks**: the item and fold cells are the plan's
constants, the round views are the hint cells read by `rv`. -/
def layK : Layout VC K.fold.eqs.length K.fold.les.length K.fold.nes.length where
  items _ := itemsK K
  fold _ := foldVals K
  views := rv

/-- **Named hypothesis (belongs to whoever fixes `VC`/`rv`, chain composition 4.7)**: the reading of
the round-view cells gives `2 + k` rounds of the closing's shapes ("BAT", "FOLD epsilon", "FOLD
round"s). A property of the reading `rv` (fixed-size round cells), not of any constraint. -/
def RvShaped : Prop := ∀ v : VC (F P), (rv v).1.length = 2 + Q.k ∧ ShapedAll (rv v).1

/-- **`StepDuty` for the concrete row.** -/
theorem stepDuty_row (hrv : RvShaped Q VC rv) (hKc : (onesK K).all cellOkB = true)
    (hF : foldOkB K = true) :
    StepDuty Q ft CC VC absCore rv m K (layK VC rv K) (stepRow Q ft CC VC absCore rv m K) := by
  have spec : ∀ a o d, (stepRow Q ft CC VC absCore rv m K).Spec a o d →
      StepSpec CC VC (m + 1) zeroC (K10ShapeRow.shapeC Q m) (K10RowIn.groupC m)
        (itemsC m (itemsK K))
        (K10Vals.FoldRow K.fold.eqs.length K.fold.les.length K.fold.nes.length) (foldVals K)
        (handleC (handleOf (rowConst K))) a o d := fun _ _ _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a o d hs
    obtain ⟨h0, -, -, -, -, -, rfl⟩ := spec a o d hs
    exact ⟨h0, rfl⟩
  · intro a o d hs
    obtain ⟨-, hS, hG, -⟩ := spec a o d hs
    exact ⟨hS, hG⟩
  · intro a o d hs
    obtain ⟨-, -, -, hI, -⟩ := spec a o d hs
    exact itemsC_spec m _ hI
  · intro a o d hs
    obtain ⟨-, -, -, -, hF', -⟩ := spec a o d hs
    exact hF'
  · intro a o d hs
    exact hrv a.h
  · intro a o d hs
    obtain ⟨-, -, -, -, -, -, rfl⟩ := spec a o d hs
    rfl
  · intro a o d hs
    obtain ⟨-, -, -, -, -, hH, -⟩ := spec a o d hs
    refine ⟨?_, coversK_cells hKc, readTests_foldVals hF⟩
    show K10RowCut.absHandle a.x.1.1.1.2 = rowConst K
    rw [show a.x.1.1.1.2 = handleOf (rowConst K) from hH]
    exact absHandle_rowConst K
  · intro a o d hs
    obtain ⟨-, -, -, -, -, -, rfl⟩ := spec a o d hs
    exact ⟨rfl, rfl⟩

/-- **The row's assumptions** (decidable plan side conditions). -/
theorem stepA_row (hc : K10ShapeRow.ConstOk Q.k Q.rows m) (hm : 2 * (m + 1) < 2 ^ 32)
    (hKc : (onesK K).all cellOkB = true) :
    ∀ a d, (stepRow Q ft CC VC absCore rv m K).Assumptions a d :=
  fun _ _ => ⟨trivial, hc, trivial, itemsC_assume m _ (itemA_cells m hm hKc), trivial, trivial⟩

set_option maxHeartbeats 1000000 in
/-- **The row's local cells** (proved): shape row `k + 132 + 328 (m+1)`, group row `(m+1)^2`, the
item circuits (`itemLen` each), the fold row `65 l + n`; phase and handle checks 0. -/
theorem stepRow_ll (a : Var (KX (relE Q ft CC VC absCore rv m K).Cells VC) (F P)) :
    (stepRow Q ft CC VC absCore rv m K).localLength a =
      Q.k + 132 + 328 * (m + 1) + (m + 1) * (m + 1) + ((itemsK K).map (itemLen m)).sum +
        (65 * K.fold.les.length + K.fold.nes.length) := by
  have h := stepG_ll CC VC (m + 1) zeroC (K10ShapeRow.shapeC Q m) (K10RowIn.groupC m)
    (itemsC m (itemsK K)) (K10Vals.FoldRow K.fold.eqs.length K.fold.les.length K.fold.nes.length)
    (foldVals K) (handleC (handleOf (rowConst K))) a
  rw [zero_ll, handle_ll, itemsC_ll,
    ((K10ShapeRow.shapeC Q m).base.localLength_eq _ 0).symm.trans
      (K10ShapeRow.shape_length Q.k Q.rows m _ 0),
    ((K10RowIn.groupC m).base.localLength_eq _ 0).symm.trans (K10RowIn.group_length m _ 0),
    ((K10Vals.FoldRow _ _ _).base.localLength_eq _ 0).symm.trans
      (K10Vals.fold_localLength _ _ _ _ 0)] at h
  unfold stepRow
  exact h.trans (by omega)

set_option maxHeartbeats 2000000 in
/-- **Chunk D's ensemble soundness on the concrete row.** Left as hypotheses: the kind plumbing
(`NeZero`, `h2`, `hL`, `name`, `hG`, `stepN`, hints and pads; belongs to the K10-C kind instantiation), the
ensemble (`hv`, `hA`; belongs to 4.x), the reading's shape `RvShaped` (belongs to whoever fixes
`VC`/`rv`), and the decidable plan conditions `hc`, `hm`, `hKc`, `hF`, `hK`. -/
theorem soundnessD_row (nP nO : ℕ) [NeZero (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)]
    (h2 : 2 ≤ ProvableType.size (relE Q ft CC VC absCore rv m K).Cells)
    (hL : 8 * (ProvableType.size (relE Q ft CC VC absCore rv m K).Cells + 2) < 2 ^ 64) (name : String)
    (hG : ∀ ch ∈ (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithGuarantees ++
      (CutDigest.blake2b (relE Q ft CC VC absCore rv m K).Cells h2 hL).circuit.channelsWithRequirements,
      ch.name ≠ name)
    (hc : K10ShapeRow.ConstOk Q.k Q.rows m) (hm : 2 * (m + 1) < 2 ^ 32)
    (hKc : (onesK K).all cellOkB = true) (hF : foldOkB K = true) (hK : KOk K)
    (hrv : RvShaped Q VC rv)
    (stepN : ∀ ch ∈ (stepRow Q ft CC VC absCore rv m K).channelsWithGuarantees ++
      (stepRow Q ft CC VC absCore rv m K).channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) → VC (Cell (F P)))
    (entryHint : Var (Msg (relE Q ft CC VC absCore rv m K).Cells) (F P) →
      (relE Q ft CC VC absCore rv m K).Cells (Cell (F P)))
    (stepPad : StepIn (relE Q ft CC VC absCore rv m K).Cells VC (F P))
    (entryPad : EnIn (relE Q ft CC VC absCore rv m K).Cells (F P))
    (exitPad : ExIn (relE Q ft CC VC absCore rv m K).Cells unit (F P)) {balance : Balance (F P)}
    (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindD Q ft CC VC absCore rv m K nP nO h2 hL name hG (layK VC rv K)
      (stepRow Q ft CC VC absCore rv m K) (stepA_row Q ft CC VC absCore rv m K hc hm hKc)
      (stepDuty_row Q ft CC VC absCore rv m K hrv hKc hF) hK stepN stepHint entryHint stepPad
      entryPad exitPad).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relE Q ft CC VC absCore rv m K) (K10Chunk.cutsD Q ft)
        (K10CoreView.stateBytes (CH CC VC) (aH CC VC absCore) (m + 1) Q ft) (fun _ _ => True)
        (fun _ _ => True) (1 : Fin 2)) :=
  soundnessD Q ft CC VC absCore rv m K nP nO h2 hL name hG (layK VC rv K)
    (stepRow Q ft CC VC absCore rv m K) (stepA_row Q ft CC VC absCore rv m K hc hm hKc)
    (stepDuty_row Q ft CC VC absCore rv m K hrv hKc hF) hK stepN stepHint entryHint stepPad
    entryPad exitPad ens hv hA

end Row

end FlashVerify.Lane.Batch.K10StepRow
