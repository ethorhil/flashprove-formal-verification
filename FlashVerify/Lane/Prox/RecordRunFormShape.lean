import FlashVerify.Lane.Prox.RecordCompose
import FlashVerify.Lane.Prox.RecordPlaceFits
import FlashVerify.Lane.Prox.RecordRunShape
import FlashVerify.Lane.Prox.RecordFormShape

namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure RunShapeInput (w : RowContextSize) (own stretch : Nat) (F : Type) where
  enabled : F
  context : RowContextCells w F
  group : RowGroupCells w.members F
  run : RunCells own stretch F
deriving ProvableStruct

def runNumericView {w : RowContextSize} {own stretch : Nat} {F : Type}
    (i : RunShapeInput w own stretch F) : RunBoundsInput F := runBoundsView i.enabled i.run

def runLastView {w : RowContextSize} {own stretch : Nat} {F : Type} [Zero F]
    (i : ProvablePair (RunShapeInput w own stretch) field F) : PlaceFitsInput w F :=
  ⟨i.1.enabled, i.1.context, i.1.group, i.1.run.oracle, i.1.run.part, 0, 0, i.2⟩

theorem runNumericView_eval {w : RowContextSize} {own stretch : Nat} (env : Environment (F P))
    (i : RunShapeInput w own stretch (Expression (F P))) :
    eval env (runNumericView i) = runNumericView (eval env i) := by
  cases i
  simp only [runNumericView, runBoundsView, circuit_norm]

theorem runLastView_eval {w : RowContextSize} {own stretch : Nat} (env : Environment (F P))
    (i : ProvablePair (RunShapeInput w own stretch) field (Expression (F P))) :
    eval env (runLastView i) = runLastView (eval env i) := by
  rcases i with ⟨i, last⟩
  cases i
  simp only [runLastView, circuit_norm]

def runShapeA (w : RowContextSize) (own stretch : Nat)
    (hown : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1) :=
  project (runBounds own stretch hown hs) runNumericView runNumericView
    runNumericView_eval (fun _ _ => trivial) (I := RunShapeInput w own stretch)

def runShapeB (w : RowContextSize) (own stretch : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :=
  discard (project (placeFits w hb hm ho hn) runLastView runLastView
    runLastView_eval (fun _ _ => trivial)
    (I := ProvablePair (RunShapeInput w own stretch) field)) (fun _ _ => trivial)

@[implicit_reducible] def runShapeBConstant (w : RowContextSize) (own stretch : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :
    Circuit.ConstantLength (fun i : Var (ProvablePair (RunShapeInput w own stretch) field) (F P) =>
      runShapeB w own stretch hb hm ho hn i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [runShapeB, discard, project, placeFits, circuit_norm]

def runShapeSpec {w : RowContextSize} {own stretch : Nat} (i : RunShapeInput w own stretch (F P)) : Prop :=
  i.enabled = 1 →
    (Own.coeffsInside (runAbs i.run).coeffs && decide (0 < (runAbs i.run).coeffs.size) &&
      decide (1 ≤ (runAbs i.run).step) &&
      Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group) i.run.oracle.val
        (part i.run.part) ((rowStatementAbs i.context).tableBits i.run.oracle.val (part i.run.part))
        ((runAbs i.run).first + (runAbs i.run).step * ((runAbs i.run).coeffs.size - 1))) = true

def runShapeChecked (w : RowContextSize) (own stretch : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hown : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (RunShapeInput w own stretch) unit := by
  letI := runShapeBConstant w own stretch hb hm ho hn
  exact withResult (runShapeA w own stretch hown hs) (runShapeB w own stretch hb hm ho hn)
    (fun _ _ => trivial) (fun _ _ => trivial)

theorem runShape_of_spec (w : RowContextSize) (own stretch : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hown : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1)
    (i : RunShapeInput w own stretch (F P)) (d : ProverData (F P))
    (h : (runShapeChecked w own stretch hb hm ho hn hown hs).Spec i () d) : runShapeSpec i := by
  obtain ⟨last, hbounds, bits, hplace⟩ := h
  change runBoundsSpec own stretch (runNumericView i) last at hbounds
  change placeFitsSpec (runLastView (i, last)) bits at hplace
  intro hen
  obtain ⟨hinside, hsize, hstep, hlast⟩ := runBounds_upstream i.enabled i.run last hbounds hen
  obtain ⟨hbits, hfit, _⟩ := hplace hen
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hinside, hsize⟩, hstep⟩, ?_⟩
  simpa only [runLastView, hbits, hlast] using hfit

def runShape (w : RowContextSize) (own stretch : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (hown : own < 2 ^ 32) (hs : stretch < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (RunShapeInput w own stretch) unit where
  main := (runShapeChecked w own stretch hb hm ho hn hown hs).main
  elaborated := (runShapeChecked w own stretch hb hm ho hn hown hs).elaborated
  channelsWithRequirements := (runShapeChecked w own stretch hb hm ho hn hown hs).channelsWithRequirements
  requirementsChannelsLawful := (runShapeChecked w own stretch hb hm ho hn hown hs).requirementsChannelsLawful
  Spec i _ _ := runShapeSpec i
  ProverAssumptions := (runShapeChecked w own stretch hb hm ho hn hown hs).ProverAssumptions
  soundness := by
    intro offset env vars input hi ha hh
    have h := (runShapeChecked w own stretch hb hm ho hn hown hs).soundness offset env vars input hi trivial hh
    exact ⟨runShape_of_spec w own stretch hb hm ho hn hown hs input env.data h.1, h.2⟩
  completeness := (runShapeChecked w own stretch hb hm ho hn hown hs).completeness

structure MainFormShapeInput (w : RowContextSize) (t e p d v : Nat) (F : Type) where
  enabled : F
  context : RowContextCells w F
  group : RowGroupCells w.members F
  form : MainFormCells t e p d v F
deriving ProvableStruct

def mainFormPlaceView {w : RowContextSize} {t e p d v : Nat} {F : Type} [Zero F]
    (i : MainFormShapeInput w t e p d v F) : PlaceFitsInput w F :=
  ⟨i.enabled, i.context, i.group, i.form.oracle, 0, 0, 0, 0⟩

def mainFormBitsView {w : RowContextSize} {t e p d v : Nat} {F : Type}
    (i : ProvablePair (MainFormShapeInput w t e p d v) field F) : FormShapeInput t e p d v F :=
  ⟨i.1.enabled, i.2, i.1.form.form⟩

theorem mainFormPlaceView_eval {w : RowContextSize} {t e p d v : Nat} (env : Environment (F P))
    (i : MainFormShapeInput w t e p d v (Expression (F P))) :
    eval env (mainFormPlaceView i) = mainFormPlaceView (eval env i) := by
  cases i
  simp only [mainFormPlaceView, circuit_norm]

theorem mainFormBitsView_eval {w : RowContextSize} {t e p d v : Nat} (env : Environment (F P))
    (i : ProvablePair (MainFormShapeInput w t e p d v) field (Expression (F P))) :
    eval env (mainFormBitsView i) = mainFormBitsView (eval env i) := by
  rcases i with ⟨i, bits⟩
  cases i
  simp only [mainFormBitsView, circuit_norm]

def mainFormShapeA (w : RowContextSize) (t e p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P) :=
  project (placeFits w hb hm ho hn) mainFormPlaceView mainFormPlaceView
    mainFormPlaceView_eval (fun _ _ => trivial) (I := MainFormShapeInput w t e p d v)

def mainFormShapeB (w : RowContextSize) (t e p d v : Nat) (ht : t ≤ P) (he : e ≤ P)
    (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :=
  project (formShape t e p d v ht he hp hd hv) mainFormBitsView mainFormBitsView
    mainFormBitsView_eval (fun _ _ => trivial)
    (I := ProvablePair (MainFormShapeInput w t e p d v) field)

@[implicit_reducible] def mainFormShapeBConstant (w : RowContextSize) (t e p d v : Nat)
    (ht : t ≤ P) (he : e ≤ P) (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    Circuit.ConstantLength (fun i : Var (ProvablePair (MainFormShapeInput w t e p d v) field) (F P) =>
      mainFormShapeB w t e p d v ht he hp hd hv i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [mainFormShapeB, project, formShape, circuit_norm]

def mainFormShapeChecked (w : RowContextSize) (t e p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (ht : t ≤ P) (he : e ≤ P) (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (MainFormShapeInput w t e p d v) unit := by
  letI := mainFormShapeBConstant w t e p d v ht he hp hd hv
  exact withResult (mainFormShapeA w t e p d v hb hm ho hn)
    (mainFormShapeB w t e p d v ht he hp hd hv) (fun _ _ => trivial) (fun _ _ => trivial)

def mainFormShapeSpec {w : RowContextSize} {t e p d v : Nat}
    (i : MainFormShapeInput w t e p d v (F P)) : Prop :=
  i.enabled = 1 →
    (Own.placeFits (rowStatementAbs i.context) (rowGroupAbs i.group) i.form.oracle.val .main
      ((rowStatementAbs i.context).tableBits i.form.oracle.val .main) 0 &&
      Own.formFits (formAbs i.form.form) ((rowStatementAbs i.context).tableBits i.form.oracle.val .main)) = true

theorem mainFormShape_of_spec (w : RowContextSize) (t e p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (ht : t ≤ P) (he : e ≤ P) (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1)
    (i : MainFormShapeInput w t e p d v (F P)) (data : ProverData (F P))
    (h : (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).Spec i () data) :
    mainFormShapeSpec i := by
  obtain ⟨bits, hplace, hform⟩ := h
  change placeFitsSpec (mainFormPlaceView i) bits at hplace
  change i.enabled = 1 → Own.formFits (formAbs i.form.form) bits.val = true at hform
  intro hen
  obtain ⟨hbits, hfit, _⟩ := hplace hen
  have hform := hform hen
  simp only [mainFormPlaceView, part, zero_ne_one, ↓reduceIte, ZMod.val_zero] at hbits hfit
  simp only [Bool.and_eq_true]
  exact ⟨by simpa only [hbits] using hfit, by simpa only [hbits] using hform⟩

def mainFormShape (w : RowContextSize) (t e p d v : Nat)
    (hb : w.baseCodes ≤ P) (hm : w.maskCodes ≤ P) (ho : w.oracles ≤ P) (hn : w.members ≤ P)
    (ht : t ≤ P) (he : e ≤ P) (hp : p < 2 ^ 32) (hd : d ≤ 31) (hv : v < 2 ^ 32 - 1) :
    GeneralFormalCircuit (F P) (MainFormShapeInput w t e p d v) unit where
  main := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).main
  elaborated := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).elaborated
  channelsWithRequirements := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).channelsWithRequirements
  requirementsChannelsLawful := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).requirementsChannelsLawful
  Spec i _ _ := mainFormShapeSpec i
  ProverAssumptions := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).ProverAssumptions
  soundness := by
    intro offset env vars input hi ha hh
    have h := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).soundness
      offset env vars input hi trivial hh
    exact ⟨mainFormShape_of_spec w t e p d v hb hm ho hn ht he hp hd hv input env.data h.1, h.2⟩
  completeness := (mainFormShapeChecked w t e p d v hb hm ho hn ht he hp hd hv).completeness

end FlashVerify.Lane.Prox.Record
