import FlashVerify.Lane.Prox.K12Front
import FlashVerify.Lane.Prox.RecordGroup
import FlashVerify.Lane.Batch.OwnBatch

/-!
# K12-5: group creation, beginning a run, and batching behind CS

The executable target is `guardedProximityTestParts.batBehind = behindJ`.
In particular this part does NOT use `plainParts`, call the switch again, or
apply `ranged`. `newGroupE` belongs to the preceding `foldJ`.

Counts, the begin-run flag, nonempty membership, nonzero CS debt and exhausted
rounds are checked arithmetically. No cell is bound to a record-test verdict.
The public-code guard and the PartState group/member scan compute
`New.RecordOk` and `Begin.RecordOk`; circuit entry points take constraints and
data-representation equations instead of those propositions.
BX-1's actual `BatStep` and `MaskStep` circuits compute the batching; their
accepted rows imply `Own.batch` success, rather than assuming that success.
The batch uses every ordered `runRows` row and the statement AFTER `begun`.
-/

namespace FlashVerify.Lane.Prox.K12Group

open FlashVerify.E3
open VerifiableInference.Desc
open VerifiableInference.Desc.K12
open VerifiableInference.Desc.Test (CsParts csTest)
open K12Front (bit bit_eq_one bits_all nat_eq_of_cast_eq values)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## New group: allocated group number, count and public-code guard -/

structure NewInputs (F : Type) where
  count : F
  group : F
  nextCount : F
deriving ProvableStruct

def NewSpec (i : NewInputs (F P)) : Prop :=
  i.group = i.count ∧ i.nextCount = i.count + 1

def newMain (i : Var NewInputs (F P)) : Circuit (F P) Unit := do
  i.group === i.count
  i.nextCount === i.count + 1

instance newElaborated : ElaboratedCircuit (F P) NewInputs unit newMain := by
  elaborate_circuit

theorem new_soundness :
    FormalAssertion.Soundness (F P) newMain (fun _ => True) NewSpec := by
  circuit_proof_start [newMain]
  exact h_holds

theorem new_completeness :
    FormalAssertion.Completeness (F P) newMain (fun _ => True) NewSpec := by
  circuit_proof_start [newMain]
  exact h_spec

def newCircuit : FormalAssertion (F P) NewInputs where
  main := newMain
  Spec := NewSpec
  soundness := new_soundness
  completeness := new_completeness

def newState (s : H2K.PS) (code maskCode : Nat) : H2K.PS :=
  { s with d := { s.d with st := Ground.withGroup s.d.st code maskCode } }

namespace New
/-- Value-level specification computed by `newRecordMain`. No verdict cells. -/
def RecordOk (s : H2K.PS) (code maskCode : Nat) : Prop :=
  Ground.ok (Ground.newGroupL s.d.st code maskCode) = true
end New

structure NewBindings (s : H2K.PS) (i : NewInputs (F P)) : Prop where
  count : i.count = (s.d.st.groups.size : F P)
  next_lt : s.d.st.groups.size + 1 < P

/-- The allocation/increment also decode as natural counts, without modular wrap. -/
theorem new_counts_of_spec (s : H2K.PS) (i : NewInputs (F P))
    (hb : NewBindings s i) (hs : NewSpec i) :
    i.group.val = s.d.st.groups.size ∧ i.nextCount.val = s.d.st.groups.size + 1 := by
  have hg : i.group = (s.d.st.groups.size : F P) := hs.1.trans hb.count
  have hn : i.nextCount = ((s.d.st.groups.size + 1 : Nat) : F P) := by
    simpa [hb.count] using hs.2
  rw [hg, hn]
  simp only [ZMod.val_natCast]
  exact ⟨Nat.mod_eq_of_lt (by have := hb.next_lt; omega), Nat.mod_eq_of_lt hb.next_lt⟩

theorem newGroupE_of_checks (s : H2K.PS) (code maskCode : Nat)
    (h : Ground.ok (Ground.newGroupL s.d.st code maskCode) = true) :
    H2K.newGroupE code maskCode s =
      .ok (s.d.st.groups.size, newState s code maskCode) := by
  simp [H2K.newGroupE, Ground.newGroupP, h, H2K.opt, newState, Except.map]

theorem newState_frame (s : H2K.PS) (code maskCode : Nat) :
    (newState s code maskCode).d.st.groups.size = s.d.st.groups.size + 1 ∧
    (newState s code maskCode).d.book = s.d.book ∧
    (newState s code maskCode).d.roots = s.d.roots ∧
    (newState s code maskCode).d.opened = s.d.opened ∧
    (newState s code maskCode).rounds = s.rounds ∧
    (newState s code maskCode).entries = s.entries ∧
    (newState s code maskCode).last = s.last ∧
    (newState s code maskCode).asked = s.asked := by
  simp [newState, Ground.withGroup]

theorem newGroupE_of_spec (s : H2K.PS) (code maskCode : Nat)
    (recordOk : New.RecordOk s code maskCode)
    (i : NewInputs (F P)) (hb : NewBindings s i) (hs : NewSpec i) :
    H2K.newGroupE code maskCode s = .ok (s.d.st.groups.size, newState s code maskCode) ∧
    i.group = (s.d.st.groups.size : F P) ∧
    i.nextCount = ((newState s code maskCode).d.st.groups.size : F P) := by
  refine ⟨newGroupE_of_checks s code maskCode recordOk, hs.1.trans hb.count, ?_⟩
  simpa [newState, Ground.withGroup, hb.count] using hs.2

def newRecordMain (codes : OnBytes.Codes) (code maskCode : Nat)
    (i : Var NewInputs (F P)) : Circuit (F P) Unit := do
  newCircuit i
  RecordGroup.newGroup codes code maskCode ()

instance newRecordElaborated (codes : OnBytes.Codes) (code maskCode : Nat) :
    ElaboratedCircuit (F P) NewInputs unit (newRecordMain codes code maskCode) := by
  elaborate_circuit

def NewRecordSpec (codes : OnBytes.Codes) (code maskCode : Nat) (i : NewInputs (F P)) : Prop :=
  NewSpec i ∧ Ground.ok (Ground.groupL codes code maskCode) = true

theorem newRecord_soundness (codes : OnBytes.Codes) (code maskCode : Nat) :
    FormalAssertion.Soundness (F P) (newRecordMain codes code maskCode)
      (fun _ => True) (NewRecordSpec codes code maskCode) := by
  circuit_proof_start [newRecordMain, newCircuit, RecordGroup.newGroup, RecordGroup.publicGuard]
  exact h_holds

theorem newRecord_completeness (codes : OnBytes.Codes) (code maskCode : Nat) :
    FormalAssertion.Completeness (F P) (newRecordMain codes code maskCode)
      (fun _ => True) (NewRecordSpec codes code maskCode) := by
  circuit_proof_start [newRecordMain, newCircuit, RecordGroup.newGroup, RecordGroup.publicGuard]
  exact h_spec

/-- Allocation plus public-code validation, with no `New.RecordOk` premise. -/
theorem newGroupE_of_circuit (s : H2K.PS) (codes : OnBytes.Codes) (code maskCode : Nat)
    (hcodes : s.d.st.codes = codes) :
    FormalAssertion.Soundness (F P) (newRecordMain codes code maskCode) (NewBindings s)
      (fun i => H2K.newGroupE code maskCode s =
          .ok (s.d.st.groups.size, newState s code maskCode) ∧
        i.group = (s.d.st.groups.size : F P) ∧
        i.nextCount = ((newState s code maskCode).d.st.groups.size : F P)) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hr⟩ := newRecord_soundness codes code maskCode offset env input_var input hi trivial hh
  have recordOk : New.RecordOk s code maskCode :=
    RecordGroup.newGroup_of_spec codes code maskCode s.d.st hcodes hs.2
  exact ⟨newGroupE_of_spec s code maskCode recordOk input hb hs.1, hr⟩

/-! ## Begin the run: exact layout, ordered rows, and state effects -/

structure BeginInputs (n : Nat) (F : Type) where
  inRun : F
  members : F
  membersInv : F
  plainRows : F
  samples : Vector F n
  generatorRows : F
  rows : F
deriving ProvableStruct

def countExpr : List (Expression (F P)) → Expression (F P)
  | [] => 0
  | x :: xs => x + countExpr xs

theorem eval_countExpr (env : Environment (F P)) :
    ∀ xs, Expression.eval env (countExpr xs) = (xs.map (Expression.eval env)).sum
  | [] => by simp [countExpr, circuit_norm]
  | x :: xs => by simp [countExpr, circuit_norm, eval_countExpr env xs]

def BeginSpec (n : Nat) (i : BeginInputs n (F P)) : Prop :=
  i.inRun = 0 ∧ i.members * i.membersInv = 1 ∧
    i.rows = i.plainRows + i.samples.toList.sum + i.generatorRows

def beginMain (n : Nat) (i : Var (BeginInputs n) (F P)) : Circuit (F P) Unit := do
  i.inRun === 0
  i.members * i.membersInv === 1
  i.rows === i.plainRows + countExpr i.samples.toList + i.generatorRows

instance beginElaborated (n : Nat) :
    ElaboratedCircuit (F P) (BeginInputs n) unit (beginMain n) := by
  elaborate_circuit

theorem begin_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (beginMain n) (fun _ => True) (BeginSpec n) := by
  circuit_proof_start [beginMain]
  obtain ⟨hi, hm, hv, hp, hs, hg, hr⟩ := h_input
  simpa [BeginSpec, hi, hm, hv, hp, hs, hg, hr, eval_countExpr,
    ← Vector.toList_map] using h_holds

theorem begin_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (beginMain n) (fun _ => True) (BeginSpec n) := by
  circuit_proof_start [beginMain]
  obtain ⟨hi, hm, hv, hp, hs, hg, hr⟩ := h_input
  simpa [BeginSpec, hi, hm, hv, hp, hs, hg, hr, eval_countExpr,
    ← Vector.toList_map] using h_spec

def beginCircuit (n : Nat) : FormalAssertion (F P) (BeginInputs n) where
  main := beginMain n
  Spec := BeginSpec n
  soundness := begin_soundness n
  completeness := begin_completeness n

namespace Begin
/-- Value-level specification computed by `RecordGroup.main`. -/
def RecordOk (s : H2K.PS) (g : Nat) (G : OnBytes.Group) : Prop :=
  s.d.st.groups[g]? = some G ∧ G.members.all (fun o => decide (o < s.d.st.oracles.size)) = true
end Begin

def sampleCounts (S : OnBytes.Statement) (G : OnBytes.Group) : List Nat :=
  G.members.toList.map fun o => (((S.oracles[o]?).map (·.sampleRows)).getD #[]).size

structure BeginBindings (s : H2K.PS) (G : OnBytes.Group) {n : Nat}
    (i : BeginInputs n (F P)) : Prop where
  inRun : i.inRun = bit G.inRun
  members : i.members = (G.members.size : F P)
  plainRows : i.plainRows = ((G.rows.filter (·.kind == .plain)).size : F P)
  samples : i.samples.toList = (sampleCounts s.d.st G).map (fun (k : Nat) => (k : F P))
  generatorRows : i.generatorRows = ((G.rows.filter (·.kind == .generator)).size : F P)
  rows_lt : (OnBytes.Slice.runRows s.d.st G).size < P

def runInput (s : H2K.PS) (G : OnBytes.Group) : OnBytes.RunInput :=
  ⟨Own.layoutOf s.d.st G, OnBytes.Slice.runRows s.d.st G⟩

def beginState (s : H2K.PS) (g : Nat) (G : OnBytes.Group) : H2K.PS :=
  { s with d := { s.d with st := OnBytes.Slice.begun s.d.st g G } }

theorem beginRunE_of_checks (s : H2K.PS) (g : Nat) (G : OnBytes.Group)
    (hg : s.d.st.groups[g]? = some G)
    (h : Ground.ok (Ground.beginRunL s.d.st g) = true) :
    H2K.beginRunE g s = .ok (runInput s G, beginState s g G) := by
  simp [H2K.beginRunE, Ground.beginRunP, h, hg, H2K.opt, runInput, beginState,
    bind, Option.bind, Except.map]

theorem begin_checks_of_spec (s : H2K.PS) (g : Nat) (G : OnBytes.Group) {n : Nat}
    (recordOk : Begin.RecordOk s g G) (i : BeginInputs n (F P))
    (hb : BeginBindings s G i) (hs : BeginSpec n i) :
    Ground.ok (Ground.beginRunL s.d.st g) = true := by
  have hrun : G.inRun = false := by
    have h := hb.inRun.symm.trans hs.1
    cases hG : G.inRun <;> simp_all [bit]
  have hmem : G.members.size ≠ 0 := by
    intro hz
    have h := hs.2.1
    simp [hb.members, hz] at h
  have hnonempty : G.members ≠ #[] := by
    intro hz
    exact hmem (by simp [hz])
  simpa [Ground.ok, Ground.beginRunL, Ground.has, recordOk.1, hrun,
    Array.isEmpty, hnonempty] using recordOk.2

theorem runRows_size (S : OnBytes.Statement) (G : OnBytes.Group) :
    (OnBytes.Slice.runRows S G).size = (G.rows.filter (·.kind == .plain)).size +
      (sampleCounts S G).sum + (G.rows.filter (·.kind == .generator)).size := by
  have hfold : ∀ (os : List Nat) (a : Array OnBytes.Row),
      (os.foldl (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) a).size =
        a.size + (os.map fun o => (((S.oracles[o]?).map (·.sampleRows)).getD #[]).size).sum := by
    intro os
    induction os with
    | nil => intro a; simp
    | cons o os ih => intro a; simp [ih, Nat.add_assoc]
  simp [OnBytes.Slice.runRows, ← Array.foldl_toList, hfold, sampleCounts, Nat.add_assoc]

theorem begin_rows_of_spec (s : H2K.PS) (G : OnBytes.Group) {n : Nat}
    (i : BeginInputs n (F P)) (hb : BeginBindings s G i) (hs : BeginSpec n i) :
    i.rows = ((runInput s G).rows.size : F P) := by
  rw [hs.2.2, hb.plainRows, hb.samples, hb.generatorRows]
  simp only [runInput, runRows_size, Nat.cast_add, Nat.cast_list_sum]

theorem beginRunE_of_spec (s : H2K.PS) (g : Nat) (G : OnBytes.Group) {n : Nat}
    (recordOk : Begin.RecordOk s g G) (i : BeginInputs n (F P))
    (hb : BeginBindings s G i) (hs : BeginSpec n i) :
    H2K.beginRunE g s = .ok (runInput s G, beginState s g G) :=
  beginRunE_of_checks s g G recordOk.1 (begin_checks_of_spec s g G recordOk i hb hs)

theorem beginRecord_of_circuit (s : H2K.PS) (g : Nat) (G : OnBytes.Group)
    (w : PartState.FrontSize) (codes : OnBytes.Codes) (frame : T12)
    (x : PartState.FrontCells w (F P))
    (state : s.d.st = (PartState.frontAbs codes frame x).st)
    (index : g = x.group.val) (reading : G = RecordGroup.groupValue codes frame x)
    (hg : w.groups ≤ P) (hm : w.members ≤ P) (ho : w.oracles ≤ P)
    (recordOffset : Nat) (recordEnv : Environment (F P))
    (recordVar : Var (RecordGroup.Inputs w) (F P))
    (recordInput : eval recordEnv recordVar = RecordGroup.inputOf x)
    (recordHolds : ConstraintsHold.Soundness recordEnv
      ((RecordGroup.main w hg hm ho recordVar).operations recordOffset)) :
    Begin.RecordOk s g G := by
  rw [Begin.RecordOk, state, index, reading]
  exact RecordGroup.record_of_circuit codes frame x hg hm ho
    recordOffset recordEnv recordVar recordInput recordHolds

/-- The remaining group/member predicates are computed from PartState cells. -/
theorem beginRunE_of_circuit (s : H2K.PS) (g : Nat) (G : OnBytes.Group) (n : Nat)
    (w : PartState.FrontSize) (codes : OnBytes.Codes) (frame : T12)
    (x : PartState.FrontCells w (F P))
    (state : s.d.st = (PartState.frontAbs codes frame x).st)
    (index : g = x.group.val) (reading : G = RecordGroup.groupValue codes frame x)
    (hg : w.groups ≤ P) (hm : w.members ≤ P) (ho : w.oracles ≤ P)
    (recordOffset : Nat) (recordEnv : Environment (F P))
    (recordVar : Var (RecordGroup.Inputs w) (F P))
    (recordInput : eval recordEnv recordVar = RecordGroup.inputOf x)
    (recordHolds : ConstraintsHold.Soundness recordEnv
      ((RecordGroup.main w hg hm ho recordVar).operations recordOffset)) :
    FormalAssertion.Soundness (F P) (beginMain n) (BeginBindings s G)
      (fun i => H2K.beginRunE g s = .ok (runInput s G, beginState s g G) ∧
        i.rows = ((runInput s G).rows.size : F P)) := by
  intro offset env input_var input hi hb hh
  have recordOk := beginRecord_of_circuit s g G w codes frame x state index reading
    hg hm ho recordOffset recordEnv recordVar recordInput recordHolds
  obtain ⟨hs, hr⟩ := begin_soundness n offset env input_var input hi trivial hh
  exact ⟨⟨beginRunE_of_spec s g G recordOk input hb hs,
    begin_rows_of_spec s G input hb hs⟩, hr⟩

theorem beginState_frame (s : H2K.PS) (g : Nat) (G : OnBytes.Group) :
    (beginState s g G).d.book = s.d.book ∧
    (beginState s g G).d.roots = s.d.roots ∧
    (beginState s g G).d.opened = s.d.opened ∧
    (beginState s g G).rounds = s.rounds ∧
    (beginState s g G).entries = s.entries ∧
    (beginState s g G).last = s.last ∧
    (beginState s g G).asked = s.asked := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The stub switch and its exact success/refusal behavior -/

def stubParts (out : OnBytes.Switched) (theta : OnBytes.E) : CsParts H2K.PS :=
  { H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) }

theorem csTest_stub (out : OnBytes.Switched) (theta : OnBytes.E)
    (old : OnBytes.SingleRows) (T : OnBytes.SwitchTarget) (g : Nat)
    (others : Array OnBytes.OracleNotice) (s : H2K.PS) :
    csTest (stubParts out theta) old T g others s =
      ((H2K.beginRunE g s).toOption.bind fun b =>
        (H2K.askOwedE b.1.rows.size b.2).toOption.bind fun a =>
          (Own.batch a.d.st g b.1 theta).map fun row => ((out, row, b.1.layout), a)) := by
  simp only [csTest, stubParts, H2K.csParts]
  cases H2K.beginRunE g s <;> simp only [Except.toOption, Option.bind_none, Option.bind_some]
  next b =>
    cases H2K.askOwedE b.1.rows.size b.2 <;>
      simp only [Option.bind_none, Option.bind_some]
    next a => cases Own.batch a.d.st g b.1 theta <;> rfl

theorem csTest_stub_of_parts (out : OnBytes.Switched) (theta : OnBytes.E)
    (g : Nat) (s b a : H2K.PS) (run : OnBytes.RunInput) (row : OnBytes.GroupRow)
    (hb : H2K.beginRunE g s = .ok (run, b))
    (ha : H2K.askOwedE run.rows.size b = .ok a)
    (hbatch : Own.batch a.d.st g run theta = some row) :
    csTest (stubParts out theta) {} (OnBytes.switchTargetStage 0 0 0 0 0) g #[] s =
      some ((out, row, run.layout), a) := by
  rw [csTest_stub, hb]
  simp [Except.toOption, ha, hbatch]

theorem behindJ_refuses_none (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (out : OnBytes.Switched)
    (theta : OnBytes.E) (g : Nat) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (hp : t.pass = .switched out theta g)
    (hn : csTest (stubParts out theta) {} (OnBytes.switchTargetStage 0 0 0 0 0) g #[]
      (lay p [] (cut.getLast?.map (·.entry)) t rs gs) = none) :
    (guardedProximityTestParts.batBehind p j next cut).decide t rs gs =
      .error "the batching behind the switch refuses" := by
  change (behindJ p j next cut).decide t rs gs = _
  simp only [behindJ, hp]
  change (named _ (csTest (stubParts out theta) _ _ _ _ _) >>= _) = _
  rw [hn]
  rfl

/-- Guard (u) is part of this executable, not an assumption that it ignores. -/
theorem behindJ_wrong_form (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (hp : ∀ out theta g, t.pass ≠ .switched out theta g) :
    (guardedProximityTestParts.batBehind p j next cut).decide t rs gs =
      wrongForm "the batching behind the switch" := by
  change (behindJ p j next cut).decide t rs gs = _
  cases h : t.pass <;> simp only [behindJ, h]
  next out theta g => exact False.elim (hp out theta g h)

/-- Unlike the adjacent switch, batBehind has no range wrapper or plan guards.
The range guard belongs to the switch that supplied the carried CS draw. -/
theorem guarded_batBehind_eq (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) :
    guardedProximityTestParts.batBehind p j next cut = behindJ p j next cut := rfl

/-! ## The behind-CS circuit and the guarded-record refinement -/

structure Inputs (n : Nat) (F : Type) where
  begin : BeginInputs n F
  debt : K12Front.OwedInputs F
  roundsLeft : F
deriving ProvableStruct

def Spec (n : Nat) (i : Inputs n (F P)) : Prop :=
  BeginSpec n i.begin ∧ K12Front.OwedSpec i.debt ∧
    i.debt.rows = i.begin.rows ∧ i.roundsLeft = 0

def main (n : Nat) (i : Var (Inputs n) (F P)) : Circuit (F P) Unit := do
  beginCircuit n i.begin
  K12Front.owedCircuit i.debt
  i.debt.rows === i.begin.rows
  i.roundsLeft === 0

instance elaborated (n : Nat) : ElaboratedCircuit (F P) (Inputs n) unit (main n) := by
  elaborate_circuit

theorem soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (main n) (fun _ => True) (Spec n) := by
  circuit_proof_start [main, beginCircuit, K12Front.owedCircuit]
  obtain ⟨hc, hd, hr⟩ := h_input
  simpa [Spec, hc, hd, hr] using h_holds

theorem completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (main n) (fun _ => True) (Spec n) := by
  circuit_proof_start [main, beginCircuit, K12Front.owedCircuit]
  obtain ⟨hc, hd, hr⟩ := h_input
  simpa [Spec, hc, hd, hr] using h_spec

def circuit (n : Nat) : FormalAssertion (F P) (Inputs n) where
  main := main n
  Spec := Spec n
  soundness := soundness n
  completeness := completeness n

def laid (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) : H2K.PS :=
  lay p [] (cut.getLast?.map (·.entry)) t rs gs

def askedState (s : H2K.PS) (g : Nat) (G : OnBytes.Group) : H2K.PS :=
  { beginState s g G with asked := true }

def nextState (p : P12) (t : T12) (out : OnBytes.Switched) (g : Nat)
    (G : OnBytes.Group) (row : OnBytes.GroupRow) : T12 :=
  { t with st := OnBytes.Slice.begun t.st g G
           pass := .claim row (Own.layoutOf t.st G)
           mask := if p.early then out.others[0]? else none }

theorem nextState_frame (p : P12) (t : T12) (out : OnBytes.Switched) (g : Nat)
    (G : OnBytes.Group) (row : OnBytes.GroupRow) :
    (nextState p t out g G row).book = t.book ∧
    (nextState p t out g G row).roots = t.roots ∧
    (nextState p t out g G row).g = t.g ∧
    (nextState p t out g G row).pass = .claim row (Own.layoutOf t.st G) ∧
    (nextState p t out g G row).mask = (if p.early then out.others[0]? else none) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

structure DebtBindings (s : H2K.PS) (i : K12Front.OwedInputs (F P)) : Prop where
  present : i.present = bit s.last.isSome
  asked : i.asked = bit s.asked
  count : ∀ e, s.last = some e → i.count = (e.rows : F P)
  count_lt : ∀ e, s.last = some e → e.rows < P

structure Bindings (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (g : Nat) (G : OnBytes.Group) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) {n : Nat} (i : Inputs n (F P)) : Prop where
  begin : BeginBindings (laid p cut t rs gs) G i.begin
  debt : DebtBindings (beginState (laid p cut t rs gs) g G) i.debt
  rounds : i.roundsLeft = (rs.length : F P)
  rounds_lt : rs.length < P

/-! ## BX-1's circuits, from their actual constraint semantics to Own.batch

The accumulator sums and powers are derived from `BatchRows`: acceptance of the
two existing BX circuits at each row, with shared accumulator/weight cells.
The initial accumulators and weight are literal constants, including the empty
chain. `OwnBatch.Ties.mask` is the named producer spec owned by Batch K10-C.
-/

open FlashVerify.Lane.Batch

/-- A circuit row's constraints and its input/output cell readings. -/
def CircuitRun {I O : TypeMap} [ProvableType I] [ProvableType O]
    (c : FormalCircuit (F P) I O) (i : I (F P)) (o : O (F P)) : Prop :=
  ∃ (offset : Nat) (env : Environment (F P)) (v : Var I (F P)),
    eval env v = i ∧ ConstraintsHold.Soundness env ((c.main v).operations offset) ∧
      eval env (c.output v offset) = o

theorem circuitRun_spec {I O : TypeMap} [ProvableType I] [ProvableType O]
    (c : FormalCircuit (F P) I O) (i : I (F P)) (o : O (F P))
    (ha : c.Assumptions i) (h : CircuitRun c i o) : c.Spec i o := by
  obtain ⟨offset, env, v, hi, hh, ho⟩ := h
  have hs := (c.soundness offset env v i hi ha hh).1
  change c.Spec i (eval env (c.output v offset)) at hs
  rwa [ho] at hs

structure BatchCells where
  x : Ext (F P)
  A : Nat → Ext (F P)
  W : Nat → Ext (F P)
  T : Nat → Ext (F P)
  Dc : Nat → Nat → Ext (F P)
  M : Nat → Nat → Ext (F P)

def BatchCells.acc (c : BatchCells) (k : Nat) : Ext (F P) :=
  if k = 0 then ⟨0, 0, 0⟩ else c.A (k - 1)

def BatchCells.weight (c : BatchCells) (k : Nat) : Ext (F P) :=
  if k = 0 then ⟨1, 0, 0⟩ else c.W (k - 1)

def BatchCells.mask (c : BatchCells) (J k : Nat) : Ext (F P) :=
  if k = 0 then ⟨0, 0, 0⟩ else c.Dc J (k - 1)

def BatchRows (n D : Nat) (c : BatchCells) : Prop :=
  ∀ k < n,
    CircuitRun FlashVerify.Lane.Batch.K10.BatStep
      ⟨c.acc k, c.weight k, c.T k, c.x⟩ ⟨c.acc (k + 1), c.weight (k + 1)⟩ ∧
    CircuitRun (OwnBatch.MaskStep D)
      (Vector.ofFn fun J : Fin D => (⟨c.mask J k, c.weight k, c.M J k⟩ : Triple (F P)))
      (Vector.ofFn fun J : Fin D => c.mask J (k + 1))

/-- The exact BX-1 spec obtained from accepted rows; no recurrence is assumed. -/
theorem batch_spec_of_rows (n D : Nat) (c : BatchCells) (h : BatchRows n D c) :
    OwnBatch.Spec n D (toE c.x) (fun k => toE (c.T k)) (fun J k => toE (c.M J k))
      (toE (c.acc n)) (fun J => toE (c.mask J n)) := by
  apply OwnBatch.chain_spec n D c.x c.acc c.weight c.T c.mask c.M
  · intro k hk
    exact circuitRun_spec _ _ _ trivial (h k hk).1
  · rfl
  · rfl
  · intro k hk J hJ
    have hm := circuitRun_spec _ _ _ trivial (h k hk).2
    simpa [OwnBatch.maskSpec, maddSpec] using hm ⟨J, hJ⟩
  · intro J hJ; rfl

/-- BX-1 discharges Own.batch on the exact begun statement and ordered run. -/
theorem batch_of_rows (S : OnBytes.Statement) (g : Nat) (run : OnBytes.RunInput)
    (theta : OnBytes.E) (c : BatchCells)
    (fits : OwnBatch.Fits S g run) (maskOk : OwnBatch.MaskOk S run)
    (ties : OwnBatch.Ties S run theta (toE c.x) (fun k => toE (c.T k))
      (fun J k => toE (c.M J k)))
    (rows : BatchRows run.rows.size (OwnBatch.maskLen run) c) :
    ∃ row, Own.batch S g run theta = some row ∧
      OwnBatch.Out run row (toE (c.acc run.rows.size)) (fun J => toE (c.mask J run.rows.size)) :=
  (OwnBatch.spec_iff fits maskOk ties).1 (batch_spec_of_rows _ _ c rows)

/-- Named BX-1 obligations only. Fits/MaskOk: PX-R + K12-8's group invariant;
target/draw readings: K12-8; mask contributions: Batch K10-C's maskSum producer. -/
structure BatchContext (s : H2K.PS) (g : Nat) (G : OnBytes.Group)
    (theta : OnBytes.E) (c : BatchCells) : Prop where
  fits : OwnBatch.Fits (beginState s g G).d.st g (runInput s G)
  maskOk : OwnBatch.MaskOk (beginState s g G).d.st (runInput s G)
  ties : OwnBatch.Ties (beginState s g G).d.st (runInput s G) theta (toE c.x)
    (fun k => toE (c.T k)) (fun J k => toE (c.M J k))

theorem guarded_behind_of_spec (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (out : OnBytes.Switched)
    (theta : OnBytes.E) (g : Nat) (G : OnBytes.Group)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    {n : Nat} (i : Inputs n (F P)) (hb : Bindings p cut t g G rs gs i) (hs : Spec n i)
    (recordOk : Begin.RecordOk (laid p cut t rs gs) g G)
    (hp : t.pass = .switched out theta g) (c : BatchCells)
    (ctx : BatchContext (laid p cut t rs gs) g G theta c)
    (rows : BatchRows (runInput (laid p cut t rs gs) G).rows.size
      (OwnBatch.maskLen (runInput (laid p cut t rs gs) G)) c) :
    ∃ row, t.st.groups[g]? = some G ∧
      (guardedProximityTestParts.batBehind p j next cut).planOk = true ∧
      (guardedProximityTestParts.batBehind p j next cut).decide t rs gs =
        .ok (nextState p t out g G row) ∧
      OwnBatch.Out (runInput (laid p cut t rs gs) G) row
        (toE (c.acc (runInput (laid p cut t rs gs) G).rows.size))
        (fun J => toE (c.mask J (runInput (laid p cut t rs gs) G).rows.size)) := by
  have hbegin := beginRunE_of_spec (laid p cut t rs gs) g G recordOk i.begin hb.begin hs.1
  have hg' : t.st.groups[g]? = some G := recordOk.1
  have hcount := begin_rows_of_spec (laid p cut t rs gs) G i.begin hb.begin hs.1
  have hdb : K12Front.OwedBindings (runInput (laid p cut t rs gs) G).rows.size
      (beginState (laid p cut t rs gs) g G) i.debt :=
    ⟨hb.debt.present, hb.debt.asked, hb.debt.count, hs.2.2.1.trans hcount,
      hb.debt.count_lt, hb.begin.rows_lt⟩
  have hdebt := K12Front.askOwed_of_spec _ _ i.debt hdb hs.2.1
  obtain ⟨row, hbatch, hout⟩ := batch_of_rows _ g _ theta c ctx.fits ctx.maskOk ctx.ties rows
  have hcs := csTest_stub_of_parts out theta g (laid p cut t rs gs)
    (beginState (laid p cut t rs gs) g G) (askedState (laid p cut t rs gs) g G)
    (runInput (laid p cut t rs gs) G) row hbegin hdebt hbatch
  have hzero : rs.length = 0 := nat_eq_of_cast_eq hb.rounds_lt (by decide)
    (hb.rounds.symm.trans hs.2.2.2)
  have hrs : rs = [] := List.length_eq_zero_iff.mp hzero
  refine ⟨row, hg', rfl, ?_, hout⟩
  change (behindJ p j next cut).decide t rs gs = _
  simp only [behindJ, hp]
  change (named _ (csTest (stubParts out theta) _ _ _ _ (laid p cut t rs gs)) >>= _) = _
  rw [hcs]
  simp [named, bind, Except.bind, back, need, askedState, beginState, laid, lay,
    keyed, hrs, runInput, nextState, pure, Except.pure]

theorem guarded_behind_of_circuit (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (out : OnBytes.Switched)
    (theta : OnBytes.E) (g : Nat) (G : OnBytes.Group)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (n : Nat)
    (w : PartState.FrontSize) (codes : OnBytes.Codes) (frame : T12)
    (x : PartState.FrontCells w (F P))
    (state : t.st = (PartState.frontAbs codes frame x).st)
    (index : g = x.group.val) (reading : G = RecordGroup.groupValue codes frame x)
    (hgroups : w.groups ≤ P) (hmembers : w.members ≤ P) (horacles : w.oracles ≤ P)
    (recordOffset : Nat) (recordEnv : Environment (F P))
    (recordVar : Var (RecordGroup.Inputs w) (F P))
    (recordInput : eval recordEnv recordVar = RecordGroup.inputOf x)
    (recordHolds : ConstraintsHold.Soundness recordEnv
      ((RecordGroup.main w hgroups hmembers horacles recordVar).operations recordOffset))
    (hp : t.pass = .switched out theta g) (c : BatchCells)
    (ctx : BatchContext (laid p cut t rs gs) g G theta c)
    (rows : BatchRows (runInput (laid p cut t rs gs) G).rows.size
      (OwnBatch.maskLen (runInput (laid p cut t rs gs) G)) c) :
    FormalAssertion.Soundness (F P) (main n) (Bindings p cut t g G rs gs)
      (fun _ => ∃ row, t.st.groups[g]? = some G ∧
        (guardedProximityTestParts.batBehind p j next cut).planOk = true ∧
        (guardedProximityTestParts.batBehind p j next cut).decide t rs gs =
          .ok (nextState p t out g G row) ∧
        OwnBatch.Out (runInput (laid p cut t rs gs) G) row
          (toE (c.acc (runInput (laid p cut t rs gs) G).rows.size))
          (fun J => toE (c.mask J (runInput (laid p cut t rs gs) G).rows.size))) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hr⟩ := soundness n offset env input_var input hi trivial hh
  have recordOk := beginRecord_of_circuit (laid p cut t rs gs) g G w codes frame x
    state index reading hgroups hmembers horacles recordOffset recordEnv recordVar recordInput recordHolds
  exact ⟨guarded_behind_of_spec p j next cut t out theta g G rs gs
    input hb hs recordOk hp c ctx rows, hr⟩

end FlashVerify.Lane.Prox.K12Group
