import FlashVerify.Lane.Prox.K12View

/-! Why the state relation also needs dimensional validity at batching sites.
These ordered forms have the same exact shape and common zero Delta decomposition.
An insertion beyond their tensor dimensions destroys value agreement. This is a malformed
input obstruction, not a claim of different whole-kind acceptance on reachable states. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction
open OnBytes VerifiableInference.Desc

def cancelForm (s : E) : Form :=
  { tensors := [{ scalar := s }, { scalar := subE zeroE s, pairs := [(oneE, oneE)] }] }

theorem cancelForm_order (s : E) : StoreOrder (cancelForm s) := by
  simp [StoreOrder, OnBytes.Slice.ProxRun.OrderForm, cancelForm, Tensor.InOrder]

theorem cancelForm_value (s : E) (j : Nat) : Model.Reading.gl.val ((cancelForm s).entry j) = 0 := by
  simp [Form.entry_val, cancelForm, Tensor.entry_val, Tensor.denseVal, pairsVal,
    Model.Reading.gl.one, Model.Reading.gl.sub, Model.Reading.gl.zero]

theorem cancelForm_view (s t : E) : SameDeltaView (cancelForm s) (cancelForm t) :=
  ⟨rfl, fun j => (cancelForm_value s j).trans (cancelForm_value t j).symm⟩

theorem cancelForm_split (s : E) :
    FlashVerify.Lane.Batch.K10Delta.CSplit Model.Reading.gl (cancelForm s) {} {} := by
  intro j
  simp only [cancelForm_value, Form.entry_empty, zero_add]

theorem cancelForm_insert_val (s : E) :
    Model.Reading.gl.val (((cancelForm s).insertChoice 2 1 0).entry 1) =
      -Model.Reading.gl.val s := by
  simp [Form.entry_val, Form.insertChoice, cancelForm, Tensor.entry_val, Tensor.denseVal,
    Tensor.insertChoice, choicePairs, pairsVal, Model.Reading.gl.one, Model.Reading.gl.zero,
    Model.Reading.gl.sub]

/-- The dimension premises of `insertChoice_view_congr` cannot be dropped, even under order. -/
theorem insertChoice_not_view :
    StoreOrder (cancelForm oneE) ∧ StoreOrder (cancelForm zeroE) ∧
    SameDeltaView (cancelForm oneE) (cancelForm zeroE) ∧
    ¬ SameDeltaView ((cancelForm oneE).insertChoice 2 1 0)
      ((cancelForm zeroE).insertChoice 2 1 0) := by
  refine ⟨cancelForm_order _, cancelForm_order _, cancelForm_view _ _, ?_⟩
  intro h
  have hv := h.2 1
  rw [cancelForm_insert_val, cancelForm_insert_val,
    Model.Reading.gl.one, Model.Reading.gl.zero] at hv
  simp at hv

/-- A destination with two four-row members. Its layout has three row bits, so batching the
first member inserts one choice bit at position two. These forms deliberately lack that room. -/
def behindInput (s : E) : K12.T12 :=
  { st := {
      codes := { base := #[⟨2, 1, 0⟩], mask := #[⟨2, 1, 0⟩] }
      oracles := #[{ shape := { code := 0, mainRows := 4 } },
                   { shape := { code := 0, mainRows := 4 } }]
      groups := #[{
        code := 0
        members := #[0, 1]
        kept := #[false, false]
        rows := #[{ forms := #[⟨0, cancelForm s⟩] }] }] }
    book := {}, roots := 0, g := 0,
    pass := .switched {} oneE 0, mask := none }

def behindCut : List Fmt.DeclaredRound := [{ entry := { name := "CS", rows := 1 } }]
def behindPlan : K12.P12 :=
  { place := default
    nums := { rows := 1, work := 0, stages := [], ownMask := false, first := [], free := 0, firstTree := 0 }
    idx := [], oracles := [], before := [], answers := 1, early := false }

def behindResult (s : E) : Except String K12.T12 :=
  (K12.guardedProximityTestParts.batBehind behindPlan 0 default behindCut).decide
    (behindInput s) [] []

def passCoefficient : K12.Passing → E
  | .claim row _ => row.c.entry 1
  | _ => zeroE

def behindCoefficient (s : E) : E :=
  match behindResult s with
  | .ok t => passCoefficient t.pass
  | _ => zeroE

theorem behind_inputs_view (s t : E) : SEquiv (behindInput s) (behindInput t) := by
  have hv := (formObs_eq_iff _ _).2 (cancelForm_view s t)
  simp [SEquiv, behindInput, statementObs, oracleObs, groupObs, rowObs, mainObs, hv, passObs]

theorem behind_inputs_order (s : E) : StateOrder (behindInput s) := by
  simp [StateOrder, behindInput, OnBytes.Slice.ProxRun.OrderRow,
    OnBytes.Slice.ProxRun.OrderForm, cancelForm, Tensor.InOrder]

theorem behind_both_succeed :
    (behindResult oneE).isOk = true ∧ (behindResult zeroE).isOk = true := by
  decide +kernel

theorem behind_coefficients_differ : behindCoefficient oneE ≠ behindCoefficient zeroE := by
  decide +kernel

def behindOutput (s : E) : K12.T12 := (behindResult s).toOption.getD (behindInput s)

theorem behind_returns {s : E} (h : (behindResult s).isOk = true) :
    behindResult s = .ok (behindOutput s) := by
  unfold behindOutput
  cases he : behindResult s with
  | error e => simp [he, Except.isOk, Except.toBool] at h
  | ok t => rfl

theorem behind_output_coefficient {s : E} (h : (behindResult s).isOk = true) :
    behindCoefficient s = passCoefficient (behindOutput s).pass := by
  unfold behindCoefficient
  rw [behind_returns h]

theorem passCoefficient_congr {a b : K12.Passing} (h : passObs a = passObs b) :
    passCoefficient a = passCoefficient b := by
  cases a <;> cases b <;> simp [passObs] at h <;> try rfl
  rename_i row L row' L'
  have hv : formObs row.c = formObs row'.c := congrArg (fun x => x.2.1) h.1
  exact entry_eq_of_delta ((formObs_eq_iff _ _).1 hv).2 1

/-- The common view plus StoreOrder is not an invariant of the actual guarded behind part
on all states. A reachability/dimensional-validity conjunct must exclude these inputs. -/
theorem behind_outputs_not_view : ¬ SEquiv (behindOutput oneE) (behindOutput zeroE) := by
  intro h
  apply behind_coefficients_differ
  rw [behind_output_coefficient behind_both_succeed.1,
    behind_output_coefficient behind_both_succeed.2]
  exact passCoefficient_congr h.2.2

open FlashVerify.Contract FlashVerify.Compose K12Stages

theorem behind_not_partTransport (ft : Nat) :
    ¬ Composition.PartTransport ft
      (fun t t' => SEquiv t t' ∧ StateOrder t ∧ StateOrder t')
      ((K12.guardedProximityTestParts.batBehind behindPlan 0 default behindCut).at
        "behind" default [] : Block K12.T12 Unit) := by
  intro transport
  let b : Block K12.T12 Unit :=
    (K12.guardedProximityTestParts.batBehind behindPlan 0 default behindCut).at "behind" default []
  have hstep (s : E) (hs : (behindResult s).isOk = true) :
      blockStep ft b (behindInput s) ([], []) = some (behindOutput s) := by
    exact blockStep_of_decide b ([], []) _ _ rfl rfl (behind_returns hs)
  obtain ⟨out', hout', hrel⟩ := transport ([], []) _ _ _
    ⟨behind_inputs_view _ _, behind_inputs_order _, behind_inputs_order _⟩
    (hstep oneE behind_both_succeed.1)
  rw [hstep zeroE behind_both_succeed.2] at hout'
  cases hout'
  exact behind_outputs_not_view hrel.1

end FlashVerify.Lane.Prox.K12CoeffIndep.Obstruction
