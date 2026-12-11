import FlashVerify.Lane.Prox.K12ViewShape

/-! ShapeOk on every stored Form is necessary, but by itself is not a
preserved state invariant of behind-batching. A raw Row.unit is not a Form,
and the behind part does not check RowIn before turning it into one.
This is an invariant-closure obstruction on malformed inputs, not a
coefficient-independence or reachable-acceptance counterexample.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction
open OnBytes VerifiableInference.Desc

def unitInput : K12.T12 :=
  { st := {
      codes := { base := #[⟨2, 1, 0⟩], mask := #[⟨2, 1, 0⟩] }
      oracles := #[{ shape := { code := 0, mainRows := 1 } }]
      groups := #[{ code := 0, members := #[0], kept := #[false], rows := #[{ units := #[{ oracle := 0, part := .main, index := 2, coeff := oneE }] }] }] }
    book := {}, roots := 0, g := 0, pass := .switched {} oneE 0, mask := none }

def unitCut : List Fmt.DeclaredRound := [{ entry := { name := "CS", rows := 1 } }]

def unitPlan : K12.P12 :=
  { place := default
    nums := { rows := 1, work := 0, stages := [], ownMask := false, first := [], free := 0, firstTree := 0 }
    idx := [], oracles := [], before := [], answers := 1, early := false }

def unitResult : Except String K12.T12 :=
  (K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).decide unitInput [] []

def unitOutput : K12.T12 := unitResult.toOption.getD unitInput

def pendingFits (t : K12.T12) : Bool :=
  match t.pass with
  | .claim r L => K12Shape.formFitsS (K12Shape.shape r.c) (L.k + L.logEll)
  | _ => true

theorem stateShape_pendingFits {t : K12.T12} (h : StateShape t) : pendingFits t = true := by
  have hpass := h.2.2
  cases hp : t.pass with
  | claim r L =>
    rw [hp] at hpass
    simpa only [pendingFits, hp] using (K12Shape.formOk_iff _ _).mp hpass.1
  | nothing => simp only [pendingFits, hp]
  | single r dest => simp only [pendingFits, hp]
  | switched out theta dest => simp only [pendingFits, hp]

theorem unit_input_shape : StateShape unitInput := by
  simp [StateShape, RowShape, unitInput]

theorem unit_input_order : StateOrder unitInput := by
  simp [StateOrder, unitInput, OnBytes.Slice.ProxRun.OrderRow]

/-- Every stored Form is empty and valid at its actual oracle width. The bad
summand is a unit, so no strengthening of FormShapeView alone excludes it. -/
theorem unit_input_rel (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E) :
    ShapeRel E unitInput unitInput :=
  shapeRel_refl E hrefl unit_input_shape unit_input_order

theorem unit_succeeds : unitResult.isOk = true := by
  decide +kernel

theorem unit_returns : unitResult = .ok unitOutput := by
  have h := unit_succeeds
  unfold unitOutput
  cases hr : unitResult with
  | error e => simp [hr, Except.isOk, Except.toBool] at h
  | ok t => rfl

/-- The resulting one-variable Form has an entry at index 4, outside its cube. -/
theorem unit_output_bad_fit : pendingFits unitOutput = false := by
  decide +kernel

theorem unit_output_entries :
    (match unitOutput.pass with
      | .claim r L => (L.k + L.logEll, r.c.entries.map Prod.fst)
      | _ => (0, [])) = (1, [4]) := by
  decide +kernel

theorem unit_oracle_width : unitInput.st.tableBits 0 .main = 0 := by
  decide +kernel

theorem unit_output_not_shape : ¬ StateShape unitOutput := by
  intro h
  have hf := stateShape_pendingFits h
  rw [unit_output_bad_fit] at hf
  cases hf

/-- The exact missing source premise is RowIn's unit/place bound. -/
theorem unit_row_not_in :
    OnBytes.Means.rowInB unitInput.st
      (unitInput.st.groups.getD 0 default)
      ((unitInput.st.groups.getD 0 default).rows.getD 0 default) = false := by
  decide +kernel

theorem unit_group_ok :
    OnBytes.Means.groupOkB unitInput.st (unitInput.st.groups.getD 0 default) = true := by
  decide +kernel

theorem unit_layout_small :
    (Own.layoutOf unitInput.st (unitInput.st.groups.getD 0 default)).k +
      (Own.layoutOf unitInput.st (unitInput.st.groups.getD 0 default)).logEll ≤ 63 := by
  decide +kernel

open FlashVerify.Contract FlashVerify.Compose K12Stages

/-- Even choosing an arbitrary normalized equivalence cannot fix invariant
closure: ShapeOk/StoreOrder alone do not imply valid non-Form row summands. -/
theorem behind_not_shape_partTransport (ft : Nat)
    (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E) :
    ¬ Composition.PartTransport ft (ShapeRel E)
      ((K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).at
        "behind" default [] : Block K12.T12 Unit) := by
  intro transport
  let b : Block K12.T12 Unit :=
    (K12.guardedProximityTestParts.batBehind unitPlan 0 default unitCut).at
      "behind" default []
  have hs : blockStep ft b unitInput ([], []) = some unitOutput :=
    blockStep_of_decide b ([], []) _ _ rfl rfl unit_returns
  obtain ⟨out', hout', hrel⟩ := transport ([], []) _ _ _ (unit_input_rel E hrefl) hs
  rw [hs] at hout'
  cases hout'
  exact unit_output_not_shape hrel.2.1.1

end FlashVerify.Lane.Prox.K12CoeffIndep.ShapeObstruction
