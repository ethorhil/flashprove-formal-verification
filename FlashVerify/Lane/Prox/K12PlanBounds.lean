import FlashVerify.Lane.Prox.K12Instances
import FlashVerify.Lane.Prox.K12ViewRows

/-! Public numeric budgets for all K12 maker checkpoints. Runtime addresses are
bounded separately by RowIn: their values can depend on transcript positions and
cannot be decided from a stage list. StateBounds is the attachment of the public
budgets to the actual layouts and stored row metadata, not a transport premise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes OnBytes.Means VerifiableInference.Desc

/-- A terminal group still has one row bit, although its stage has k = 0. -/
def stageRowBits (s : Fmt.M1.Stage) : Nat := max 1 s.k

/-- Main/mask table widths, fold arity, and position ranges. These numbers
are taken from the stored plan, never from a coefficient-bearing Form. -/
def stageBounds (s : Fmt.M1.Stage) : Bool :=
  decide (stageRowBits s + ceilLog2 s.C.l ≤ 63) &&
  decide (s.h + ceilLog2 s.Z.l ≤ 63) &&
  decide (s.h ≤ stageRowBits s) &&
  decide (s.C.a ≤ 32 ∧ s.Z.a ≤ 32) &&
  decide (0 < s.C.l ∧ 0 < s.Z.l)

/-- The old folded width fits the next main cut and table. This is precisely
the dimensional budget used by switchLift's two insertions. -/
def linkBounds (a b : Fmt.M1.Stage) : Bool :=
  decide (b.k ≤ ceilLog2 a.C.l) &&
  decide (ceilLog2 a.C.l = b.k + ceilLog2 b.C.l)

/-- One decidable certificate for every stage and adjacent switch. Source
term/unit/run bounds and dense slices are attached by StateBounds below. -/
def PlanBounds (plan : List Fmt.M1.Stage) : Prop :=
  plan.all stageBounds = true ∧
    (plan.zip plan.tail).all (fun ab => linkBounds ab.1 ab.2) = true

instance (plan : List Fmt.M1.Stage) : Decidable (PlanBounds plan) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem planBounds_stage {plan : List Fmt.M1.Stage} (h : PlanBounds plan)
    {s : Fmt.M1.Stage} (hs : s ∈ plan) :
    stageRowBits s + ceilLog2 s.C.l ≤ 63 ∧
      s.h + ceilLog2 s.Z.l ≤ 63 := by
  have hb := List.all_eq_true.mp h.1 s hs
  simp only [stageBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1.1.1.1, hb.1.1.1.2⟩

theorem planBounds_fold {plan : List Fmt.M1.Stage} (h : PlanBounds plan)
    {s : Fmt.M1.Stage} (hs : s ∈ plan) :
    s.k + ceilLog2 s.C.l ≤ 63 := by
  have hb := (planBounds_stage h hs).1
  have hk : s.k ≤ stageRowBits s := Nat.le_max_right _ _
  omega

theorem planBounds_switch {plan : List Fmt.M1.Stage} (h : PlanBounds plan)
    {a b : Fmt.M1.Stage} (hab : (a, b) ∈ plan.zip plan.tail) :
    b.k ≤ ceilLog2 a.C.l ∧
      ceilLog2 a.C.l + (b.k - b.k) ≤ b.k + ceilLog2 b.C.l ∧
      b.k + ceilLog2 b.C.l ≤ 63 := by
  have hb := List.all_eq_true.mp h.2 (a, b) hab
  simp only [linkBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨hb.1, by omega,
    planBounds_fold h (List.mem_of_mem_tail (List.of_mem_zip hab).2)⟩

/-! These proofs reduce only K12Instances' typed stage lists. -/
theorem proof_1_2_planBounds : PlanBounds K12Instances.proof_1_2 := by decide +kernel
theorem proof_2_9_planBounds : PlanBounds K12Instances.proof_2_9 := by decide +kernel
theorem proof_2_10_planBounds : PlanBounds K12Instances.proof_2_10 := by decide +kernel
theorem proof_3_2_planBounds : PlanBounds K12Instances.proof_3_2 := by decide +kernel
theorem key_1_5_planBounds : PlanBounds K12Instances.key_1_5 := by decide +kernel
theorem key_2_9_planBounds : PlanBounds K12Instances.key_2_9 := by decide +kernel
theorem key_2_10_planBounds : PlanBounds K12Instances.key_2_10 := by decide +kernel
theorem key_3_2_planBounds : PlanBounds K12Instances.key_3_2 := by decide +kernel
theorem link_7_planBounds : PlanBounds K12Instances.link_7 := by decide +kernel

/-- Numeric term slices, variable counts, and all addresses consumed by
batch. TensorOk includes dense-slot distinctness and slice-end bounds. The
coefficient-bearing dense-pair identity remains in StateOrder. -/
def RowBounds (S : Statement) (r : Row) : Prop :=
  (∀ t ∈ r.terms.toList,
    K12Shape.TensorOk (S.tableBits t.oracle t.part) (First.Shape.tensorSh t.v)) ∧
  (∀ u ∈ r.units.toList, u.index < 2 ^ S.tableBits u.oracle u.part) ∧
  (∀ w ∈ r.runs.toList, 0 < w.coeffs.size ∧ 1 ≤ w.step ∧
    w.first + w.step * (w.coeffs.size - 1) < 2 ^ S.tableBits w.oracle w.part)

/-- Attachment to actual stored public metadata. Layout budgets apply to
every group, so behind-batch is covered even though it has no combineAt guard.
No coefficient values, output states, or part-transport propositions occur. -/
def StateBounds (t : K12.T12) : Prop :=
  (∀ o : Nat, t.st.tableBits o .main ≤ 63 ∧ t.st.tableBits o .mask ≤ 63) ∧
  (∀ g L, t.st.layout g = some L →
    L.k + L.logEll ≤ 63 ∧ L.h + L.logEllZk ≤ 63) ∧
  (∀ g ∈ t.st.groups.toList, ∀ r ∈ g.rows.toList, RowBounds t.st r) ∧
  (∀ o ∈ t.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowBounds t.st r)

/-- The common invariant includes the single plan certificate, its concrete
metadata attachment, shape envelopes, stored coefficient order, and RowIn. -/
def PlanRel (plan : List Fmt.M1.Stage) (E : K12.T12 → K12.T12 → Prop)
    (t t' : K12.T12) : Prop :=
  PlanBounds plan ∧ RowsRel E t t' ∧ StateBounds t ∧ StateBounds t'

theorem planRel_refl {plan : List Fmt.M1.Stage} (hp : PlanBounds plan)
    (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E) {t : K12.T12}
    (hs : StateShape t) (ho : StateOrder t) (hr : StateRows t) (hb : StateBounds t) :
    PlanRel plan E t t := ⟨hp, rowsRel_refl E hrefl hs ho hr, hb, hb⟩

/-- All source-row scalar-index bounds follow from RowIn. They are not new
assumptions about coefficient values or the challenge. -/
theorem rowIn_indices {S : Statement} {G : Group} {r : Row} (h : RowIn S G r) :
    (∀ u ∈ r.units.toList, u.index < 2 ^ S.tableBits u.oracle u.part) ∧
    (∀ w ∈ r.runs.toList, 0 < w.coeffs.size ∧ 1 ≤ w.step ∧
      w.first + w.step * (w.coeffs.size - 1) < 2 ^ S.tableBits w.oracle w.part) := by
  constructor
  · intro u hu
    exact (placeOk_iff _ _ _ _ _ _).mp (h.units u hu) |>.2.2.2
  · intro w hw
    have hr := h.runs w hw
    exact ⟨hr.1, hr.2.1, (placeOk_iff _ _ _ _ _ _).mp hr.2.2 |>.2.2.2⟩

/-- The entire previously missing numeric term check is supplied by the
rowL guard; unlike RowIn, this includes dense slices and the 63-variable cap. -/
theorem rowL_bounds {S : Statement} {g : Nat} {r : Row}
    (h : Ground.ok (Ground.rowL S g r) = true) : RowBounds S r := by
  obtain ⟨G, _, hi⟩ := rowL_rows h
  refine ⟨?_, rowIn_indices hi⟩
  intro t ht
  have hok := rowL_terms_ok h t ht
  have hp := (placeOk_iff _ _ _ _ _ _).mp (hi.terms t ht)
  have hfit : Own.formFits (Form.ofTensor t.v) t.v.vars = true := by
    apply (Own.formFits_iff _ _).mpr
    refine ⟨?_, fun e he => nomatch he⟩
    intro v hv
    have he : v = t.v := List.mem_singleton.mp hv
    subst v
    refine ⟨rfl, ?_⟩
    rw [Own.tensorInOrder_agrees] at hok
    exact (Own.tensorInOrder_iff _).mp hok
  have hs := (K12Shape.safe_of_fit hfit).1
  rw [← hp.2.2.1]
  exact hs.tensors (First.Shape.tensorSh t.v) (List.mem_singleton_self _)

theorem front_plan_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (laid : K12.Laid) (name : String) (place : Place) :
    Composition.PartTransport ft (PlanRel plan SEquiv)
      ((K12.guardedProximityTestParts.front p).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  change ∃ out', (K12.guardedProximityTestParts.front p).decide t' rs gs = .ok out' ∧ _
  rw [front_decide_checks] at hd ⊢
  rw [← frontChecks_congr p hr.2.1.1.1 hr.2.1.1.2.1.2 hr.2.1.1.2.2.2]
  cases hcheck : frontChecks p t with
  | error e => simp [hcheck, Except.map] at hd
  | ok u =>
    simp only [hcheck, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

end FlashVerify.Lane.Prox.K12CoeffIndep
