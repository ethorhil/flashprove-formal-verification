import FlashVerify.Lane.Prox.K12ChunkSchedule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Relation-independent duties of the contract-17 plan. Transcript progress
is deliberately not identified with semantic sequence progress. -/
namespace FlashVerify.Lane.Prox.K12ChunkDuties

open FlashVerify.Contract FlashVerify.Pilot.ChunkVmM
open K12Kind (Instance)
open K12ChunkSchedule

/-- Geometry only: no claim, coefficient or form is consulted by this check. -/
def StageLegal (i : Instance) (r : Row) : Prop :=
  r.stage < (K12Kind.stages i).length ∧ r.item = 0 ∧
  match r.shape with
  | .front | .bat => r.stage = 0 ∧ r.round = 0
  | .foldStart => r.stage + 1 < (K12Kind.stages i).length ∧ r.round = 0
  | .foldRound => r.stage + 1 < (K12Kind.stages i).length ∧
      r.round < (K12Shapes.stageAt i r.stage).k
  | .switch => r.stage + 1 < (K12Kind.stages i).length ∧ r.round = 0
  | .behindBatch => 0 < r.stage ∧ r.round = 0
  | .baseRead => r.stage + 1 = (K12Kind.stages i).length ∧ r.round = 0
  | .settle | .base => False

instance (i : Instance) (r : Row) : Decidable (StageLegal i r) := by
  unfold StageLegal
  cases r.shape <;> infer_instance

theorem stages_legal (i : Instance) : ∀ r ∈ (stages i).flatten, StageLegal i r := by
  cases i <;> decide +kernel

theorem progress_zero (i : Instance) (ns : List Nat) : progress i ns 0 = 0 :=
  progOf_zero _ _ _ _

theorem progress_succ (i : Instance) (ns : List Nat) (j : Nat) (r : Row)
    (hr : (chunks i ns).flatten[j]? = some r) :
    progress i ns (j + 1) = progress i ns j + roundsPerRow r :=
  progOf_succ _ _ _ _ _ _ (by simpa only [Nat.zero_add] using hr)

theorem progress_mono (i : Instance) (ns : List Nat) : Monotone (progress i ns) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (progOf_le roundsPerRow (chunks i ns).flatten 0 0 j).2

/-- Public window of the global plan, with its globally keyed lookup. -/
def slice (i : Instance) (ns : List Nat) (off n : Nat) : List (PlanE 9 10) :=
  planSlice (fullPlan i ns) off (off + n)

theorem slice_length (i : Instance) (ns : List Nat) (off n : Nat) :
    (slice i ns off n).length ≤ n := by
  simpa only [slice, Nat.add_sub_cancel_left] using
    FlashVerify.Pilot.ChunkVmM.slice_length (fullPlan i ns) off (off + n)

def check (i : Instance) (ns : List Nat) (off n : Nat) (name : String)
    (hpos : off + n < P) : PlanCheck 9 10 :=
  PlanCheck.table name off (slice i ns off n)
    (by have := slice_length i ns off n; omega) (by decide +kernel)

/-- Read-back authenticates the row and all ten constants, including both
transcript counters and the next shape. It works at every chunk offset. -/
theorem authenticated (i : Instance) (ns : List Nat) (off n : Nat) (s : Fin 9)
    (p : Nat) (a : Vector (F P) 10) (hp : p < off + n)
    (h : tableAt off (slice i ns off n) s p a) :
    ∃ r, (chunks i ns).flatten[p]? = some r ∧ s = shapeId r.shape ∧
      a = auxOf (shapeId r.shape, constants i ns p r) := by
  obtain ⟨hlo, b, hb, ha⟩ := h
  rw [slice, slice_get 9 10 (fullPlan i ns) off (off + n) p hlo hp] at hb
  exact K12ChunkSchedule.authenticated i ns s p a ⟨Nat.zero_le _, b, by simpa using hb, ha⟩

theorem next_shape (i : Instance) (ns : List Nat) (p : Nat) (r : Row) :
    (constants i ns p r)[3] =
      (((chunks i ns).flatten[p + 1]?).map fun x => (shapeId x.shape).val).getD 9 := rfl

theorem counters (i : Instance) (ns : List Nat) (p : Nat) (r : Row) :
    (constants i ns p r)[8] = progress i ns p ∧
    (constants i ns p r)[9] = progress i ns (p + 1) := ⟨rfl, rfl⟩

/-- Public settle chunks cover every item exactly once, in order, even if
some chunk sizes are zero. This rules out gaps and repetitions in the plan. -/
theorem settle_items (off : Nat) (ns : List Nat) :
    ((settlePlan off ns).flatten.map (·.item)) = List.range' off ns.sum := by
  induction ns generalizing off with
  | nil => simp [settlePlan]
  | cons n ns ih =>
    simp only [settlePlan, List.flatten_cons, List.map_append, List.map_map,
      Function.comp_def, ih, List.sum_cons]
    rw [← List.range'_append_1]
    simp only [List.range'_eq_map_range]

theorem settle_items_nodup (ns : List Nat) :
    ((settlePlan 0 ns).flatten.map (·.item)).Nodup := by
  rw [settle_items]
  exact List.nodup_range'

end FlashVerify.Lane.Prox.K12ChunkDuties
