import FlashVerify.Lane.Prox.K12ChunkPlan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Contract 17's replacement schedule. The C0/MS-1 schedule is retained as
the source of stage geometry, not used as a claim-computing stage circuit.
The final two rounds are baseRead. Only after these rounds and the settle
chunks is BASE committed. Settle chunk sizes are parameters supplied by
K12-ST's eventual cap evidence, never prover-selected counts. -/
namespace FlashVerify.Lane.Prox.K12ChunkSchedule

open K12Kind (Instance)

inductive Shape where
  | front | bat | foldStart | foldRound | switch | behindBatch | baseRead
  | settle | base
  deriving DecidableEq, Repr

structure Row where
  shape : Shape
  stage : Nat := 0
  round : Nat := 0
  /-- Global settle item index, fixed by the plan. -/
  item : Nat := 0
  deriving DecidableEq, Repr

/-- Legacy entry/exit tags cannot occur in body/segments. The fallback is
baseRead, not BASE: no stage row is permitted to compute the final claim. -/
def stageShape : K12Shapes.Shape → Shape
  | .front => .front | .bat => .bat | .foldStart => .foldStart
  | .foldRound => .foldRound | .switch => .switch | .behindBatch => .behindBatch
  | .base | .entry | .exit => .baseRead

def stageRow (r : K12Shapes.Row) : Row := ⟨stageShape r.shape, r.stage, r.round, 0⟩

def stages (i : Instance) : List (List Row) := (K12Shapes.segments i).map (List.map stageRow)

def settlePlan : Nat → List Nat → List (List Row)
  | _, [] => []
  | off, n :: ns =>
    ((List.range n).map fun j => ⟨.settle, 0, 0, off + j⟩) :: settlePlan (off + n) ns

/-- This family contains no run-front start chunk. Global cut indices are
supplied by 4.7; the final singleton commits BASE's saved transcript views. -/
def chunks (i : Instance) (settleSizes : List Nat) : List (List Row) :=
  stages i ++ settlePlan 0 settleSizes ++ [[⟨.base, (K12Kind.stages i).length - 1, 0, 0⟩]]

def roundsPerRow (r : Row) : Nat :=
  match r.shape with
  | .bat | .foldStart | .foldRound => 1
  | .switch | .baseRead => 2
  | _ => 0

theorem stage_no_claim (r : K12Shapes.Row) :
    (stageRow r).shape ≠ .base ∧ (stageRow r).shape ≠ .settle := by
  cases hs : r.shape <;> simp [stageRow, stageShape, hs]

theorem stage_geometry (i : Instance) :
    (stages i).map List.length = (K12Shapes.segments i).map List.length := by
  simp [stages, List.map_map, Function.comp_def]

theorem stage_rounds (i : Instance) :
    (((stages i).flatten).map roundsPerRow).sum = K12Kind.roundCount i := by
  cases i <;> decide +kernel

/-- BASE's transcript is frozen before settling starts. In particular the
final BASE row must reuse these views and cannot draw another challenge. -/
theorem stage_last (i : Instance) :
    (stages i).flatten.getLast? =
      some ⟨.baseRead, (K12Kind.stages i).length - 1, 0, 0⟩ := by
  cases i <;> decide +kernel

theorem settle_rounds (off : Nat) (ns : List Nat) :
    (((settlePlan off ns).flatten).map roundsPerRow).sum = 0 := by
  induction ns generalizing off with
  | nil => rfl
  | cons n ns ih =>
    simp only [settlePlan, List.flatten_cons, List.map_append, List.sum_append]
    rw [ih]
    simp [List.map_map, Function.comp_def, roundsPerRow]

theorem rounds_total (i : Instance) (ns : List Nat) :
    (((chunks i ns).flatten).map roundsPerRow).sum = K12Kind.roundCount i := by
  simp only [chunks, List.flatten_append, List.map_append, List.sum_append]
  rw [stage_rounds, settle_rounds]
  simp [roundsPerRow]

theorem chunk_count (i : Instance) (ns : List Nat) :
    (chunks i ns).length = (K12Shapes.segments i).length + ns.length + 1 := by
  have hs (off : Nat) : (settlePlan off ns).length = ns.length := by
    induction ns generalizing off with
    | nil => rfl
    | cons n ns ih => simp [settlePlan, ih]
  simp [chunks, stages, hs, Nat.add_assoc]

theorem base_last (i : Instance) (ns : List Nat) :
    (chunks i ns).getLast? = some [⟨.base, (K12Kind.stages i).length - 1, 0, 0⟩] := by
  simp [chunks]

theorem stage_no_base (i : Instance) :
    ∀ r ∈ (stages i).flatten, r.shape ≠ .base ∧ r.shape ≠ .settle := by
  intro r hr
  obtain ⟨rs, hrs, hr⟩ := List.mem_flatten.mp hr
  obtain ⟨old, _, rfl⟩ := List.mem_map.mp hrs
  obtain ⟨oldr, _, rfl⟩ := List.mem_map.mp hr
  exact stage_no_claim oldr

theorem settle_only (off : Nat) (ns : List Nat) :
    ∀ r ∈ (settlePlan off ns).flatten, r.shape = .settle := by
  induction ns generalizing off with
  | nil => simp [settlePlan]
  | cons n ns ih =>
    intro r hr
    simp only [settlePlan, List.flatten_cons, List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
      rfl
    · exact ih (off + n) r hr

/-- Every pre-BASE row is a stage or settle row. No earlier claim commit. -/
theorem before_base (i : Instance) (ns : List Nat) :
    ∀ r ∈ (stages i ++ settlePlan 0 ns).flatten, r.shape ≠ .base := by
  intro r hr
  rw [List.flatten_append, List.mem_append] at hr
  rcases hr with hr | hr
  · exact (stage_no_base i r hr).1
  · rw [settle_only 0 ns r hr]
    decide

open FlashVerify.Contract FlashVerify.Pilot.ChunkVmM

def shapeId : Shape → Fin 9
  | .front => 0 | .bat => 1 | .foldStart => 2 | .foldRound => 3
  | .switch => 4 | .behindBatch => 5 | .baseRead => 6 | .settle => 7 | .base => 8

theorem shapeId_injective : Function.Injective shapeId := by
  intro a b h
  cases a <;> cases b <;> simp_all [shapeId]

def progress (i : Instance) (ns : List Nat) (j : Nat) : Nat :=
  progOf roundsPerRow (chunks i ns).flatten 0 0 j

/-- stage, round, settle item, next shape/stage/round/item, global row,
and both transcript counters. Next-shape 9 is the terminal exit marker. -/
def constants (i : Instance) (ns : List Nat) (j : Nat) (r : Row) : Vector Nat 10 :=
  let next := (chunks i ns).flatten[j + 1]?
  #v[r.stage, r.round, r.item, (next.map (fun r => (shapeId r.shape).val)).getD 9,
    (next.map (·.stage)).getD 0, (next.map (·.round)).getD 0,
    (next.map (·.item)).getD 0, j, progress i ns j, progress i ns (j + 1)]

def fullPlan (i : Instance) (ns : List Nat) : List (PlanE 9 10) :=
  (chunks i ns).flatten.mapIdx fun j r => (shapeId r.shape, constants i ns j r)

theorem fullPlan_length (i : Instance) (ns : List Nat) :
    (fullPlan i ns).length = (chunks i ns).flatten.length := by simp [fullPlan]

theorem progress_total (i : Instance) (ns : List Nat) :
    progress i ns (chunks i ns).flatten.length = K12Kind.roundCount i := by
  simpa only [progress, progOf, List.drop_zero, List.take_length, Nat.zero_add]
    using rounds_total i ns

/-- Each closed chunk can include this small public lookup table. Its VM
uses its own constant row offset; no inter-chunk plan channel is needed.
hbound is a public-plan field-size check, not a BAT compression-cap claim. -/
def check (i : Instance) (ns : List Nat) (name : String)
    (hbound : (fullPlan i ns).length < P) : PlanCheck 9 10 :=
  PlanCheck.table name 0 (fullPlan i ns) (by simpa using hbound) (by decide +kernel)

theorem authenticated (i : Instance) (ns : List Nat) (s : Fin 9) (p : Nat)
    (a : Vector (F P) 10) (h : tableAt 0 (fullPlan i ns) s p a) :
    ∃ r, (chunks i ns).flatten[p]? = some r ∧ s = shapeId r.shape ∧
      a = auxOf (shapeId r.shape, constants i ns p r) := by
  obtain ⟨_, b, hb, ha⟩ := h
  simp only [Nat.sub_zero, fullPlan, List.getElem?_mapIdx] at hb
  cases hr : (chunks i ns).flatten[p]? with
  | none => simp [hr] at hb
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨hs, hc⟩ := hb
    subst s b
    exact ⟨r, rfl, rfl, ha⟩

end FlashVerify.Lane.Prox.K12ChunkSchedule
