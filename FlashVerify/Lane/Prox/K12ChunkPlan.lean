import FlashVerify.Lane.Prox.K12Shapes
import FlashVerify.Lane.Prox.K12ChunkSeq
import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Lane.Prox.K12Fold

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! K12-C's MS-1 plan. Entry/exit are the VM's dedicated tables, so only the
body rows enter the lookup. The eight constants authenticate stage, fold index,
next shape/stage/index, global body index, and both transcript counters.
This module certifies a schedule, not a compression bound or a step circuit. -/
namespace FlashVerify.Lane.Prox.K12ChunkPlan

open FlashVerify.Contract FlashVerify.Pilot.ChunkVmM
open K12Kind (Instance)
open K12Shapes (Shape Row body segments roundsPerRow)

def shapeId : Shape → Fin 9
  | .entry => 0 | .front => 1 | .bat => 2 | .foldStart => 3
  | .foldRound => 4 | .switch => 5 | .behindBatch => 6 | .base => 7 | .exit => 8

theorem shapeId_injective : Function.Injective shapeId := by
  intro a b h
  cases a <;> cases b <;> simp_all [shapeId]

/-- Number of transcript rounds consumed by the first `j` body rows. -/
def progress (i : Instance) (j : Nat) : Nat :=
  progOf (fun r : Row => roundsPerRow r.shape) (body i) 0 0 j

def rowAt (i : Instance) (j : Nat) : Row := (body i)[j]?.getD ⟨.exit, 0, 0⟩

def constants (i : Instance) (j : Nat) (r : Row) : Vector Nat 8 :=
  let next := rowAt i (j + 1)
  #v[r.stage, r.round, (shapeId next.shape).val, next.stage, next.round,
    j, progress i j, progress i (j + 1)]

def fullPlan (i : Instance) : List (PlanE 9 8) :=
  (body i).mapIdx fun j r => (shapeId r.shape, constants i j r)

abbrev Chunk (i : Instance) := Fin (segments i).length

def offset (i : Instance) (c : Chunk i) : Nat :=
  (((segments i).take c.val).map List.length).sum

def rows (i : Instance) (c : Chunk i) : List Row := (segments i)[c.val]

def slice (i : Instance) (c : Chunk i) : List (PlanE 9 8) :=
  ((fullPlan i).drop (offset i c)).take (rows i c).length

theorem slice_length (i : Instance) (c : Chunk i) : (slice i c).length = (rows i c).length := by
  cases i <;> fin_cases c <;> decide +kernel

theorem slice_bound (i : Instance) (c : Chunk i) : offset i c + (slice i c).length < P := by
  cases i <;> fin_cases c <;> decide +kernel

theorem counter_bound (i : Instance) (c : Chunk i) : (slice i c).length + 2 < P := by
  cases i <;> fin_cases c <;> decide +kernel

/-- No count/shape selector is supplied by a prover. The terminal next shape is exit. -/
def check (i : Instance) (c : Chunk i) (name : String) : PlanCheck 9 8 :=
  PlanCheck.table name (offset i c) (slice i c) (slice_bound i c) (by decide +kernel)

theorem fullPlan_length (i : Instance) : (fullPlan i).length = (body i).length := by
  simp [fullPlan]

theorem fullPlan_get (i : Instance) (j : Nat) (r : Row) (h : (body i)[j]? = some r) :
    (fullPlan i)[j]? = some (shapeId r.shape, constants i j r) := by
  simp [fullPlan, List.getElem?_mapIdx, h]

theorem progress_zero (i : Instance) : progress i 0 = 0 := progOf_zero _ _ _ _

theorem progress_succ (i : Instance) (j : Nat) (r : Row) (h : (body i)[j]? = some r) :
    progress i (j + 1) = progress i j + roundsPerRow r.shape := by
  exact progOf_succ _ _ 0 0 j r (by simpa using h)

theorem progress_mono (i : Instance) : Monotone (progress i) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (progOf_le _ _ 0 0 j).2

theorem progress_total (i : Instance) : progress i (body i).length = K12Kind.roundCount i := by
  cases i <;> decide +kernel

/-- The plan's transcript cuts, distinct from its row offsets. -/
def cutPositions (i : Instance) : List Nat :=
  0 :: ((segments i).scanl (fun n rs => n + rs.length) 0).tail.map (progress i)

theorem cut_positions : K12Shapes.all.map cutPositions =
    [[0,10,33],[0,35],[0,24],[0,30],[0,6,23],[0,35],[0,24],[0,30],[0,36]] := by
  decide +kernel

theorem chunk_count : K12Shapes.all.map (fun i => (segments i).length) = [2,1,1,1,2,1,1,1,1] := by
  decide +kernel

/-- Slicing adds no row and loses no row, including the two internal F_j cuts. -/
theorem slices_flatten (i : Instance) : (List.ofFn (slice i)).flatten = fullPlan i := by
  cases i <;> decide +kernel

/-- All natural plan constants have injective field casts at the stored plans. -/
theorem constants_bound (i : Instance) : ∀ e ∈ fullPlan i, ∀ a ∈ e.2.toList, a < P := by
  cases i <;> decide +kernel

/-- Reading a certified slice recovers the actual global body row and all its constants. -/
theorem slice_get (i : Instance) (c : Chunk i) (j : Nat) (s : Fin 9) (a : Vector Nat 8)
    (h : (slice i c)[j]? = some (s, a)) :
    ∃ r, (body i)[offset i c + j]? = some r ∧
      s = shapeId r.shape ∧ a = constants i (offset i c + j) r := by
  have hfull : (fullPlan i)[offset i c + j]? = some (s, a) := by
    have hj : j < (rows i c).length := by
      have : j < (slice i c).length := (List.getElem?_eq_some_iff.1 h).1
      rw [slice_length] at this
      exact this
    simpa [slice, List.getElem?_take, hj, List.getElem?_drop] using h
  simp only [fullPlan, List.getElem?_mapIdx] at hfull
  cases hr : (body i)[offset i c + j]? with
  | none => simp [hr] at hfull
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfull
    exact ⟨r, rfl, hfull.1.symm, hfull.2.symm⟩

/-- MS-1's enabled lookup authenticates the stage/counters/next row, as well as the shape. -/
theorem authenticated (i : Instance) (c : Chunk i) (s : Fin 9) (p : Nat)
    (a : Vector (F P) 8) (h : tableAt (offset i c) (slice i c) s p a) :
    ∃ r, (body i)[p]? = some r ∧ s = shapeId r.shape ∧
      a = auxOf (shapeId r.shape, constants i p r) := by
  obtain ⟨hle, b, hb, ha⟩ := h
  obtain ⟨r, hr, hs, ha'⟩ := slice_get i c (p - offset i c) s b hb
  rw [Nat.add_sub_of_le hle] at hr ha'
  subst s b
  exact ⟨r, hr, rfl, ha⟩

/-! Whole-part progress is distinct from transcript progress. BAT and behind
also discharge an asks block. A fold is committed only on its last round;
its earlier rows must preserve the represented part state and buffer the
reader views and arithmetic accumulator in the in-chunk carry. -/

def partWidth (i : Instance) (r : Row) : Nat :=
  match r.shape with
  | .front | .switch | .base => 1
  | .bat | .behindBatch => 2
  | .foldStart => if (K12Shapes.stageAt i r.stage).k = 0 then 1 else 0
  | .foldRound => if r.round + 1 = (K12Shapes.stageAt i r.stage).k then 1 else 0
  | _ => 0

def partProgress (i : Instance) (j : Nat) : Nat :=
  progOf (partWidth i) (body i) 0 0 j

theorem partProgress_zero (i : Instance) : partProgress i 0 = 0 := progOf_zero _ _ _ _

theorem partProgress_succ (i : Instance) (j : Nat) (r : Row)
    (hr : (body i)[j]? = some r) :
    partProgress i (j + 1) = partProgress i j + partWidth i r :=
  progOf_succ _ _ 0 0 j r (by simpa using hr)

theorem partProgress_mono (i : Instance) : Monotone (partProgress i) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (progOf_le _ _ 0 0 j).2

theorem partProgress_total (i : Instance) :
    partProgress i (body i).length = (K12ChunkSeq.parts i).length := by
  cases i <;> decide +kernel

def partCut (i : Instance) (j : Nat) : Nat :=
  partProgress i (((segments i).take j).map List.length).sum

/-- A legal MS-1 cut schedule for the executable whole-part sequence. These
facts certify positions, not the still required circuit representation. -/
def partCuts (i : Instance) (lab ft : Nat) :
    Cuts (K12ChunkSeq.seq i lab ft) (segments i).length where
  pos := partCut i
  zero := by simp [partCut, partProgress_zero]
  last := by
    change partCut i (segments i).length = (K12ChunkSeq.parts i).length
    cases i <;> decide +kernel
  mono := by
    intro j _
    apply partProgress_mono i
    simpa [progOf] using (progOf_le List.length (segments i) 0 0 j).2

def chunkProgress (i : Instance) (c : Chunk i) (j : Nat) : Nat :=
  partProgress i (offset i c + j)

theorem chunkProgress_zero (i : Instance) (c : Chunk i) (lab ft : Nat) :
    chunkProgress i c 0 = (partCuts i lab ft).pos c.val := by
  simp [chunkProgress, partCuts, partCut, offset]

theorem chunkProgress_end (i : Instance) (c : Chunk i) (lab ft : Nat) :
    chunkProgress i c (slice i c).length = (partCuts i lab ft).pos (c.val + 1) := by
  change chunkProgress i c (slice i c).length = partCut i (c.val + 1)
  cases i <;> fin_cases c <;> decide +kernel

theorem chunkProgress_mono (i : Instance) (c : Chunk i) (lab ft : Nat) :
    ProgMono (partCuts i lab ft) c (chunkProgress i c) (slice i c).length := by
  intro j hj
  constructor
  · rw [← chunkProgress_zero i c lab ft]
    exact partProgress_mono i (by simp)
  · exact partProgress_mono i (by omega)

theorem part_cut_positions :
    partCut .proof_1_2 1 = 8 ∧ partCut .key_1_5 1 = 4 := by decide +kernel

/-- Side conditions for the actual fold-row readers. These are checked on
the nine written plans, rather than assumed for a witness-selected round. -/
def FoldReadLayout (i : Instance) (j : Fin (body i).length) : Prop :=
  let r := (body i)[j]
  match r.shape with
  | .foldStart => match (K12Kind.rounds i)[progress i j.val]? with
    | none => False
    | some d => K12Fold.EpsilonEntryFits d.entry.roots d.entry ∧
        d.items = List.replicate d.entry.roots .root ++ [.e] ∧
        Head.RoundChannel.KindOf d .join ∧
        Head.RoundChannel.itemWords d.items = Head.RoundChannel.msgWords d ∧
        Head.RoundChannel.msgWords d = 4 * d.entry.roots + 3 ∧ d.stored = [] ∧ d.opens = []
  | .foldRound => match (K12Kind.rounds i)[progress i j.val]? with
    | none => False
    | some d => K12FoldRound.EntryFits d.entry ∧ d.items = [.e, .e] ∧
        Head.RoundChannel.KindOf d .elems ∧
        Head.RoundChannel.itemWords d.items = Head.RoundChannel.msgWords d ∧
        Head.RoundChannel.msgWords d = 6 ∧ d.stored = [] ∧ d.opens = []
  | _ => True

instance (i : Instance) (j : Fin (body i).length) : Decidable (FoldReadLayout i j) := by
  unfold FoldReadLayout
  dsimp only
  cases (body i)[j].shape <;> try exact isTrue trivial
  all_goals cases (K12Kind.rounds i)[progress i j.val]? with
    | none => exact isFalse id
    | some d =>
      first
      | unfold K12Fold.EpsilonEntryFits Head.RoundChannel.KindOf; infer_instance
      | unfold K12FoldRound.EntryFits Head.RoundChannel.KindOf; infer_instance

theorem fold_read_layout (i : Instance) : ∀ j, FoldReadLayout i j := by
  cases i <;> decide +kernel

end FlashVerify.Lane.Prox.K12ChunkPlan
