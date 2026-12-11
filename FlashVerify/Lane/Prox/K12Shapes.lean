import FlashVerify.Lane.Prox.K12Kind
import FlashVerify.Lane.Prox.K12BatRows
import FlashVerify.Lane.Prox.K12Group
import FlashVerify.Lane.Prox.K12FoldRound

/-!
K12-C0: a plan for MS-1, not an instance of the still single-shape ChunkVm.
One BAT/behind row contains the WHOLE batch; fold rounds are separate rows but
there is no chunk cut inside a fold. `foldStart` is the epsilon round.
Widths count part inputs plus locals, before shared carry/channel/VM columns.
Unknown front/switch/boundary widths remain explicit parameters.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shapes
open K12Kind (Instance stages params roundCount)
open Fmt.M1 (Stage)

inductive Shape where
  | entry | front | bat | foldStart | foldRound | switch | behindBatch | base | exit
  deriving DecidableEq, Repr

/-- Stage and within-fold index are plan constants, not witness selectors. -/
structure Row where
  shape : Shape
  stage : Nat := 0
  round : Nat := 0
  deriving DecidableEq, Repr

def roundsPerRow : Shape → Nat
  | .bat | .foldStart | .foldRound => 1
  | .switch | .base => 2
  | _ => 0

def tailPlan : Nat → List Stage → List Row
  | _, [] => []
  | j, [_] => [⟨.base, j, 0⟩]
  | j, cur :: next :: rest =>
    [⟨.foldStart, j, 0⟩] ++
    (List.range cur.k).map (fun r => ⟨.foldRound, j, r⟩) ++
    [⟨.switch, j, 0⟩, ⟨.behindBatch, j + 1, 0⟩] ++
    tailPlan (j + 1) (next :: rest)

/-- No entry/exit rows; the two `asks` are fused into BAT/behind respectively. -/
def body (i : Instance) : List Row := [⟨.front, 0, 0⟩, ⟨.bat, 0, 0⟩] ++ tailPlan 0 (stages i)

/-- K12-11's compression-cap-16k schedule. This is not a certified cost bound. -/
def cutStage : Instance → Option Nat
  | .key_1_5 => some 0
  | .proof_1_2 => some 1
  | _ => none

/-- Number of body rows through F_j (after epsilon and every gamma of stage j). -/
def foldEnd (ss : List Stage) (j : Nat) : Nat :=
  2 + (((ss.take j).map fun s => s.k + 3).sum) + 1 + ((ss[j]?).map (·.k)).getD 0

def cutOffsets (i : Instance) : List Nat :=
  (cutStage i).toList.map (foldEnd (stages i))

def segments (i : Instance) : List (List Row) :=
  match cutStage i with
  | none => [body i]
  | some j => [(body i).take (foldEnd (stages i) j), (body i).drop (foldEnd (stages i) j)]

def wrap (rs : List Row) : List Row := [⟨.entry, 0, 0⟩] ++ rs ++ [⟨.exit, 0, 0⟩]
def plans (i : Instance) : List (List Row) := (segments i).map wrap
def plan (i : Instance) : List Row := (plans i).flatten

def all : List Instance := [.proof_1_2, .proof_2_9, .proof_2_10, .proof_3_2,
  .key_1_5, .key_2_9, .key_2_10, .key_3_2, .link_7]

theorem body_lengths : all.map (fun i => (body i).length) = [33,35,24,30,23,35,24,30,36] := by
  decide +kernel

theorem chunk_lengths : all.map (fun i => (plans i).map List.length) =
    [[13,24],[37],[26],[32],[9,18],[37],[26],[32],[38]] := by decide +kernel

theorem plan_lengths : all.map (fun i => (plan i).length) = [37,37,26,32,27,37,26,32,38] := by
  decide +kernel

theorem round_counts (i : Instance) : ((plan i).map fun r => roundsPerRow r.shape).sum =
    roundCount i := by cases i <;> decide +kernel

theorem segments_flatten (i : Instance) : (segments i).flatten = body i := by
  unfold segments
  split
  · simp
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.take_append_drop]

theorem cap_rows (i : Instance) : ∀ p ∈ plans i, p.length ≤ 16384 := by
  cases i <;> decide +kernel

theorem field_counter_cap (i : Instance) : ∀ p ∈ plans i, p.length < FlashVerify.Contract.P := by
  cases i <;> decide +kernel

theorem cuts_at_fold_ends : cutOffsets .proof_1_2 = [11] ∧ cutOffsets .key_1_5 = [7] ∧
    (body .proof_1_2)[10]?.map (·.shape) = some .foldRound ∧
    (body .proof_1_2)[11]?.map (·.shape) = some .switch ∧
    (body .key_1_5)[6]?.map (·.shape) = some .foldRound ∧
    (body .key_1_5)[7]?.map (·.shape) = some .switch := by decide +kernel

/-! The existing arithmetic circuits' widths. Assertions add no local cells. -/
def batchWidth (n D : Nat) : Nat := 10 + 3 * D + n * (17 + 9 * D)

theorem batch_input_cells (n D : Nat) :
    ProvableType.size (K12BatRows.Inputs n D) = 10 + 3 * D + n * (11 + 6 * D) := by
  simp [ProvableType.size, circuit_norm, explicit_provable_type]
  ring

theorem batch_local_cells (n D : Nat)
    (i : Var (K12BatRows.Inputs n D) (F FlashVerify.Contract.P)) :
    (K12BatRows.circuit n D).localLength i = n * (6 + 3 * D) := by
  simp [circuit_norm, K12BatRows.circuit]
  omega

theorem fold_input_cells : ProvableType.size K12FoldRound.Inputs = 12 := rfl

/-- Input cells of `Base`; its present assertion circuit has zero locals. -/
def baseWidth (C Z : Fmt.M1.Code) (t : Nat) : Nat :=
  9 * (C.l + Z.l) + 3 * (C.r + Z.r) + 15 +
    t * (6 * (C.r + C.l + Z.r + Z.l) + 2 * (C.a + Z.a) + 26)

theorem base_input_cells (C Z : Fmt.M1.Code) (t : Nat) :
    ProvableType.size (K12Base.Base C Z t) = baseWidth C Z t := by
  simp [baseWidth, ProvableType.size, circuit_norm, explicit_provable_type]
  ring

theorem base_local_cells (C Z : Fmt.M1.Code) (t : Nat)
    (i : Var (K12Base.Base C Z t) (F FlashVerify.Contract.P)) :
    (K12Base.circuit C Z t).localLength i = 0 := by
  simp [circuit_norm, K12Base.circuit]

/-- Unfinished circuit widths: deliberately not asserted to bound any circuit.
`overhead` includes shared carried state, hints not in the part, VM and channel columns.
`behindExtra` covers Begin/debt/asks and its record producer beyond the dense batch.
`foldExtra` covers group allocation and fold-output/mask/recipe computation.
-/
structure Widths where
  front : Instance → Nat
  switch : Instance → Nat → Nat
  entry : Instance → Nat
  exit : Instance → Nat
  overhead : Instance → Shape → Nat
  behindExtra : Instance → Nat → Nat
  foldExtra : Instance → Nat → Nat

def stageAt (i : Instance) (j : Nat) : Stage :=
  ((stages i)[j]?).getD ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 0,0,0⟩
def maskEntries (s : Stage) : Nat := 2 ^ s.h * s.Z.l
def batRows (i : Instance) : Nat := (params i).nums.rows
def behindRows (i : Instance) (j : Nat) : Nat := 3 * (stageAt i (j - 1)).t + 2

def width (W : Widths) (i : Instance) (r : Row) : Nat :=
  W.overhead i r.shape + match r.shape with
  | .entry => W.entry i
  | .exit => W.exit i
  | .front => W.front i
  | .bat => batchWidth (batRows i) (maskEntries (stageAt i 0))
  | .foldStart => 12 + W.foldExtra i r.stage
  | .foldRound => 24
  | .switch => W.switch i r.stage
  | .behindBatch => batchWidth (behindRows i r.stage) (maskEntries (stageAt i r.stage)) +
      W.behindExtra i r.stage
  | .base => let s := stageAt i r.stage; baseWidth s.C s.Z s.t

def multiCells (W : Widths) (i : Instance) : Nat := ((plan i).map (width W i)).sum
def maxWidth (W : Widths) (i : Instance) : Nat := ((body i).map (width W i)).foldl max 0
/-- Ordinary Kind keeps entry/exit in separate tables; only its step table is rectangular. -/
def unionCells (W : Widths) (i : Instance) : Nat := maxWidth W i * (body i).length +
  (plans i).length * (width W i ⟨.entry,0,0⟩ + width W i ⟨.exit,0,0⟩)

/-- Arithmetic subtotal only: zeros for unfinished widths are omissions, not bounds. -/
def arithmeticOnly : Widths := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0,
  fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

theorem bat_row_counts : all.map batRows = [659,68,3,5,981,66,3,5,129] := by decide +kernel

theorem arithmetic_totals : all.map (multiCells arithmeticOnly) =
    [287940502,7931638,10577303,23296079,614378309,7632454,3157549,3182594,3797521] := by
  decide +kernel

theorem arithmetic_maxima : all.map (maxWidth arithmeticOnly) =
    [194456525,2819147,5728853,12340001,578830639,2708351,1378799,1378799,1356671] := by
  decide +kernel

theorem arithmetic_union_totals : all.map (unionCells arithmeticOnly) =
    [6417065325,98670145,137492472,370200030,13313104697,94792285,33091176,41363970,
      48840156] := by decide +kernel

end FlashVerify.Lane.Prox.K12Shapes
