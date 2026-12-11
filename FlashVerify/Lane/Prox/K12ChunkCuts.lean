import FlashVerify.Lane.Prox.K12ChunkSchedule

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! K12-C2: MS-1 cuts for the settle-free schedule (lane decision 13 Nov: Δ blobs and settle
chunks retired). The schedule is `K12ChunkSchedule.chunks i []` = the stage chunks ++ [BASE].
Cut positions count whole parts (`K12ChunkSeq.parts`): every stage row commits the parts it
finishes (as `K12ChunkPlan.partWidth`), the stage chunks' last row `baseRead` commits none, and
the final BASE singleton commits the last part (BASE reads the carried claim; its claim premise
stays abstract here). `K12ChunkPlan.partCuts` predates this schedule and is not used. -/
namespace FlashVerify.Lane.Prox.K12ChunkCuts

open FlashVerify.Contract FlashVerify.Pilot.ChunkVmM
open K12Kind (Instance)
open K12ChunkSchedule (Row chunks)

/-- The settle-free schedule: the stage chunks ++ [BASE]. -/
abbrev sched (i : Instance) : List (List Row) := chunks i []

/-- Whole parts a row commits. `baseRead` commits none; the BASE row commits the last part. -/
def width (i : Instance) (r : Row) : Nat :=
  match r.shape with
  | .front | .switch | .base => 1
  | .bat | .behindBatch => 2
  | .foldStart => if (K12Shapes.stageAt i r.stage).k = 0 then 1 else 0
  | .foldRound => if r.round + 1 = (K12Shapes.stageAt i r.stage).k then 1 else 0
  | .baseRead | .settle => 0

/-- Global plan row of chunk `c`'s first row (the MS-1 plan offset). -/
def rowOff (i : Instance) (c : Nat) : Nat := (((sched i).take c).map List.length).sum

/-- Number of rows of chunk `c`. -/
def len (i : Instance) (c : Nat) : Nat := (((sched i)[c]?).map List.length).getD 0

theorem rowOff_succ (i : Instance) (c : Nat) : rowOff i (c + 1) = rowOff i c + len i c := by
  unfold rowOff len
  rw [List.take_add_one, List.map_append, List.sum_append]
  cases (sched i)[c]? <;> simp

/-- Cut position of chunk boundary `c`: parts committed by the rows before it. -/
def pos (i : Instance) (c : Nat) : Nat := progOf (width i) (sched i).flatten 0 0 (rowOff i c)

/-- In-chunk progress `ρ` of chunk `c` (parts committed after `j` of its rows). -/
def prog (i : Instance) (c : Nat) : Nat → Nat :=
  progOf (width i) (sched i).flatten (pos i c) (rowOff i c)

theorem prog_zero (i : Instance) (c : Nat) : prog i c 0 = pos i c := progOf_zero _ _ _ _

theorem prog_end (i : Instance) (c : Nat) : prog i c (len i c) = pos i (c + 1) := by
  simp only [prog, pos, progOf, rowOff_succ, List.drop_zero, Nat.zero_add, List.take_add,
    List.map_append, List.sum_append]

theorem pos_le_succ (i : Instance) (c : Nat) : pos i c ≤ pos i (c + 1) := by
  rw [← prog_end]
  unfold prog progOf
  exact Nat.le_add_right _ _

theorem rowOff_len_le (i : Instance) (c : Nat) :
    rowOff i c + len i c ≤ (sched i).flatten.length := by
  rw [← rowOff_succ, List.length_flatten]
  unfold rowOff
  conv_rhs => rw [← List.take_append_drop (c + 1) (sched i), List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- **The settle-free cuts** of `K12ChunkSeq.seq i lab ft`, given the part count. -/
def cuts (i : Instance) (lab ft : Nat)
    (hlast : pos i (sched i).length = (K12ChunkSeq.parts i).length) :
    Cuts (K12ChunkSeq.seq i lab ft) (sched i).length where
  pos := pos i
  zero := by simp [pos, rowOff, progOf]
  last := hlast
  mono j _ := pos_le_succ i j

/-- Each chunk's progress `prog i c` is monotone from its first cut (MS-1 `ProgMono`). -/
theorem progMono (i : Instance) (lab ft : Nat)
    (hlast : pos i (sched i).length = (K12ChunkSeq.parts i).length) (c : Fin (sched i).length) :
    ProgMono (cuts i lab ft hlast) c (prog i c.val) (len i c.val) :=
  progOf_mono (cuts i lab ft hlast) c (width i) (sched i).flatten (rowOff i c.val) (len i c.val)

theorem h0 (i : Instance) (lab ft : Nat)
    (hlast : pos i (sched i).length = (K12ChunkSeq.parts i).length) (c : Fin (sched i).length) :
    prog i c.val 0 = (cuts i lab ft hlast).pos c.val := prog_zero i c.val

theorem hn (i : Instance) (lab ft : Nat)
    (hlast : pos i (sched i).length = (K12ChunkSeq.parts i).length) (c : Fin (sched i).length) :
    prog i c.val (len i c.val) = (cuts i lab ft hlast).pos (c.val + 1) := prog_end i c.val

/-! ### Proof 1/2 (the instance K12-C builds first) -/

/-- The part count at proof 1/2 (one small instance, kernel evaluation of the 34-row plan). -/
theorem last_proof_1_2 :
    pos .proof_1_2 (sched .proof_1_2).length = (K12ChunkSeq.parts .proof_1_2).length := by
  decide +kernel

theorem rows_proof_1_2 : (sched .proof_1_2).flatten.length = 34 ∧ (sched .proof_1_2).length = 3 := by
  decide +kernel

/-- **`cs` for K12 at proof 1/2**: three chunks (two stage chunks, BASE). -/
def csB (lab : Nat) : Cuts (K12ChunkSeq.seq .proof_1_2 lab 0) (sched .proof_1_2).length :=
  cuts .proof_1_2 lab 0 last_proof_1_2

theorem len_add_two_lt (c : Nat) : len .proof_1_2 c + 2 < P := by
  have h := rowOff_len_le .proof_1_2 c
  rw [rows_proof_1_2.1] at h
  rw [show P = 18446744069414584321 from Code.pGold_eq]
  omega

theorem off_add_len_lt (c : Nat) : rowOff .proof_1_2 c + len .proof_1_2 c < P := by
  have h := rowOff_len_le .proof_1_2 c
  rw [rows_proof_1_2.1] at h
  rw [show P = 18446744069414584321 from Code.pGold_eq]
  omega

end FlashVerify.Lane.Prox.K12ChunkCuts
