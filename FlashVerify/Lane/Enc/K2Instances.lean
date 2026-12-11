import Johnson.AtFull.Desc.Lots.K2Rounds
import FlashVerify.Census.Proof
import FlashVerify.Lane.Prep.KindCounts
import FlashVerify.Lane.Prep.KindShapes
import FlashVerify.Lane.Enc.K2Common

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-6: the 25 code switches of the proof file, as written numbers

Upstream makes each K2 place's numbers (`K2.P2`) from the plan's public records:
`P1K2.p2With` (`Desc/ProofFile/Lot/K2OfPlan.lean`), at the written places and sizes
`madeW spotsWritten (prepW proofSizedFull)` with first tree 0 (`AtFull/Desc/Lots/K2Rounds.lean`,
`p2Ft`). Evaluating that list costs GBs (`reqGroups`, see pitfalls). We never evaluate it: we
reuse three closed upstream facts that already did, and tie each made instance to a small written
row here.

* `rows`: the 25 rows (name, place, variant, group, both rounds' numbers, sent trees, read trees).
  `Row.p2`: the row as a `P2` (first tree 0, one sample).
* `p2_made` (**the tie**): every made instance `x` has `p2Ft 0 x.1 x.2 = (rowOf x.1.name).p2`, from
  upstream `k2_lists_closed` (rounds = `listAt` of the name), `k2_row_closedS` (the sent trees, by
  the skeletons), `k2_made_names` (names), and `numsAt` (group, samples); our side by `decide`
  over the small written lists (`spots_fit`, `skel_fit`).
* `lot_p2`: the same for the lot's own list `p2All` under upstream's `prepOf … = prepW …` and
  first tree 0.
* `planOk_row` / `planOk_made`: the kind's plan test (N1–N4) holds at all 25.
* Variants (`rows_stands`): 23 links (`A0:1`…`A11:1`, `G1:1`…`G11:1`: `chainFirstEW`, K2-3), one
  head (`H:2`, link 24: `headSwitchEW`, K2-4), one finish (`F:1`, no link: `finishSwitchEW`, K2-5).
* `rows_census`: places, two rounds each and before-pairs are `Census.proofFirst`'s K2 rows; with
  `rows_shared`/`rows_third` that matches `Lane/Prep/KindCounts.proof_K2` (25 / 50 / 0).
* `plan1_row`: K2-3..5's `plan1` equation at each instance reads `answersMax ns = 1`
  (`nonZero = samples = 1`); the notices `ns` are record data, so that equation stays a hypothesis.
-/

namespace FlashVerify.Lane.Enc.K2Instances
open OnBytes
open VerifiableInference.Desc (Place SymbolComponent)
open VerifiableInference.Desc.First.K2 (P2 At rounds codeSwitchKind increasing par9)
open VerifiableInference.Desc.First.Send (planOk1)
open Johnson.AtFull.Lots.K2 (madeW prepW p2Ft p2Of_ft p2All_made k2SkelW k2SkelOfK k2SkelOf_K skAtK
  skSwitch skMute hdW standsK standsOf_eq k2_row_closedS k2_lists_closed k2ListsOk k2_made_names)
open P1K2 (Nums Prep numsAt standsOf oraclesAt p2All prepOf)
open ProofFile (Spot Pub Ground)
open ProofFile.Sk (Skel toldFrom)
open Johnson.AtFull.Desc (spotsWritten)
open Johnson.AtFull.Rounds (listAt)
open VerifiableInference.PlanWritten (proofSizedFull)

/-! ## The written rows -/

/-- One K2 place's numbers (first tree 0 and one sample are the same at all 25). -/
structure Row where
  name : String
  place : Place
  stands : At
  grp : Nat
  work₁ : Nat
  roots : Nat
  seeds : Nat
  nonZero : Nat
  work₂ : Nat
  answers : Nat
  positions : Nat
  logN : Nat
  sent : List VerifiableInference.Desc.Oracle
  /-- tree number in the chain, depth, width -/
  read : List (Nat × Nat × Nat)
  deriving DecidableEq, Inhabited

/-- The row as the kind's numbers. -/
def Row.p2 (r : Row) : P2 :=
  { name := r.name, place := r.place, stands := r.stands, grp := r.grp, firstTree := 0,
    samples := 1, work₁ := r.work₁, roots := r.roots, seeds := r.seeds, nonZero := r.nonZero,
    work₂ := r.work₂, answers := r.answers, positions := r.positions, logN := r.logN,
    sent := r.sent, read := r.read }

/-- **The 25 rows**, in the chain's order (printed off upstream's `listAt`, `standsK`, `k2SkelW`;
tied below by the kernel). Fields: name, place, variant, group, work₁, roots, seeds, nonZero,
work₂, answers, positions, logN, sent trees, read trees. -/
def rows : List Row := [
  ⟨"A0:1", ⟨1, some 1, 1, .K2⟩, .link, 1, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [1]⟩, ⟨9, 0, 1, true, [1]⟩, ⟨3, 0, 1, true, [1]⟩, ⟨42, 3, 1, true, [1]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(0, 23, 124), (2, 23, 3), (3, 23, 31)]⟩,
  ⟨"G1:1", ⟨1, some 2, 1, .K2⟩, .link, 2, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [2]⟩, ⟨3, 0, 1, true, [2]⟩, ⟨104, 3, 1, true, [2]⟩, ⟨9, 0, 1, true, [2]⟩, ⟨3, 0, 1, true, [2]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(4, 23, 66), (5, 23, 3), (6, 23, 14)]⟩,
  ⟨"A1:1", ⟨1, some 3, 1, .K2⟩, .link, 3, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [3]⟩, ⟨9, 0, 1, true, [3]⟩, ⟨3, 0, 1, true, [3]⟩, ⟨42, 3, 1, true, [3]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(7, 23, 131), (8, 23, 3), (9, 23, 31)]⟩,
  ⟨"G2:1", ⟨1, some 4, 1, .K2⟩, .link, 4, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [4]⟩, ⟨3, 0, 1, true, [4]⟩, ⟨104, 3, 1, true, [4]⟩, ⟨9, 0, 1, true, [4]⟩, ⟨3, 0, 1, true, [4]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(10, 23, 66), (11, 23, 3), (12, 23, 14)]⟩,
  ⟨"A2:1", ⟨1, some 5, 1, .K2⟩, .link, 5, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [5]⟩, ⟨9, 0, 1, true, [5]⟩, ⟨3, 0, 1, true, [5]⟩, ⟨42, 3, 1, true, [5]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(13, 23, 131), (14, 23, 3), (15, 23, 31)]⟩,
  ⟨"G3:1", ⟨1, some 6, 1, .K2⟩, .link, 6, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [6]⟩, ⟨3, 0, 1, true, [6]⟩, ⟨104, 3, 1, true, [6]⟩, ⟨9, 0, 1, true, [6]⟩, ⟨3, 0, 1, true, [6]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(16, 23, 66), (17, 23, 3), (18, 23, 14)]⟩,
  ⟨"A3:1", ⟨1, some 7, 1, .K2⟩, .link, 7, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [7]⟩, ⟨9, 0, 1, true, [7]⟩, ⟨3, 0, 1, true, [7]⟩, ⟨42, 3, 1, true, [7]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(19, 23, 131), (20, 23, 3), (21, 23, 31)]⟩,
  ⟨"G4:1", ⟨1, some 8, 1, .K2⟩, .link, 8, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [8]⟩, ⟨3, 0, 1, true, [8]⟩, ⟨104, 3, 1, true, [8]⟩, ⟨9, 0, 1, true, [8]⟩, ⟨3, 0, 1, true, [8]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(22, 23, 66), (23, 23, 3), (24, 23, 14)]⟩,
  ⟨"A4:1", ⟨1, some 9, 1, .K2⟩, .link, 9, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [9]⟩, ⟨9, 0, 1, true, [9]⟩, ⟨3, 0, 1, true, [9]⟩, ⟨42, 3, 1, true, [9]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(25, 23, 131), (26, 23, 3), (27, 23, 31)]⟩,
  ⟨"G5:1", ⟨1, some 10, 1, .K2⟩, .link, 10, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [10]⟩, ⟨3, 0, 1, true, [10]⟩, ⟨104, 3, 1, true, [10]⟩, ⟨9, 0, 1, true, [10]⟩, ⟨3, 0, 1, true, [10]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(28, 23, 66), (29, 23, 3), (30, 23, 14)]⟩,
  ⟨"A5:1", ⟨1, some 11, 1, .K2⟩, .link, 11, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [11]⟩, ⟨9, 0, 1, true, [11]⟩, ⟨3, 0, 1, true, [11]⟩, ⟨42, 3, 1, true, [11]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(31, 23, 131), (32, 23, 3), (33, 23, 31)]⟩,
  ⟨"G6:1", ⟨1, some 12, 1, .K2⟩, .link, 12, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [12]⟩, ⟨3, 0, 1, true, [12]⟩, ⟨104, 3, 1, true, [12]⟩, ⟨9, 0, 1, true, [12]⟩, ⟨3, 0, 1, true, [12]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(34, 23, 66), (35, 23, 3), (36, 23, 14)]⟩,
  ⟨"A6:1", ⟨1, some 13, 1, .K2⟩, .link, 13, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [13]⟩, ⟨9, 0, 1, true, [13]⟩, ⟨3, 0, 1, true, [13]⟩, ⟨42, 3, 1, true, [13]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(37, 23, 131), (38, 23, 3), (39, 23, 31)]⟩,
  ⟨"G7:1", ⟨1, some 14, 1, .K2⟩, .link, 14, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [14]⟩, ⟨3, 0, 1, true, [14]⟩, ⟨104, 3, 1, true, [14]⟩, ⟨9, 0, 1, true, [14]⟩, ⟨3, 0, 1, true, [14]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(40, 23, 66), (41, 23, 3), (42, 23, 14)]⟩,
  ⟨"A7:1", ⟨1, some 15, 1, .K2⟩, .link, 15, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [15]⟩, ⟨9, 0, 1, true, [15]⟩, ⟨3, 0, 1, true, [15]⟩, ⟨42, 3, 1, true, [15]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(43, 23, 131), (44, 23, 3), (45, 23, 31)]⟩,
  ⟨"G8:1", ⟨1, some 16, 1, .K2⟩, .link, 16, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [16]⟩, ⟨3, 0, 1, true, [16]⟩, ⟨104, 3, 1, true, [16]⟩, ⟨9, 0, 1, true, [16]⟩, ⟨3, 0, 1, true, [16]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(46, 23, 66), (47, 23, 3), (48, 23, 14)]⟩,
  ⟨"A8:1", ⟨1, some 17, 1, .K2⟩, .link, 17, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [17]⟩, ⟨9, 0, 1, true, [17]⟩, ⟨3, 0, 1, true, [17]⟩, ⟨42, 3, 1, true, [17]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(49, 23, 131), (50, 23, 3), (51, 23, 31)]⟩,
  ⟨"G9:1", ⟨1, some 18, 1, .K2⟩, .link, 18, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [18]⟩, ⟨3, 0, 1, true, [18]⟩, ⟨104, 3, 1, true, [18]⟩, ⟨9, 0, 1, true, [18]⟩, ⟨3, 0, 1, true, [18]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(52, 23, 66), (53, 23, 3), (54, 23, 14)]⟩,
  ⟨"A9:1", ⟨1, some 19, 1, .K2⟩, .link, 19, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [19]⟩, ⟨9, 0, 1, true, [19]⟩, ⟨3, 0, 1, true, [19]⟩, ⟨42, 3, 1, true, [19]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(55, 23, 131), (56, 23, 3), (57, 23, 31)]⟩,
  ⟨"G10:1", ⟨1, some 20, 1, .K2⟩, .link, 20, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [20]⟩, ⟨3, 0, 1, true, [20]⟩, ⟨104, 3, 1, true, [20]⟩, ⟨9, 0, 1, true, [20]⟩, ⟨3, 0, 1, true, [20]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(58, 23, 66), (59, 23, 3), (60, 23, 14)]⟩,
  ⟨"A10:1", ⟨1, some 21, 1, .K2⟩, .link, 21, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [21]⟩, ⟨9, 0, 1, true, [21]⟩, ⟨3, 0, 1, true, [21]⟩, ⟨42, 3, 1, true, [21]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(61, 23, 131), (62, 23, 3), (63, 23, 31)]⟩,
  ⟨"G11:1", ⟨1, some 22, 1, .K2⟩, .link, 22, 0, 1, 31, 1, 20, 5, 219, 23,
    [⟨23, 131, [⟨6, 0, 3, true, [22]⟩, ⟨3, 0, 1, true, [22]⟩, ⟨104, 3, 1, true, [22]⟩, ⟨9, 0, 1, true, [22]⟩, ⟨3, 0, 1, true, [22]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(64, 23, 66), (65, 23, 3), (66, 23, 14)]⟩,
  ⟨"A11:1", ⟨1, some 23, 1, .K2⟩, .link, 23, 0, 1, 30, 1, 20, 4, 219, 23,
    [⟨23, 66, [⟨6, 0, 3, true, [23]⟩, ⟨9, 0, 1, true, [23]⟩, ⟨3, 0, 1, true, [23]⟩, ⟨42, 3, 1, true, [23]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(67, 23, 131), (68, 23, 3), (69, 23, 31)]⟩,
  ⟨"H:2", ⟨1, some 24, 2, .K2⟩, .head, 24, 0, 1, 31, 1, 20, 3, 219, 23,
    [⟨23, 118, [⟨6, 0, 3, true, [24]⟩, ⟨3, 0, 1, true, [24]⟩, ⟨103, 3, 1, true, [24]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(70, 23, 66), (71, 23, 3), (72, 23, 14)]⟩,
  ⟨"F:1", ⟨1, none, 1, .K2⟩, .finish, 25, 0, 1, 24, 1, 20, 1, 219, 23,
    [⟨23, 9, [⟨6, 0, 3, true, [25]⟩, ⟨0, 3, 1, false, []⟩]⟩],
    [(73, 23, 118), (74, 23, 3), (75, 23, 24)]⟩
]

/-- The row of a name. -/
def rowOf (n : String) : Row := (rows.find? (·.name == n)).getD default

/-! ## Facts on the rows alone (`decide`) -/

theorem rows_length : rows.length = 25 := by decide

theorem rows_names : rows.map (·.name) = ["A0:1", "G1:1", "A1:1", "G2:1", "A2:1", "G3:1", "A3:1",
    "G4:1", "A4:1", "G5:1", "A5:1", "G6:1", "A6:1", "G7:1", "A7:1", "G8:1", "A8:1", "G9:1", "A9:1",
    "G10:1", "A10:1", "G11:1", "A11:1", "H:2", "F:1"] := by decide

theorem rows_nodup : (rows.map (·.name)).Nodup := by rw [rows_names]; decide

/-- **The variants**: 23 links (K2-3 `chainFirstEW`), then the head (K2-4), then the finish (K2-5). -/
theorem rows_stands : rows.map (·.stands) = List.replicate 23 .link ++ [.head, .finish] := by decide

/-- The head stands at link 24, the finish at no link; the group is the link (25 at the finish). -/
theorem rows_links : rows.map (fun r => (r.place.link, r.grp)) =
    (List.range 24).map (fun i => (some (i + 1), i + 1)) ++ [(none, 25)] := by decide

/-- `nonZero = 1` (one sample) everywhere. -/
theorem rows_nonZero : ∀ r ∈ rows, r.nonZero = 1 := by decide

/-- **Census**: the rows' places, two rounds each, and the trees read (as before-pairs) are
`Census.proofFirst`'s K2 rows. -/
theorem rows_census : FlashVerify.Census.proofFirst.filter (·.1.kind == .K2) =
    rows.map (fun r => (r.place, 2, r.read.map fun t => (1, t.1))) := by decide

theorem rows_shared : FlashVerify.Census.proofShared.filter (·.1.kind == .K2) = [] := by decide
theorem rows_third : FlashVerify.Census.proofThird.filter (·.1.kind == .K2) = [] := by decide

/-- **`KindCounts.proof_K2`** (25 steps / 50 rounds / 0 roundless over all three cuts) counts
exactly these rows, two rounds each. -/
theorem rows_proof_K2 : FlashVerify.Lane.Prep.Kinds.stats FlashVerify.Lane.Prep.Kinds.proofRows .K2 =
    (rows.length, (rows.map fun _ => 2).sum, 0) := by
  rw [FlashVerify.Lane.Prep.Kinds.proof_K2]; decide

/-- **The kind's shape at each row** (`KindShapes.k2_rounds`/`k2_bare`): two rounds, no claims, no
after-checks. -/
theorem row_shape {Cl : Type} (r : Row) : (rounds r.p2).length = 2 ∧
    (codeSwitchKind (Cl := Cl) r.p2).claims = [] ∧ (codeSwitchKind (Cl := Cl) r.p2).after = [] :=
  ⟨FlashVerify.Lane.Prep.Kinds.k2_rounds r.p2, rfl, rfl⟩

/-- The plan test (N1–N4) at the rows, as one Boolean. -/
theorem rows_planOkB : rows.all (fun r => decide (0 < r.positions) && r.sent.length == r.roots &&
    increasing (r.read.map (·.1)) && decide (r.logN ≤ 32)) = true := by decide +kernel

/-- **`planOk` at every row** (N1 a position, N2 a root per sent tree, N3 read trees increasing,
N4 `logN ≤ 32`). -/
theorem planOk_row {Cl : Type} {r : Row} (hr : r ∈ rows) : (codeSwitchKind (Cl := Cl) r.p2).planOk = true :=
  List.all_eq_true.1 rows_planOkB r hr

/-- **K2-3..5's `plan1` at a row**: `planOk1` of the seed entry is `answersMax ns = 1`. -/
theorem plan1_row {r : Row} (hr : r ∈ rows) (ns : Array OracleNotice) :
    planOk1 none ns (par9 r.p2).eSeed = true ↔ Desc.Plain.answersMax ns = 1 := by
  rw [K2Common.plan1_iff]
  show r.nonZero = _ ↔ _
  rw [rows_nonZero r hr]
  exact eq_comm

/-! ## Generic steps (no evaluation) -/

theorem mem_madeW {sps : List Spot} {Pq : Option Prep} {x : Spot × Nums} (h : x ∈ madeW sps Pq) :
    ∃ P, Pq = some P ∧ x.1 ∈ sps.filter (fun sp => sp.place.kind == .K2) ∧
      numsAt P x.1.place.link = some x.2 := by
  unfold madeW at h
  cases Pq with
  | none => cases h
  | some P =>
    obtain ⟨sp, hsp, e⟩ := List.mem_filterMap.1 h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨P, rfl, hsp, hn⟩

theorem prepW_z {z : OnBytes.Params.ProofSized} {P : Prep} (h : prepW z = some P) : P.z = z := by
  unfold prepW at h
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rfl

/-- `numsAt`'s group is the link (the number of links at the finish); its samples the setting's. -/
theorem numsAt_grp {P : Prep} {link : Option Nat} {n : Nums} (h : numsAt P link = some n) :
    n.grp = link.getD P.z.request.link.length ∧ n.samples = P.z.set.samples := by
  unfold numsAt at h
  simp only [bind, Option.bind, pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · dsimp only at h
        split at h
        · cases h
        · dsimp only at h
          cases h
          exact ⟨rfl, rfl⟩

/-- The rounds fix every count and the read trees (at equal first trees). -/
theorem fields_of_rounds {p q : P2} (hf : p.firstTree = q.firstTree) (h : rounds p = rounds q) :
    p.work₁ = q.work₁ ∧ p.roots = q.roots ∧ p.seeds = q.seeds ∧ p.nonZero = q.nonZero ∧
      p.work₂ = q.work₂ ∧ p.answers = q.answers ∧ p.positions = q.positions ∧ p.logN = q.logN ∧
      p.read = q.read := by
  let g := fun (k : Nat) (l : List Fmt.DeclaredRound) => (l.getD k default).entry
  have w1 : p.work₁ = q.work₁ := congrArg (fun l => (g 0 l).work) h
  have w2 : p.roots = q.roots := congrArg (fun l => (g 0 l).roots) h
  have w3 : p.seeds = q.seeds := congrArg (fun l => (g 0 l).drawE) h
  have w4 : p.nonZero = q.nonZero := congrArg (fun l => (g 0 l).drawNZ) h
  have w5 : p.work₂ = q.work₂ := congrArg (fun l => (g 1 l).work) h
  have w6 : p.answers = q.answers := congrArg (fun l => (g 1 l).answers) h
  have w7 : p.positions = q.positions := congrArg (fun l => (g 1 l).poss) h
  have w8 : p.logN = q.logN := congrArg (fun l => (g 1 l).logN) h
  have eo : p.read.map (fun r => ((⟨r.2.1, r.2.2, false, p.firstTree + r.1⟩ : Fmt.Shape),
        Fmt.TreeSource.own r.1)) =
      q.read.map (fun r => ((⟨r.2.1, r.2.2, false, q.firstTree + r.1⟩ : Fmt.Shape),
        Fmt.TreeSource.own r.1)) :=
    congrArg (fun l : List Fmt.DeclaredRound => (l.getD 1 default).opens) h
  rw [hf] at eo
  refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, List.map_injective_iff.2 (fun a b hab => ?_) eo⟩
  simp only [Prod.mk.injEq, Fmt.Shape.mk.injEq, Fmt.TreeSource.own.injEq] at hab
  exact Prod.ext hab.2 (Prod.ext hab.1.1 hab.1.2.1)

theorem find_self {M : List (Spot × Nums)} (hnd : (M.map (·.1.name)).Nodup) {x : Spot × Nums}
    (hx : x ∈ M) : M.find? (fun y => y.1.name == x.1.name) = some x := by
  cases h : M.find? (fun y => y.1.name == x.1.name) with
  | none => exact absurd (List.find?_eq_none.1 h x hx) (by simp)
  | some y =>
    have hy := List.mem_of_find?_eq_some h
    have he : y.1.name = x.1.name := by simpa using List.find?_some h
    rw [List.inj_on_of_nodup_map hnd hy hx he]

theorem skAtK_told {hd : Nat → Option Bool} {x : Spot × Nums} {s : Skel} (h : skAtK hd x = some s) :
    s.told = (skSwitch x.1 x.2).told ∧ s.name = x.1.name := by
  unfold skAtK at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨rfl, rfl⟩

theorem told_one {a b : List VerifiableInference.Desc.Oracle} (h : toldFrom 0 [a, []] = [(0, b)]) : a = b := by
  cases a with
  | nil => simp [toldFrom] at h
  | cons o l => simp [toldFrom] at h; exact h

theorem rowOf_mem {n : String} (h : (rows.find? (·.name == n)).isSome = true) : rowOf n ∈ rows := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  unfold rowOf
  rw [hr]
  exact List.mem_of_find?_eq_some hr

/-! ## Closed facts on the written lists (small: no `reqGroups`) -/

/-- What a written K2 place agrees on with its row. -/
def fitB (sp : Spot) (r : Row) : Bool :=
  (rows.find? (·.name == sp.name)).isSome && r.name == sp.name && sp.place == r.place &&
    standsK sp == r.stands && sp.place.link.getD proofSizedFull.request.link.length == r.grp &&
    decide (listAt sp.name = rounds r.p2)

set_option maxRecDepth 1000000 in
theorem spots_fit : (spotsWritten.filter fun sp => sp.place.kind == .K2).all
    (fun sp => fitB sp (rowOf sp.name)) = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem skel_fit : k2SkelW.all (fun s => s.nRounds == 2 && s.told == [(0, (rowOf s.name).sent)]) =
    true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem spots_names : (spotsWritten.filter fun sp => sp.place.kind == .K2).map (·.name) =
    rows.map (·.name) := by decide +kernel

theorem samples_full : proofSizedFull.set.samples = 1 := by decide

/-! ## The tie -/

/-- The made instances: upstream's lot numbers at the written places and sizes (never evaluated). -/
def made : List (Spot × Nums) := madeW spotsWritten (prepW proofSizedFull)

theorem made_nodup : (made.map (·.1.name)).Nodup := by
  unfold made
  rw [k2_made_names, spots_names]
  exact rows_nodup

/-- The sent trees of a made instance are its row's (upstream `k2_row_closedS`). -/
theorem sent_made {x : Spot × Nums} (hx : x ∈ made) :
    oraclesAt x.2.grp x.2.codes x.2.sent = (rowOf x.1.name).sent := by
  obtain ⟨P, -, hx1, -⟩ := mem_madeW hx
  have hc := k2_row_closedS
  rw [k2SkelOf_K] at hc
  have key := skel_fit
  rw [← hc, List.all_eq_true] at key
  have k := key _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_of_mem_filter hx1,
    (List.mem_filter.1 hx1).2⟩))
  simp only [Option.getD_some, Option.map_some] at k
  have hf : (madeW spotsWritten (prepW proofSizedFull)).find? (fun y => y.1.name == x.1.name) =
      some x := find_self made_nodup hx
  rw [hf] at k
  simp only at k
  cases hs : skAtK (hdW (some true)) x with
  | none =>
    rw [hs] at k
    simp [skMute] at k
  | some s =>
    rw [hs] at k
    simp only [Option.getD_some, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨h1, h2⟩ := skAtK_told hs
    rw [h2] at k
    exact told_one (h1.symm.trans k.2)

/-- Two `P2`s with the same fields are equal. -/
theorem P2.ext' {p q : P2} (h1 : p.name = q.name) (h2 : p.place = q.place) (h3 : p.stands = q.stands)
    (h4 : p.grp = q.grp) (h5 : p.firstTree = q.firstTree) (h6 : p.samples = q.samples)
    (h7 : p.work₁ = q.work₁) (h8 : p.roots = q.roots) (h9 : p.seeds = q.seeds)
    (h10 : p.nonZero = q.nonZero) (h11 : p.work₂ = q.work₂) (h12 : p.answers = q.answers)
    (h13 : p.positions = q.positions) (h14 : p.logN = q.logN) (h15 : p.sent = q.sent)
    (h16 : p.read = q.read) : p = q := by
  cases p; cases q; simp_all

/-- **The tie**: each made instance's numbers are its row's. -/
theorem p2_made {x : Spot × Nums} (hx : x ∈ made) : p2Ft 0 x.1 x.2 = (rowOf x.1.name).p2 := by
  obtain ⟨P, hP, hx1, hn⟩ := mem_madeW hx
  have hfit : fitB x.1 (rowOf x.1.name) = true := List.all_eq_true.1 spots_fit _ hx1
  simp only [fitB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
  obtain ⟨⟨⟨⟨⟨-, hname⟩, hplace⟩, hst⟩, hgrp⟩, hrd⟩ := hfit
  have hz := prepW_z hP
  obtain ⟨g1, g2⟩ := numsAt_grp hn
  rw [hz] at g1 g2
  have hl : (k2ListsOk spotsWritten (prepW proofSizedFull) 0 listAt) = true := k2_lists_closed
  unfold k2ListsOk at hl
  have hr := List.all_eq_true.1 (List.all_eq_true.1 hl x hx) x.1 (List.mem_of_mem_filter hx1)
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := fields_of_rounds (p := p2Ft 0 x.1 x.2) (q := (rowOf x.1.name).p2) rfl (hr.trans hrd)
  exact P2.ext' hname.symm hplace ((standsOf_eq x.1).trans hst) (g1.trans hgrp) rfl
    (g2.trans samples_full) f1 f2 f3 f4 f5 f6 f7 f8 (sent_made hx) f9

theorem rowOf_made {x : Spot × Nums} (hx : x ∈ made) : rowOf x.1.name ∈ rows := by
  obtain ⟨-, -, hx1, -⟩ := mem_madeW hx
  have hfit : fitB x.1 (rowOf x.1.name) = true := List.all_eq_true.1 spots_fit _ hx1
  simp only [fitB, Bool.and_eq_true] at hfit
  exact rowOf_mem hfit.1.1.1.1.1

/-- **`planOk` at every made instance.** -/
theorem planOk_made {Cl : Type} {x : Spot × Nums} (hx : x ∈ made) :
    (codeSwitchKind (Cl := Cl) (p2Ft 0 x.1 x.2)).planOk = true := by
  rw [p2_made hx]; exact planOk_row (rowOf_made hx)

/-- **The lot's own list** (`p2All`, what the lot's blocks are made of): under upstream's two ties
(`prepOf … = prepW proofSizedFull`, first tree 0), each place's numbers are its row's. -/
theorem lot_p2 {Zq : Pub} {G : Ground} (hP : prepOf Zq G = prepW proofSizedFull)
    (hF : Zq.P.firstTree = 0) {y : Spot × P2} (hy : y ∈ p2All Zq G spotsWritten) :
    y.2 = (rowOf y.1.name).p2 ∧ rowOf y.1.name ∈ rows := by
  rw [p2All_made, hP] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  refine ⟨?_, rowOf_made hx⟩
  show Johnson.AtFull.Lots.K2.p2Of Zq x.1 x.2 = _
  rw [p2Of_ft, hF]
  exact p2_made hx

/-! ## K2-2b's plan constants (`K2Join.AddFits`, `hcode`)

`lengths`, `logC`, `logZ` hold at the written codes, for any code index; a caller with
`S.codes = proofSizedFull.codes` (upstream's `t3`, carried by the run) gets them. `restMain`,
`keptPos` speak of the record's target `i.T` (`reqGroupAt`) and stay with the caller. `hcode`'s right
side, the LOC entry's `logN`, is 23 at every row (`rows_logN`); its left side reads the record's
old code. -/

theorem rows_logN : ∀ r ∈ rows, r.logN = 23 := by decide

theorem lengths_full : proofSizedFull.codes.lengthsOk = true := by decide +kernel

theorem base_logN : proofSizedFull.codes.base.all (fun c => decide (c.logN ≤ 32)) = true := by decide +kernel
theorem mask_logN : proofSizedFull.codes.mask.all (fun c => decide (c.logN ≤ 32)) = true := by decide +kernel

theorem logN_getD {a : Array Code} (h : a.all (fun c => decide (c.logN ≤ 32)) = true)
    (hd : (default : Code).logN ≤ 32) (k : Nat) : (a.getD k default).logN ≤ 32 := by
  rw [Array.getD_eq_getD_getElem?]
  cases hk : a[k]? with
  | none => exact hd
  | some c =>
    have hm : c ∈ a := Array.mem_of_getElem? hk
    exact of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.1 h) c hm)

theorem logC_of {S : Statement} (h : S.codes = proofSizedFull.codes) (k : Nat) :
    (S.codes.base.getD k default).logN ≤ 32 := by
  rw [h]; exact logN_getD base_logN (by decide) k

theorem logZ_of {S : Statement} (h : S.codes = proofSizedFull.codes) (k : Nat) :
    (S.codes.mask.getD k default).logN ≤ 32 := by
  rw [h]; exact logN_getD mask_logN (by decide) k

theorem lengths_of {S : Statement} (h : S.codes = proofSizedFull.codes) : S.codes.lengthsOk = true := by
  rw [h]; exact lengths_full

end FlashVerify.Lane.Enc.K2Instances
