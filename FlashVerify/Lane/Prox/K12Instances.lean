import FlashVerify.Lane.Prep.KindShapes
import Johnson.Desc.Ok.PlanWritten.SizedLit
import Johnson.Desc.K12.Law.PlacesFull
import Johnson.Goal.PlanValues.KeySizedReturns
import Johnson.Desc.K15.TypedP

/-!
# K12-10: the nine full-size stage lists

These are projections of upstream's typed stored plan, not numbers read from JSON.
The JSON's instance IDs label the nine theorem families below. Full stage records
(both codes, k, h and t), round counts and `sizesOk` are kernel checked.

`proofSizedFull` and `Lk6.AtPlan.keyFull` are written sizing results. Relating a
live parsed file to those results is a separate obligation; see K12-10.md.
The link's `frP` is the parameter actually used by its written description.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Instances
open VerifiableInference.Desc
open VerifiableInference.PlanWritten (proofSizedFull)
open OnBytes.Params

/-- Compact notation for a complete upstream stage, including both code triples. -/
def stage (C Z : Fmt.M1.Code) (k h t : Nat) : Fmt.M1.Stage := ⟨C, Z, k, h, t⟩

def proof_1_2 : List Fmt.M1.Stage := proofSizedFull.last.stages.map H2U.stageNums
def proof_2_9 : List Fmt.M1.Stage := proofSizedFull.batch.folded.stages.map H2U.stageNums
def proof_2_10 : List Fmt.M1.Stage := proofSizedFull.batch.omega.stages.map H2U.stageNums
def proof_3_2 : List Fmt.M1.Stage := proofSizedFull.batch.own.stages.map H2U.stageNums

def key_1_5 : List Fmt.M1.Stage := Lk6.AtPlan.keyFull.ranges.test.stages.map H2U.stageNums
def key_2_9 : List Fmt.M1.Stage := Lk6.AtPlan.keyFull.once.folded.stages.map H2U.stageNums
def key_2_10 : List Fmt.M1.Stage := Lk6.AtPlan.keyFull.once.omega.stages.map H2U.stageNums
def key_3_2 : List Fmt.M1.Stage := Lk6.AtPlan.keyFull.once.own.stages.map H2U.stageNums

def link_7 : List Fmt.M1.Stage := Desc.K15.frP.stages.map H2U.stageNums

theorem proof_1_2_stages : proof_1_2 =
    [stage ⟨23, 4194304, 219⟩ ⟨17, 8192, 219⟩ 1 0 219,
     stage ⟨22, 262144, 55⟩ ⟨17, 4096, 55⟩ 4 3 55,
     stage ⟨19, 32768, 55⟩ ⟨16, 2048, 55⟩ 3 3 55,
     stage ⟨16, 4096, 55⟩ ⟨15, 1024, 55⟩ 3 3 55,
     stage ⟨13, 256, 46⟩ ⟨13, 256, 46⟩ 4 4 46,
     stage ⟨15, 256, 44⟩ ⟨15, 1024, 44⟩ 0 0 44] := rfl

theorem proof_2_9_stages : proof_2_9 =
    [stage ⟨24, 4194304, 101⟩ ⟨13, 64, 152⟩ 7 0 101,
     stage ⟨21, 131072, 54⟩ ⟨12, 256, 54⟩ 5 2 54,
     stage ⟨17, 8192, 54⟩ ⟨12, 256, 54⟩ 4 2 54,
     stage ⟨13, 512, 54⟩ ⟨12, 256, 54⟩ 4 2 54,
     stage ⟨14, 512, 51⟩ ⟨14, 1024, 51⟩ 0 0 51] := rfl

theorem proof_2_10_stages : proof_2_10 =
    [stage ⟨22, 262144, 3571⟩ ⟨13, 64, 152⟩ 4 0 51,
     stage ⟨18, 16384, 51⟩ ⟨14, 512, 51⟩ 4 3 51,
     stage ⟨14, 1024, 51⟩ ⟨13, 256, 51⟩ 4 3 51,
     stage ⟨15, 1024, 41⟩ ⟨15, 1024, 41⟩ 0 0 41] := rfl

theorem proof_3_2_stages : proof_3_2 =
    [stage ⟨22, 262144, 3571⟩ ⟨13, 256, 55⟩ 5 1 55,
     stage ⟨18, 16384, 55⟩ ⟨15, 1024, 55⟩ 4 3 55,
     stage ⟨15, 2048, 55⟩ ⟨14, 512, 55⟩ 3 3 55,
     stage ⟨13, 256, 46⟩ ⟨13, 256, 46⟩ 3 3 46,
     stage ⟨15, 256, 44⟩ ⟨15, 1024, 44⟩ 0 0 44] := rfl

theorem key_1_5_stages : key_1_5 =
    [stage ⟨22, 262144, 49⟩ ⟨16, 4096, 49⟩ 4 4 49,
     stage ⟨19, 16384, 39⟩ ⟨17, 2048, 39⟩ 4 3 39,
     stage ⟨17, 2048, 33⟩ ⟨17, 1024, 33⟩ 3 3 33,
     stage ⟨20, 2048, 25⟩ ⟨20, 4096, 25⟩ 0 0 25] := rfl

theorem key_2_9_stages : key_2_9 =
    [stage ⟨24, 4194304, 97⟩ ⟨13, 64, 146⟩ 7 0 97,
     stage ⟨21, 131072, 52⟩ ⟨12, 256, 52⟩ 5 2 52,
     stage ⟨17, 8192, 52⟩ ⟨12, 256, 52⟩ 4 2 52,
     stage ⟨13, 512, 52⟩ ⟨12, 256, 52⟩ 4 2 52,
     stage ⟨14, 512, 49⟩ ⟨14, 1024, 49⟩ 0 0 49] := rfl

theorem key_2_10_stages : key_2_10 =
    [stage ⟨22, 262144, 98⟩ ⟨13, 64, 146⟩ 4 0 49,
     stage ⟨18, 16384, 49⟩ ⟨14, 128, 49⟩ 4 3 49,
     stage ⟨14, 1024, 49⟩ ⟨13, 64, 49⟩ 4 3 49,
     stage ⟨15, 1024, 39⟩ ⟨15, 512, 39⟩ 0 0 39] := rfl

theorem key_3_2_stages : key_3_2 =
    [stage ⟨22, 262144, 98⟩ ⟨13, 256, 49⟩ 5 1 49,
     stage ⟨18, 16384, 49⟩ ⟨15, 128, 49⟩ 4 3 49,
     stage ⟨15, 2048, 49⟩ ⟨14, 64, 49⟩ 3 3 49,
     stage ⟨13, 256, 41⟩ ⟨13, 64, 41⟩ 3 3 41,
     stage ⟨15, 256, 29⟩ ⟨15, 256, 29⟩ 0 0 29] := rfl

theorem link_7_stages : link_7 =
    [stage ⟨24, 4194304, 97⟩ ⟨13, 64, 97⟩ 8 0 97,
     stage ⟨21, 131072, 49⟩ ⟨12, 128, 49⟩ 5 2 49,
     stage ⟨17, 8192, 49⟩ ⟨12, 128, 49⟩ 4 2 49,
     stage ⟨13, 512, 50⟩ ⟨12, 128, 50⟩ 4 2 50,
     stage ⟨14, 512, 40⟩ ⟨14, 512, 40⟩ 0 0 40] := rfl

/-! The complete lists above, projected to fold counts for the chunk schedule. -/
theorem proof_1_2_ks : proof_1_2.map (·.k) = [1, 4, 3, 3, 4, 0] := rfl
theorem proof_2_9_ks : proof_2_9.map (·.k) = [7, 5, 4, 4, 0] := rfl
theorem proof_2_10_ks : proof_2_10.map (·.k) = [4, 4, 4, 0] := rfl
theorem proof_3_2_ks : proof_3_2.map (·.k) = [5, 4, 3, 3, 0] := rfl
theorem key_1_5_ks : key_1_5.map (·.k) = [4, 4, 3, 0] := rfl
theorem key_2_9_ks : key_2_9.map (·.k) = [7, 5, 4, 4, 0] := rfl
theorem key_2_10_ks : key_2_10.map (·.k) = [4, 4, 4, 0] := rfl
theorem key_3_2_ks : key_3_2.map (·.k) = [5, 4, 3, 3, 0] := rfl
theorem link_7_ks : link_7.map (·.k) = [8, 5, 4, 4, 0] := rfl

/-! The formula is the one in `Prep.Kinds.k12_round_formula`. -/
theorem proof_1_2_rounds : K12.roundsIn proof_1_2 = 33 := rfl
theorem proof_2_9_rounds : K12.roundsIn proof_2_9 = 35 := rfl
theorem proof_2_10_rounds : K12.roundsIn proof_2_10 = 24 := rfl
theorem proof_3_2_rounds : K12.roundsIn proof_3_2 = 30 := rfl
theorem key_1_5_rounds : K12.roundsIn key_1_5 = 23 := rfl
theorem key_2_9_rounds : K12.roundsIn key_2_9 = 35 := rfl
theorem key_2_10_rounds : K12.roundsIn key_2_10 = 24 := rfl
theorem key_3_2_rounds : K12.roundsIn key_3_2 = 30 := rfl
theorem link_7_rounds : K12.roundsIn link_7 = 36 := rfl

/-! The actual `sizesOk` inputs include all code lengths, tails and mask counts. -/
theorem proof_1_2_sizesOk : K12.sizesOk proof_1_2 proofSizedFull.set.samples = true := by decide +kernel
theorem proof_2_9_sizesOk : K12.sizesOk proof_2_9 proofSizedFull.set.samples = true := by decide +kernel
theorem proof_2_10_sizesOk : K12.sizesOk proof_2_10 proofSizedFull.set.samples = true := by decide +kernel
theorem proof_3_2_sizesOk : K12.sizesOk proof_3_2 proofSizedFull.set.samples = true := by decide +kernel
theorem key_1_5_sizesOk : K12.sizesOk key_1_5 Lk6.AtPlan.keyFull.set.samples = true := by decide +kernel
theorem key_2_9_sizesOk : K12.sizesOk key_2_9 Lk6.AtPlan.keyFull.set.samples = true := by decide +kernel
theorem key_2_10_sizesOk : K12.sizesOk key_2_10 Lk6.AtPlan.keyFull.set.samples = true := by decide +kernel
theorem key_3_2_sizesOk : K12.sizesOk key_3_2 Lk6.AtPlan.keyFull.set.samples = true := by decide +kernel
theorem link_7_sizesOk : K12.sizesOk link_7 Desc.K15.frP.set.samples = true := by decide +kernel

/-! Ties to the proof's closed P12 parameters (their place numbers are not reused). -/
theorem proof_1_2_parameters : H2K.Member.piLFull.nums.stages = proof_1_2 := rfl
theorem proof_2_9_parameters : H2K.Member.piUFull.nums.stages = proof_2_9 := rfl
theorem proof_2_10_parameters : H2K.Member.piOFull.nums.stages = proof_2_10 := rfl
theorem proof_3_2_parameters : H2K.Member.piWFull.nums.stages = proof_3_2 := rfl

/-! The ranges' serialized plan lists the same (k,h)'s as its solved stages. -/
theorem key_1_5_ranges :
    Lk6.AtPlan.keyFull.ranges.x.stages.map (fun s => (s.k, s.h)) =
      key_1_5.map (fun s => (s.k, s.h)) := rfl

theorem key_2_9_shape : keyOnceShape.testU.map (fun s => (s.k, s.h)) =
    key_2_9.map (fun s => (s.k, s.h)) := rfl
theorem key_2_10_shape : keyOnceShape.testOmega.map (fun s => (s.k, s.h)) =
    key_2_10.map (fun s => (s.k, s.h)) := rfl
theorem key_3_2_shape : keyOnceShape.testOwn.map (fun s => (s.k, s.h)) =
    key_3_2.map (fun s => (s.k, s.h)) := rfl

/-- The very parameter expression used in `Desc.K15.testBlock`, including its fallbacks. -/
def linkParams : K12.P12 :=
  let place : Place := ⟨1, none, 6, .K12⟩
  ((Desc.K15.numsOf Desc.K15.frP).map (H2U.proximityTestParametersAt place)).getD
    (H2U.noP12 place)

theorem link_7_parameters : linkParams.nums.stages = link_7 := by decide +kernel

theorem link_7_answers : linkParams.answers = Desc.K15.frP.set.samples := by decide +kernel

theorem link_7_parameter_sizesOk : K12.sizesOk linkParams.nums.stages linkParams.answers = true := by
  rw [link_7_parameters, link_7_answers]
  exact link_7_sizesOk

/-- Seventh actual typed link block (zero-based piece 6), not a wanted-schedule entry. -/
theorem link_7_block :
    ((Desc.K15.linkProtocolChain Desc.K15.frP).blocksInOrder[6]?).map
      (fun b => (b.place, b.rounds.length)) = some (⟨1, none, 6, .K12⟩, 36) := by
  decide +kernel

theorem round_totals :
    K12.roundsIn proof_1_2 + K12.roundsIn proof_2_9 +
      K12.roundsIn proof_2_10 + K12.roundsIn proof_3_2 = 122 ∧
    K12.roundsIn key_1_5 + K12.roundsIn key_2_9 +
      K12.roundsIn key_2_10 + K12.roundsIn key_3_2 = 112 ∧
    K12.roundsIn link_7 = 36 := by decide +kernel

end FlashVerify.Lane.Prox.K12Instances
