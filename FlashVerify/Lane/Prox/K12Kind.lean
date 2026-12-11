import FlashVerify.Lane.Prox.K12Stages
import FlashVerify.Lane.Prox.K12Instances
import Johnson.Desc.K12.Law.PlaceKeyRangesFull
import Johnson.Desc.K12.Seat

/-!
# K12-9: the guarded kind at the nine written instances

Only whole-part steps enter through `K12Stages.PartSteps`. In particular the switch
is its `StageSteps.next.switch_step` field, owned by K12-6. No record predicate,
check cell, computed sum, or circuit adapter is assumed here.

`params` uses upstream's written P12 values (and the actual typed link parameter
expression). The proof U/O/W literals have older relative piece addresses; only
their `place` fields are changed to the enclosing chain's addresses. Binding a
live planner output to these written values belongs to enclosing arm integration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Kind

open VerifiableInference.Desc VerifiableInference.Desc.K12
open FlashVerify.Contract FlashVerify.Compose K12Stages
open Fmt.M1 (Stage)

/-- The census IDs, with the link's seventh block at zero-based piece 6. -/
inductive Instance where
  | proof_1_2 | proof_2_9 | proof_2_10 | proof_3_2
  | key_1_5 | key_2_9 | key_2_10 | key_3_2 | link_7

def params : Instance → P12
  | .proof_1_2 => H2K.Member.piLFull
  | .proof_2_9 => { H2K.Member.piUFull with place := ⟨2, none, 9, .K12⟩ }
  | .proof_2_10 => { H2K.Member.piOFull with place := ⟨2, none, 10, .K12⟩ }
  | .proof_3_2 => { H2K.Member.piWFull with place := ⟨3, none, 2, .K12⟩ }
  | .key_1_5 => H2K.Member.piKRFull
  | .key_2_9 => H2K.Member.piKUFull
  | .key_2_10 => H2K.Member.piKOFull
  | .key_3_2 => H2K.Member.piKWFull
  | .link_7 => K12Instances.linkParams

def stages : Instance → List Stage
  | .proof_1_2 => K12Instances.proof_1_2
  | .proof_2_9 => K12Instances.proof_2_9
  | .proof_2_10 => K12Instances.proof_2_10
  | .proof_3_2 => K12Instances.proof_3_2
  | .key_1_5 => K12Instances.key_1_5
  | .key_2_9 => K12Instances.key_2_9
  | .key_2_10 => K12Instances.key_2_10
  | .key_3_2 => K12Instances.key_3_2
  | .link_7 => K12Instances.link_7

def roundCount : Instance → Nat
  | .proof_1_2 => 33
  | .proof_2_9 | .key_2_9 => 35
  | .proof_2_10 | .key_2_10 => 24
  | .proof_3_2 | .key_3_2 => 30
  | .key_1_5 => 23
  | .link_7 => 36

theorem params_stages (i : Instance) : (params i).nums.stages = stages i := by
  cases i
  · exact K12Instances.proof_1_2_parameters
  · exact K12Instances.proof_2_9_parameters
  · exact K12Instances.proof_2_10_parameters
  · exact K12Instances.proof_3_2_parameters
  · rfl
  · rfl
  · rfl
  · rfl
  · exact K12Instances.link_7_parameters

theorem sizes_ok (i : Instance) : sizesOk (params i).nums.stages (params i).answers = true := by
  rw [params_stages]
  cases i
  · exact K12Instances.proof_1_2_sizesOk
  · exact K12Instances.proof_2_9_sizesOk
  · exact K12Instances.proof_2_10_sizesOk
  · exact K12Instances.proof_3_2_sizesOk
  · exact K12Instances.key_1_5_sizesOk
  · exact K12Instances.key_2_9_sizesOk
  · exact K12Instances.key_2_10_sizesOk
  · exact K12Instances.key_3_2_sizesOk
  · simpa only [params, K12Instances.link_7_answers] using K12Instances.link_7_sizesOk

theorem rounds_in (i : Instance) : roundsIn (params i).nums.stages = roundCount i := by
  rw [params_stages]
  cases i
  · exact K12Instances.proof_1_2_rounds
  · exact K12Instances.proof_2_9_rounds
  · exact K12Instances.proof_2_10_rounds
  · exact K12Instances.proof_3_2_rounds
  · exact K12Instances.key_1_5_rounds
  · exact K12Instances.key_2_9_rounds
  · exact K12Instances.key_2_10_rounds
  · exact K12Instances.key_3_2_rounds
  · exact K12Instances.link_7_rounds

theorem stages_nonempty (i : Instance) : stages i ≠ [] := by
  cases i <;> decide +kernel

def first (i : Instance) : Stage := (stages i).head (stages_nonempty i)
def rest (i : Instance) : List Stage := (stages i).tail
def rounds (i : Instance) : List Fmt.DeclaredRound :=
  (H2U.roundsOfNums (params i).nums).getD []
def laid (i : Instance) : Laid := (rounds i).zip (params i).oracles

theorem stages_cons (i : Instance) : (params i).nums.stages = first i :: rest i := by
  rw [params_stages]
  simp only [first, rest, List.cons_head_tail]

theorem rounds_made (i : Instance) :
    H2U.roundsOfNums (params i).nums = some (rounds i) := by
  cases i <;> decide +kernel

theorem oracles_made (i : Instance) : (H2U.testOracles (params i).nums).isSome = true := by
  cases i <;> decide +kernel

/-- The non-size conjuncts, including the guarded parts' own plan checks. -/
theorem plan_checks (i : Instance) :
    (rounds i).length = roundCount i ∧
    (params i).oracles.length = (rounds i).length ∧
    (params i).oracles.map (·.map fun o => (o.logLength, o.words)) =
      (H2U.testOracles (params i).nums).getD [] ∧
    (kindBody guardedProximityTestParts (params i) (first i) (rest i) (laid i) :
      Block T12 Unit).planOk = true := by
  cases i <;> decide +kernel

def kind (i : Instance) : Block T12 Unit := proximityTestKind guardedProximityTestParts (params i)

/-- All plan conjuncts are computed; none is a premise of the step theorem. -/
theorem plan_ok (i : Instance) : (kind i).planOk = true := by
  have h := plan_checks i
  unfold kind proximityTestKind
  rw [stages_cons, rounds_made]
  cases ho : H2U.testOracles (params i).nums with
  | none => have hx := oracles_made i; simp [ho] at hx
  | some os =>
    have hs := sizes_ok i
    rw [stages_cons] at hs
    have hn := rounds_in i
    rw [stages_cons] at hn
    have hshape : (params i).oracles.map (·.map fun o => (o.logLength, o.words)) = os := by
      simpa only [ho, Option.getD_some] using h.2.2.1
    change (sizesOk (first i :: rest i) (params i).answers &&
      (rounds i).length == roundsIn (first i :: rest i) &&
      (params i).oracles.length == (rounds i).length &&
      (params i).oracles.map (·.map fun o => (o.logLength, o.words)) == os &&
      (kindBody guardedProximityTestParts (params i) (first i) (rest i) (laid i) :
        Block T12 Unit).planOk) = true
    simp only [hs, hn, h.1, h.2.1, hshape, h.2.2.2, beq_self_eq_true, Bool.and_self]

theorem kind_rounds (i : Instance) : (kind i).rounds = rounds i := by
  have h := k12_rounds guardedProximityTestParts (params i) (plan_ok i)
  rw [rounds_made] at h
  exact (Option.some.inj h).symm

theorem kind_round_count (i : Instance) : (kind i).rounds.length = roundCount i := by
  rw [kind_rounds]
  exact (plan_checks i).1

theorem laid_length (i : Instance) : (laid i).length = roundCount i := by
  simp only [laid, List.length_zip, (plan_checks i).2.1, Nat.min_self, (plan_checks i).1]

/-- The extra checks introduced by `Block.inside` vanish for this kind. -/
theorem inside_plan_ok {S : Type} (i : Instance) (enter : S → Except String T12)
    (leave : S → T12 → Except String S) :
    (Block.inside enter (kind i) leave).planOk = true := by
  change ((kind i).planOk && (kind i).claims.isEmpty && (kind i).after.isEmpty) = true
  rw [plan_ok]
  simp only [kind, k12_claims_nil, k12_after_nil, List.isEmpty_nil, Bool.and_self]

/-- A whole inner step, consumed completely, lifts through any upstream inside seat. -/
theorem inside_blockStep {S T Cl : Type} (ft : Nat) (b : Block T Cl)
    (enter : S → Except String T) (leave : S → T → Except String S)
    (s s' : S) (t t' : T) (w : BWit) (he : enter s = .ok t)
    (hb : blockStep ft b t w = some t') (hl : leave s t' = .ok s') :
    blockStep ft (Block.inside enter b leave) s w = some s' := by
  apply blockStep_eq_some.2
  exact (inside_step enter b leave ft s s' w.1 w.2 w.2.length).2
    ⟨t, t', he, blockStep_eq_some.1 hb, hl⟩

/-- K12-8a's whole-part interface at the instance's exact declared cuts. -/
abbrev Parts (i : Instance) (ft : Nat) (ws : List BWit) (t : T12) :=
  PartSteps ft guardedProximityTestParts (params i) (Cl := Unit)
    (first i) (rest i) (laid i) ws t

theorem step_of_parts (i : Instance) {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts i ft ws t) : blockStep ft (kind i) t P.wit = some P.last :=
  k12_step_of_parts (params i) (first i) (rest i) (rounds i)
    (stages_cons i) (rounds_made i) (oracles_made i) ws t P

theorem inside_of_parts {S : Type} (i : Instance) {ft : Nat} {ws : List BWit}
    (enter : S → Except String T12) (leave : S → T12 → Except String S)
    (s s' : S) (t : T12) (P : Parts i ft ws t)
    (he : enter s = .ok t) (hl : leave s P.last = .ok s') :
    (Block.inside enter (kind i) leave).planOk = true ∧
      blockStep ft (Block.inside enter (kind i) leave) s P.wit = some s' :=
  ⟨inside_plan_ok i enter leave,
    inside_blockStep ft (kind i) enter leave s s' t P.last P.wit he (step_of_parts i P) hl⟩

/-- The shared-chain seat writes exactly `st`, `book`, and `roots`; its other fields frame. -/
theorem shared_inside_of_parts (i : Instance) {ft : Nat} {ws : List BWit}
    (g : Desc.K14.Lin → Nat)
    (mask : Desc.K14.Lin → Option Nat)
    (s : Desc.K14.St)
    (P : Parts i ft ws ⟨s.st, s.book, s.roots, g s.loc, .nothing, mask s.loc⟩) :
    (Block.inside (Seat.enter g mask) (kind i) Seat.leave).planOk = true ∧
      blockStep ft (Block.inside (Seat.enter g mask) (kind i) Seat.leave) s P.wit =
        some { s with st := P.last.st, book := P.last.book, roots := P.last.roots } :=
  inside_of_parts i (Seat.enter g mask) Seat.leave s _ _ P rfl rfl

/-- The link uses its actual typed `testBlock frP`, including the maker's fallbacks. -/
theorem link_test_of_parts {ft : Nat} {ws : List BWit}
    (s : Desc.K15.St)
    (P : Parts .link_7 ft ws ⟨s.st, s.book, s.roots, s.loc.g, .nothing, s.loc.firstMask⟩) :
    (Desc.K15.testBlock Desc.K15.frP).planOk = true ∧
      blockStep ft (Desc.K15.testBlock Desc.K15.frP) s P.wit =
        some { s with st := P.last.st, book := P.last.book, roots := P.last.roots } :=
  inside_of_parts .link_7 Desc.K15.enter Desc.K15.leave s _ _ P rfl rfl

/-- The enclosing arm owns equality of a live maker's full P12 with the written instance.
Stage or round-count equality alone is deliberately insufficient. -/
theorem live_plan_ok (i : Instance) (p : P12) (params_eq : p = params i) :
    (proximityTestKind guardedProximityTestParts p : Block T12 Unit).planOk = true := by
  subst p
  exact plan_ok i

theorem proof_1_2_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .proof_1_2 ft ws t) :
    blockStep ft (kind .proof_1_2) t P.wit = some P.last := step_of_parts _ P

theorem proof_2_9_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .proof_2_9 ft ws t) :
    blockStep ft (kind .proof_2_9) t P.wit = some P.last := step_of_parts _ P

theorem proof_2_10_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .proof_2_10 ft ws t) :
    blockStep ft (kind .proof_2_10) t P.wit = some P.last := step_of_parts _ P

theorem proof_3_2_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .proof_3_2 ft ws t) :
    blockStep ft (kind .proof_3_2) t P.wit = some P.last := step_of_parts _ P

theorem key_1_5_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .key_1_5 ft ws t) :
    blockStep ft (kind .key_1_5) t P.wit = some P.last := step_of_parts _ P

theorem key_2_9_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .key_2_9 ft ws t) :
    blockStep ft (kind .key_2_9) t P.wit = some P.last := step_of_parts _ P

theorem key_2_10_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .key_2_10 ft ws t) :
    blockStep ft (kind .key_2_10) t P.wit = some P.last := step_of_parts _ P

theorem key_3_2_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .key_3_2 ft ws t) :
    blockStep ft (kind .key_3_2) t P.wit = some P.last := step_of_parts _ P

theorem link_7_step {ft : Nat} {ws : List BWit} {t : T12}
    (P : Parts .link_7 ft ws t) :
    blockStep ft (kind .link_7) t P.wit = some P.last := step_of_parts _ P

end FlashVerify.Lane.Prox.K12Kind
