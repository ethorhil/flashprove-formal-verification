import FlashVerify.Lane.Prox.RecordGroup

/-! BASE checks that read fixed public plan data. The carried state's code
table is tied to this public table by a representation equation. -/
namespace FlashVerify.Lane.Prox.RecordBasePlan
open FlashVerify.E3
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def check (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) : Bool :=
  decide (stageAt p j cur = some stage) && (codes.base[stage.code]?).isSome &&
    decide (stage.k = 0) && (guardedProximityTestParts.base p j cur ds).planOk

def circuit (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) : FormalAssertion (F P) unit :=
  RecordGroup.publicGuard (check p j cur ds codes stage)

structure Facts (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage) : Prop where
  stageAt : stageAt p j cur = some stage
  code : ∃ code, codes.base[stage.code]? = some code
  finalStage : stage.k = 0
  plan : (guardedProximityTestParts.base p j cur ds).planOk = true

theorem facts_of_spec (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (h : (circuit p j cur ds codes stage).Spec ()) : Facts p j cur ds codes stage := by
  change check p j cur ds codes stage = true at h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hc⟩, hk⟩, hp⟩ := h
  refine ⟨hs, ?_, hk, hp⟩
  cases he : codes.base[stage.code]? with
  | none => simp [he] at hc
  | some code => exact ⟨code, rfl⟩

theorem facts_of_circuit (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (ds : List Fmt.DeclaredRound)
    (codes : OnBytes.Codes) (stage : OnBytes.Params.IoppStage)
    (offset : Nat) (env : Environment (F P))
    (hh : ConstraintsHold.Soundness env
      (((circuit p j cur ds codes stage).main ()).operations offset)) :
    Facts p j cur ds codes stage :=
  facts_of_spec p j cur ds codes stage
    ((RecordGroup.public_soundness _ offset env () () rfl trivial hh).1)

end FlashVerify.Lane.Prox.RecordBasePlan
