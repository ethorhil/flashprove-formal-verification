import FlashVerify.Lane.Prox.RecordGroup

/-! Checks of the fixed public FOLD cut. Entry decomposition and exhaustion
are computed from the declared rounds, never from supplied yes/no cells. -/
namespace FlashVerify.Lane.Prox.RecordFoldPlan
open FlashVerify.E3
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def check (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) : Bool :=
  decide (stageAt p j cur = some stage) && decide (p.idx[j + 1]? = some next) &&
  decide ((cut.map (·.entry)).take (1 + stage.k) = eE :: eR) &&
  (eE :: eR).all (·.rows == 0) &&
  decide ((cut.map (·.entry)).drop (1 + stage.k) = []) &&
  noStored cut && cut.all (fun d => decide (d.entry.logN ≤ 32))

def circuit (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) : FormalAssertion (F P) unit :=
  RecordGroup.publicGuard (check p j cur cut stage next eE eR)

structure Facts (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat)
    (eE : Fmt.Entry) (eR : List Fmt.Entry) : Prop where
  stageAt : stageAt p j cur = some stage
  nextIdx : p.idx[j + 1]? = some next
  entries : (cut.map (·.entry)).take (1 + stage.k) = eE :: eR
  noRows : (eE :: eR).all (·.rows == 0) = true
  entriesDone : (cut.map (·.entry)).drop (1 + stage.k) = []
  noStored : noStored cut = true
  logN : cut.all (fun d => decide (d.entry.logN ≤ 32)) = true

theorem facts_of_spec (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat) (eE : Fmt.Entry) (eR : List Fmt.Entry)
    (h : (circuit p j cur cut stage next eE eR).Spec ()) :
    Facts p j cur cut stage next eE eR := by
  change check p j cur cut stage next eE eR = true at h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hs, hn⟩, he⟩, hr⟩, hd⟩, hns⟩, hl⟩ := h
  exact ⟨hs, hn, he, hr, hd, hns, hl⟩

theorem facts_of_circuit (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (stage : OnBytes.Params.IoppStage) (next : Nat × Nat) (eE : Fmt.Entry) (eR : List Fmt.Entry)
    (offset : Nat) (env : Environment (F P))
    (hh : ConstraintsHold.Soundness env
      (((circuit p j cur cut stage next eE eR).main ()).operations offset)) :
    Facts p j cur cut stage next eE eR :=
  facts_of_spec p j cur cut stage next eE eR
    ((RecordGroup.public_soundness _ offset env () () rfl trivial hh).1)

end FlashVerify.Lane.Prox.RecordFoldPlan
