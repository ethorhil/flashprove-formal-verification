import FlashVerify.Lane.Prox.K12ReplayChain
import Johnson.Desc.First.Close.TailHead

/-! The clear steps do change the index-mask ledger. They preserve sample rows, group
rows and the last closing, and move that closing from the live frame into check. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayClear

open OnBytes OnBytes.Model VerifiableInference.Desc
open K12ReplayFull K12ReplayStore K12ReplayPath K12ReplayEntry K12ReplayChain
open Johnson.Desc.First.Walk

def RowKeepsSamples (row : RowFn) : Prop :=
  ∀ (masks : Nat) (w : WsForkOut) (claims : Nat) (oracles : Array OnBytes.Oracle)
    (out : TensorRow × Array OnBytes.Oracle), row masks w claims oracles = .ok out →
    ∀ j : Nat, (out.2[j]?).map OnBytes.Oracle.sampleRows =
      (oracles[j]?).map OnBytes.Oracle.sampleRows

theorem pendingRowO_keepsSamples (lay : WsLay) (lin : Params.LinShape) :
    RowKeepsSamples (fun masks w claims oracles => First.Pend.pendingRowO lay masks w claims lin oracles) := by
  intro masks w claims oracles out hr
  unfold First.Pend.pendingRowO at hr
  repeat' first
    | ((try dsimp only [bind, Except.bind, pure, Except.pure] at hr); split at hr)
    | contradiction
  all_goals
    cases hr
    intro j
    simp only [Array.getElem?_modify]
    split <;> cases oracles[j]? <;> rfl

theorem leaveLink_result (s s' : First.S) (hr : s.leaveLink? = .ok s') :
    s'.st = s.st ∧ s'.check = s.live := by
  unfold First.S.leaveLink? First.S.leaveLink at hr
  split at hr
  · obtain ⟨he, _⟩ := (First.S.unmarked_ok _ _).mp hr
    cases he
    exact ⟨rfl, rfl⟩
  · unfold First.S.mark First.S.unmarked at hr
    cases hf : s.failed <;> simp [hf] at hr

/-- The clear step uses its actual row producer. Its only statement mutation is a
ledger update, discharged by RowKeepsSamples, not by assuming statement equality. -/
theorem clearWith_stores {env : Env} (X : LinkPub) (counts : First.S → Except String Unit)
    (left : First.S → Option WsForkOut) (row : RowFn) (hrow : RowKeepsSamples row)
    (s s' : First.S) (hb : Stores env s.st)
    (hr : clearWith X counts left row s = .ok s') :
    Stores env s'.st ∧ s'.check.frame.rows = s.live.frame.rows := by
  unfold clearWith at hr
  split at hr
  · obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨pair, _, hr⟩ := bind_ok hr
    rcases pair with ⟨check, pending⟩
    cases pending with
    | none =>
      obtain ⟨hst, hc⟩ := leaveLink_result s s' hr
      exact ⟨hst ▸ hb, congrArg (fun c => c.frame.rows) hc⟩
    | some w =>
      dsimp only at hr
      cases hmade : row s.out.indexMasks w X.NCL s.st.oracles with
      | error e => rw [hmade] at hr; cases hr
      | ok out =>
        rw [hmade] at hr
        obtain ⟨hst, hc⟩ := leaveLink_result _ s' hr
        obtain ⟨gs, ss, hb, hs⟩ := hb
        refine ⟨⟨gs, ss, ?_, hs⟩, congrArg (fun c => c.frame.rows) hc⟩
        rw [hst]
        apply hb.transport
        · intro g; rfl
        · intro o
          unfold oracleRows
          rw [hrow _ _ _ _ out hmade o]
  · cases hr

theorem tailHead_stores {env : Env} (X : LinkPub) (lay : WsLay) (lin : Params.LinShape)
    (s s' : First.S) (hb : Stores env s.st)
    (hr : First.Close.tailHead X lay lin s = .ok s') :
    Stores env s'.st ∧ s'.check.frame.rows = s.live.frame.rows :=
  clearWith_stores X First.Close.countsHead First.Close.leftHead _
    (pendingRowO_keepsSamples lay lin) s s' hb hr

end FlashVerify.Lane.Prox.K12ReplayClear
