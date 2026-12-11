import FlashVerify.Lane.Prox.K12ReplayFirstSwitch
import FlashVerify.Lane.Prox.K12ReplayClear

/-! Composition from entry through 25 guarded closings, the finish switch, and K12.
The stored chain's `LinkProducers` coverage and its identification with the supplied
`LinkPlan` list remain explicit Prox obligations; neither is proved by these theorems. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayHandoff

open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open K12ReplayFull K12ReplayStore K12ReplayPath K12ReplayEntry K12ReplayChain
open K12ReplayFirstSwitch

/-- No entry store, next-input equality or per-closing ExactRows is a premise.
Coverage for the intervening seated producers remains explicit. -/
theorem handoff_replay {env : Env} (ft : Nat) (ps : List LinkPlan) (h25 : ps.length = 25)
    (hp : ∀ p ∈ ps, LinkProducers env ft p)
    (P : First.Par) (codes : Codes) (shape : Params.ReqShape) (layout : Params.ReqLayout)
    (T V : Nat) (req : Array UInt32) (s0 s25 sfin : First.S)
    (hstart : First.S.startReqP P codes shape layout T V req = some s0)
    (rs rs' : List Fmt.RoundView) (cols cols' : List OpenedColumn)
    (hrun : foldBlocks ft (ps.flatMap LinkPlan.blocks) s0 rs cols = .ok (s25, rs', cols'))
    (p : First.K2.P2) (hplace : p.stands = .finish)
    (swrs : List Fmt.RoundView) (swcols : List (List (Nat × List UInt64)))
    (hsw : (First.K2.finishPlace p : Block First.S ProofFile.Cl).decide s25 swrs swcols = .ok sfin) :
    ∃ (cuts : List Cut) (outs : List SingleRows) (last : Cut),
      cuts.length = 25 ∧ FullReplay env cuts outs ∧
      ReplayAt env last.1 last.2.1 last.2.2 s25.check.frame.rows ∧ Stores env sfin.st := by
  obtain ⟨cuts, outs, last, hlen, hlog, hb, hc⟩ := twentyFive_replay ft ps h25 hp s0 s25
    rs rs' cols cols' (startReqP_boundary env P codes shape layout T V req s0 hstart) hrun
  exact ⟨cuts, outs, last, hlen, hlog, hc,
    finishPlace_stores p s25 sfin swrs swcols hplace hb last hc hsw⟩

/-- Extend any such extracted prefix through all actual guarded K12 stages,
including the terminal theta batch. The history list remains in execution order. -/
theorem guarded_replay_after_handoff {env : Env} {Cl : Type}
    (prehistory : List Cut) (old : List SingleRows) (h25 : prehistory.length = 25)
    (hprefix : FullReplay env prehistory old) (sfin : First.S) (hb : Stores env sfin.st)
    (p : P12) (t t' : T12) (ht : t.st = sfin.st)
    (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hr : (proximityTestKind guardedProximityTestParts p : Block T12 Cl).decide
      t rs cols = .ok t') :
    ∃ (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage) (cuts : List Cut)
      (outs : List SingleRows) (last : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound),
      p.nums.stages = first :: rest ∧ cuts.length = 25 + rest.length ∧
      FullReplay env cuts outs ∧ TerminalReplay env p rest.length last cut t' := by
  have hb' : Stores env t.st := by rw [ht]; exact hb
  obtain ⟨first, rest, cuts, outs, last, cut, hstages, hlen, hlog, hterminal⟩ :=
    guarded_replay p t t' rs cols hb' hr
  refine ⟨first, rest, prehistory ++ cuts, old ++ outs, last, cut, hstages, ?_,
    FullReplay.append hprefix hlog, hterminal⟩
  rw [List.length_append, h25, hlen]

end FlashVerify.Lane.Prox.K12ReplayHandoff
