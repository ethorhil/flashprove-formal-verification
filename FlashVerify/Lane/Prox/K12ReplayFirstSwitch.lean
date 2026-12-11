import FlashVerify.Lane.Prox.K12ReplayEntry
import Johnson.Top.H0.Tw.K2C.Finish

/-! Outer first-chain K2 wrappers, including the switch immediately before K12. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayFirstSwitch

open OnBytes OnBytes.Model VerifiableInference.Desc
open K12ReplayFull K12ReplayStore K12ReplayPath K12ReplayProducers K12ReplayK2 K12ReplayEntry

theorem newGroupG_stores {env : Env} (S S' : Statement) (code maskCode g : Nat)
    (hb : Stores env S) (hr : Tw.K2.newGroupG S code maskCode = .ok (S', g)) :
    Stores env S' := by
  unfold Tw.K2.newGroupG at hr
  split at hr
  · cases hr
    obtain ⟨gs, ss, hb, hs⟩ := hb
    exact ⟨gs, ss, bindings_newGroupP hb code maskCode g (by assumption), hs⟩
  · cases hr

theorem firstFront_stores {env : Env} (S : Statement) (f : ReqFrame) (x : Tw.K2.Front)
    (hb : Stores env S) (hr : Tw.K2.firstFront S f = .ok x) :
    Stores env x.st ∧ x.f.rows = f.rows := by
  unfold Tw.K2.firstFront at hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  split at hr
  · cases hn : Tw.K2.newGroupG S f.shape.code f.shape.maskCode with
    | error e => rw [hn] at hr; cases hr
    | ok pair =>
      rw [hn] at hr
      cases hr
      exact ⟨newGroupG_stores S _ _ _ _ hb hn, rfl⟩
  · cases hr
  · cases hr

theorem finishFront_stores {env : Env} (S : Statement) (f : ReqFrame) (x : Tw.K2.Front)
    (hb : Stores env S) (hr : Tw.K2.finishFront S f = .ok x) :
    Stores env x.st ∧ x.f.rows = f.rows := by
  unfold Tw.K2.finishFront at hr
  split at hr <;> try contradiction
  split at hr
  · cases hr
  · cases hn : Tw.K2.newGroupG S f.shape.code f.shape.maskCode with
    | error e => rw [hn] at hr; cases hr
    | ok pair =>
      rw [hn] at hr
      cases hr
      exact ⟨newGroupG_stores S _ _ _ _ hb hn, rfl⟩

theorem joinsOwnG_stores {env : Env} (g : Nat) (xs : List (Params.ReqMessage × Nat))
    (S S' : Statement) (hb : Stores env S)
    (hr : xs.foldlM (fun S y => Tw.K2.joinG S g y.2 (decide (0 < y.1.life))) S = .ok S') :
    Stores env S' := by
  induction xs generalizing S with
  | nil => cases hr; exact hb
  | cons x xs ih =>
    obtain ⟨S1, hj, hr⟩ := bind_ok hr
    obtain ⟨gs, ss, hb, hs⟩ := hb
    exact ih S1 ⟨gs, ss, bindings_joinG hb g x.2 _ hj, hs⟩ hr

theorem firstBehind_stores {env : Env} (S : Statement) (x : Tw.K2.Front) (sw : Switched)
    (plain : List E) (S' : Statement) (f' : ReqFrame) (ids : Array Nat)
    (hb : Stores env S) (hr : Tw.K2.firstBehind S x sw plain = .ok (S', f', ids)) :
    Stores env S' := by
  unfold Tw.K2.firstBehind at hr
  dsimp only at hr
  split at hr <;> try contradiction
  split at hr
  · cases hr
  · split at hr <;> try contradiction
    split at hr
    · cases hr
    · cases hr
      exact joinsOwnG_stores _ _ S _ hb (by assumption)

/-- No exact-row or sample-store premise at the whole later-link switch. -/
theorem firstEW_stores {env : Env} (P : Tw.K2.Par9) (s : Tw.K2.S9)
    (rs : List Fmt.RoundView) (cols : List Tw.K2.Col) (out : Tw.K2.S9 × List Tw.K2.Col)
    (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 s.frame.rows)
    (hr : Tw.K2.firstEW Tw.K2.switchBehind P Tw.K2.sendByL8 s rs cols = .ok out) :
    Stores env out.1.st := by
  unfold Tw.K2.firstEW at hr
  split at hr
  · obtain ⟨x, hx, hr⟩ := bind_ok hr
    split at hr <;> try contradiction
    simp only [pure, Except.pure, bind_ok_eq] at hr
    obtain ⟨pair, hsw, hr⟩ := bind_ok hr
    rcases pair with ⟨sw, roots⟩
    dsimp only at hr
    obtain ⟨triple, hbehind, he⟩ := bind_ok hr
    rcases triple with ⟨S', f', ids⟩
    dsimp only at he
    cases he
    obtain ⟨hb', heq⟩ := firstFront_stores s.st s.frame x hb hx
    obtain ⟨gs, ss, hb', hs⟩ := hb'
    have hc' : ReplayAt env cut.1 cut.2.1 cut.2.2 x.f.rows := by rw [heq]; exact hc
    obtain ⟨gs', ss', hb'', hs'⟩ := k2_switchE_bindings P s x _ _ cols sw roots hb' hs
      cut.1 cut.2.1 cut.2.2 hc' hsw
    exact firstBehind_stores sw.st x sw.out s.plain S' f' ids ⟨gs', ss', hb'', hs'⟩ hbehind
  · cases hr

theorem chainFirstEW_stores {env : Env} (P : Tw.K2.Par9) (s : Tw.K2.S9C)
    (rs : List Fmt.RoundView) (cols : List Tw.K2.Col) (out : Tw.K2.S9C × List Tw.K2.Col)
    (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 s.check.frame.rows)
    (hr : Tw.K2.chainFirstEW Tw.K2.switchBehind P Tw.K2.sendByL8 s rs cols = .ok out) :
    Stores env out.1.st := by
  unfold Tw.K2.chainFirstEW at hr
  split at hr <;> try contradiction
  obtain ⟨pair, hf, he⟩ := bind_ok hr
  cases he
  exact firstEW_stores P _ rs cols pair hb cut hc hf

theorem switchAloneEW_stores {env : Env} (P : Tw.K2.Par9) (s : Tw.K2.S9S)
    (x : Tw.K2.Front) (rs : List Fmt.RoundView) (cols : List Tw.K2.Col)
    (out : Switched × Tw.K2.S9S × List Tw.K2.Col)
    (hb : Stores env x.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 x.f.rows)
    (hr : Tw.K2.switchAloneEW Tw.K2.switchBehind P Tw.K2.sendByL8 s x rs cols = .ok out) :
    Stores env out.2.1.st := by
  unfold Tw.K2.switchAloneEW at hr
  split at hr
  · obtain ⟨pair, hsw, he⟩ := bind_ok hr
    rcases pair with ⟨sw, roots⟩
    cases he
    obtain ⟨gs, ss, hb, hs⟩ := hb
    obtain ⟨gs', ss', hb', hs'⟩ := k2_switchE_bindings P _ x _ _ cols sw roots hb hs
      cut.1 cut.2.1 cut.2.2 hc hsw
    exact ⟨gs', ss', hb', hs'⟩
  · cases hr

theorem finishFrontQ_stores {env : Env} (s s' : First.S) (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 s.check.frame.rows)
    (hr : First.K2.finishFrontQ s = .ok s') :
    Stores env s'.st ∧ ∃ a : First.FinOwn, s'.here = .fin a ∧
      ReplayAt env cut.1 cut.2.1 cut.2.2 a.fr.rows := by
  unfold First.K2.finishFrontQ at hr
  split at hr <;> try contradiction
  split at hr <;> try contradiction
  split at hr
  · rename_i G x hG hx
    obtain ⟨s1, _, hr⟩ := bind_ok hr
    split at hr
    · cases hr
      obtain ⟨hb', heq⟩ := finishFront_stores s.st s.check.frame x hb hx
      exact ⟨hb', _, rfl, by rw [heq]; exact hc⟩
    · cases hr
  · cases hr
  · cases hr

/-- The finish branch's complete outer K2 decision, including all column/group guards. -/
theorem finish_decide_stores {env : Env} (p : First.K2.P2) (s s' : First.S)
    (a : First.FinOwn) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hplace : p.stands = .finish) (ha : s.here = .fin a)
    (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 a.fr.rows)
    (hr : First.K2.decideWith Tw.K2.sendByL8 p s rs cols = .ok s') : Stores env s'.st := by
  unfold First.K2.decideWith at hr
  dsimp only at hr
  split at hr <;> try contradiction
  rw [hplace, ha] at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨G, _, hr⟩ := bind_ok hr
  obtain ⟨out, hsw, hr⟩ := bind_ok hr
  obtain ⟨_, _, he⟩ := bind_ok hr
  cases he
  exact switchAloneEW_stores (First.K2.par9 p) _ _ rs _ out hb cut hc hsw

theorem link_decide_stores {env : Env} (p : First.K2.P2) (s s' : First.S)
    (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hplace : p.stands = .link) (ha : s.here = .between)
    (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 s.check.frame.rows)
    (hr : First.K2.decideWith Tw.K2.sendByL8 p s rs cols = .ok s') : Stores env s'.st := by
  unfold First.K2.decideWith at hr
  dsimp only at hr
  split at hr <;> try contradiction
  rw [hplace, ha] at hr
  obtain ⟨out, hsw, hr⟩ := bind_ok hr
  iterate 2 obtain ⟨_, _, hr⟩ := bind_ok hr
  cases hr
  exact chainFirstEW_stores (First.K2.par9 p) _ rs _ out hb cut hc hsw

theorem head_decide_stores {env : Env} (p : First.K2.P2) (s s' : First.S)
    (a : First.HeadOwn) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hplace : p.stands = .head) (ha : s.here = .head a)
    (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 a.fr.rows)
    (hr : First.K2.decideWith Tw.K2.sendByL8 p s rs cols = .ok s') : Stores env s'.st := by
  unfold First.K2.decideWith at hr
  dsimp only at hr
  split at hr <;> try contradiction
  rw [hplace, ha] at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨out, hsw, hr⟩ := bind_ok hr
  obtain ⟨_, _, he⟩ := bind_ok hr
  cases he
  unfold Tw.K2.headSwitchEW at hsw
  split at hsw
  · cases hsw
  · exact switchAloneEW_stores (First.K2.par9 p) _ _ rs _ out hb cut hc hsw

theorem finishBehindQ_st (s s' : First.S) (hr : First.K2.finishBehindQ s = .ok s') :
    s'.st = s.st := by
  unfold First.K2.finishBehindQ at hr
  split at hr
  · obtain ⟨_, _, he⟩ := map_ok hr
    cases he; rfl
  · cases hr

/-- The K2→K12 hand-off switch in its whole actual seated form, from the last K10 witness. -/
theorem finishPlace_stores {env : Env} {Cl : Type} (p : First.K2.P2) (s s' : First.S)
    (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hplace : p.stands = .finish) (hb : Stores env s.st) (cut : Cut)
    (hc : ReplayAt env cut.1 cut.2.1 cut.2.2 s.check.frame.rows)
    (hr : (First.K2.finishPlace p : Block First.S Cl).decide s rs cols = .ok s') :
    Stores env s'.st := by
  obtain ⟨switched, hsw, hback⟩ := bind_ok hr
  obtain ⟨front, hfront, hsw⟩ := bind_ok hsw
  obtain ⟨hb', a, ha, hc'⟩ := finishFrontQ_stores s front hb cut hc hfront
  have hb'' := finish_decide_stores p front switched a _ _ hplace ha hb' cut hc' hsw
  rw [finishBehindQ_st switched s' hback]
  exact hb''

end FlashVerify.Lane.Prox.K12ReplayFirstSwitch
