import FlashVerify.Lane.Prox.K12ReplayK2
import Johnson.Desc.K1.Law.SendP3
import Johnson.Desc.K1.Law.Around
import Johnson.Desc.First.Close.Law.LensAt

/-! Entry and the first chain's K1 producer. K1 uses its own row maker; the
upstream exact `sendP_of_decide` tie is needed before applying SEND provenance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayEntry

open OnBytes OnBytes.Model VerifiableInference.Desc
open K12ReplayFull K12ReplayStore K12ReplayPath K12ReplayProducers

def Stores (env : Env) (S : Statement) : Prop :=
  ∃ gs ss, StoreBindings env S gs ss ∧ Seeded ss

theorem firstRecord_stores (env : Env) (codes : Codes) (shape : Params.ReqShape)
    (layout : Params.ReqLayout) : Stores env (First.S.firstRecord codes shape layout).st :=
  ⟨fun _ => empty, fun _ => empty, bindings_empty env _ rfl rfl, fun _ => Or.inl rfl⟩

theorem startP_stores (env : Env) (P : First.Par) (codes : Codes)
    (shape : Params.ReqShape) (layout : Params.ReqLayout) (s : First.S)
    (hr : First.S.startP P codes shape layout = some s) : Stores env s.st := by
  unfold First.S.startP at hr
  split at hr
  · cases hr; exact firstRecord_stores env codes shape layout
  · cases hr

theorem startReqP_stores (env : Env) (P : First.Par) (codes : Codes)
    (shape : Params.ReqShape) (layout : Params.ReqLayout) (T V : Nat)
    (req : Array UInt32) (s : First.S)
    (hr : First.S.startReqP P codes shape layout T V req = some s) : Stores env s.st := by
  obtain ⟨s0, hstart, hr⟩ := Option.bind_eq_some_iff.mp hr
  split at hr
  · cases hr; exact startP_stores env P codes shape layout s0 hstart
  · cases hr

/-- K1's exact seed/form tie, including its own Tensor.eq and pad units. -/
theorem decideSend_stores {env : Env} {L : Type} (P : K1.Par) (owed : Option Nat)
    (d d' : _root_.Desc.Plain.DState L) (r1 r2 : Fmt.RoundView) (ids : Array Nat)
    (hb : Stores env d.st) (hp : K1.planOkOwn P = true)
    (hl : P.codes.lengthsOk = true) (hf : roundsFit (K1.rounds P) [r1, r2] = true)
    (hr : K1.decideSend P owed d [r1, r2] = .ok (ids, d')) : Stores env d'.st := by
  obtain ⟨gs, ss, hb, hs⟩ := hb
  obtain ⟨ss', hb', hs'⟩ := seeded_sendP P.gp true d P.sent r1 r2 _
    (K1.sendP_of_decide P owed d d' r1 r2 ids hp hl hf hr) hb hs
  exact ⟨gs, ss', hb', hs'⟩

theorem bindings_joinAll {env : Env} {L : Type} (p : _root_.Desc.Plain.GPar)
    (g : Nat) (xs : List (Params.ReqMessage × Nat))
    (d d' : _root_.Desc.Plain.DState L) {gs ss : Store}
    (hb : StoreBindings env d.st gs ss)
    (hr : First.Send.joinAll _root_.Desc.Plain.groundG p g xs d = some d') :
    StoreBindings env d'.st gs ss := by
  induction xs generalizing d with
  | nil => cases hr; exact hb
  | cons x xs ih =>
    obtain ⟨d1, hj, hr⟩ := Option.bind_eq_some_iff.mp hr
    exact ih d1 (bindings_joinP hb g x.2 _ hj) hr

theorem bindings_joinOwnP {env : Env} {L : Type} (p : _root_.Desc.Plain.GPar)
    (d d' : _root_.Desc.Plain.DState L) (f f' : ReqFrame)
    (sent : List Params.ReqMessage) (ids : Array Nat) {gs ss : Store}
    (hb : StoreBindings env d.st gs ss)
    (hr : First.Send.joinOwnP _root_.Desc.Plain.groundG p d f sent ids = some (f', d')) :
    StoreBindings env d'.st gs ss := by
  unfold First.Send.joinOwnP at hr
  split at hr
  · obtain ⟨d1, hj, he⟩ := Option.map_eq_some_iff.mp hr
    cases he
    exact bindings_joinAll p f.group _ d _ hb hj
  · cases hr

theorem firstOwn_stores {env : Env} (P : K1.Par) (owed : Option Nat)
    (c c' : ChainCheck) (d d' : _root_.Desc.Plain.DState Unit)
    (r1 r2 : Fmt.RoundView) (hb : Stores env d.st)
    (hp : K1.planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hf : roundsFit (K1.rounds P) [r1, r2] = true)
    (hr : K1.firstOwn P owed c d [r1, r2] = .ok (c', d')) : Stores env d'.st := by
  obtain ⟨g, d1, ids, d2, hg, hd, f1, own, mine, f2, hj⟩ :=
    K1.firstOwn_ok P owed c c' d d' _ hr
  obtain ⟨gs, ss, hb, hs⟩ := hb
  have hb1 := bindings_newGroupP hb _ _ g hg
  obtain ⟨gs2, ss2, hb2, hs2⟩ := decideSend_stores P owed d1 d2 r1 r2 ids
    ⟨gs, ss, hb1, hs⟩ hp hl hf hd
  exact ⟨gs2, ss2, bindings_joinOwnP P.gp d2 d' f1 f2 own mine hb2 hj, hs2⟩

/-- The actual link-zero opening supplies the first store invariant, not a live-row premise. -/
theorem firstSegmentOpening_stores {env : Env} {Cl : Type} (q : Params.First)
    (gp : _root_.Desc.Plain.GPar) (s s' : First.S) (r1 r2 : Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) (hb : Stores env s.st)
    (hp : K1.planOkOwn (K1.firstPar q gp) = true) (hl : q.codes.lengthsOk = true)
    (hf : roundsFit (K1.rounds (K1.firstPar q gp)) [r1, r2] = true)
    (hr : (K1.firstSegmentOpening q gp : Block First.S Cl).decide s [r1, r2] cols = .ok s') :
    Stores env s'.st := by
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨pair, hown, he⟩ := bind_ok hr
  rcases pair with ⟨c, d⟩
  cases he
  exact firstOwn_stores _ _ _ c _ d r1 r2 hb hp hl hf hown

theorem laterOwn_stores {env : Env} (P : K1.Par) (owed : Option Nat)
    (c c' : ChainCheck) (d d' : _root_.Desc.Plain.DState Unit)
    (r1 r2 : Fmt.RoundView) (hb : Stores env d.st)
    (hp : K1.planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hf : roundsFit (K1.rounds P) [r1, r2] = true)
    (hr : K1.laterOwn P owed c d [r1, r2] = .ok (c', d')) : Stores env d'.st := by
  obtain ⟨ids, d1, f', hd, hj, _⟩ := K1.laterOwn_ok P owed c c' d d' _ hr
  obtain ⟨gs, ss, hb, hs⟩ := decideSend_stores P owed d d1 r1 r2 ids hb hp hl hf hd
  exact ⟨gs, ss, bindings_joinOwnP P.gp d1 d' _ f' _ ids hb hj, hs⟩

theorem putLink_st (s : First.S) (L : LinkCtx) : (s.putLink L).st = s.st := by
  cases hs : s.here <;> simp [First.S.putLink, hs]
  split <;> rfl

theorem putFork_st (s : First.S) (F : Fork) : (s.putFork F).st = s.st := by
  cases hs : s.here <;> simp [First.S.putFork, hs]
  split <;> rfl

theorem commitAtS_stores {env : Env} {Cl : Type} (P : K1.Par)
    (link moment : Nat) (arrays : Option (List Nat)) (s s' : First.S)
    (r1 r2 : Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : Stores env s.st) (hp : K1.planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hf : roundsFit (K1.rounds P) [r1, r2] = true)
    (hr : (K1.commitAtS P link moment arrays : Block First.S Cl).decide
      s [r1, r2] cols = .ok s') : Stores env s'.st := by
  unfold K1.commitAtS at hr
  dsimp only at hr
  split at hr
  · obtain ⟨y, hy, he⟩ := map_ok hr
    obtain ⟨ids, d1, f', hd, hj⟩ := K1.commitOwn_ok P link moment arrays _ y _ cols hy
    obtain ⟨gs, ss, hb', hs⟩ := decideSend_stores P _ _ d1 r1 r2 ids hb hp hl hf hd
    have hb'' := bindings_joinOwnP P.gp d1 y.held.w _ f' _ ids hb' hj
    rw [← he, putFork_st, putLink_st]
    exact ⟨gs, ss, hb'', hs⟩
  · cases hr

/-- No live coefficients are introduced by the record-side lens around the door. -/
theorem oneEquation_stores {env : Env} {Cl : Type} (p : K9.Where)
    (s s' : First.S) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : Stores env s.st)
    (hr : (K9.oneEquation K9.atS p : Block First.S Cl).decide s rs cols = .ok s') :
    Stores env s'.st := by
  obtain ⟨part, hpart, hr⟩ := bind_ok hr
  obtain ⟨out, hdoor, he⟩ := bind_ok hr
  have hst : part.d.st = s.st := by
    have hp : K9.atS.get? s = some part := there_ok _ hpart
    obtain ⟨L, _, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨F, _, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨tl, _, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨used, _, hp⟩ := Option.bind_eq_some_iff.mp hp
    cases hp; rfl
  obtain ⟨gs, ss, hb, hs⟩ := hb
  have hb1 : StoreBindings env part.d.st gs ss := by rw [hst]; exact hb
  obtain ⟨q, hb2⟩ := door_bindings part.owed part.laid part.d out hb1 hdoor
  cases he
  change Stores env out.d.st
  exact ⟨_, ss, hb2, hs⟩

/-- The actual lifted K10 decision exposes a complete closing and its live-frame witness. -/
theorem closing_stores_replay {env : Env} {Cl : Type} (P : First.Close.Par)
    (s s' : First.S) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : Stores env s.st)
    (hr : (K9.closing P : Block First.S Cl).decide s rs cols = .ok s') :
    Stores env s'.st ∧ ∃ cut : Cut,
      ReplayAt env cut.1 cut.2.1 cut.2.2 s'.live.frame.rows := by
  obtain ⟨r, hc, he⟩ := map_ok hr
  obtain ⟨pair, hclose, he'⟩ := map_ok hc
  rcases pair with ⟨frame, S⟩
  cases he'
  obtain ⟨gs, ss, hb, hs⟩ := hb
  obtain ⟨h, b, f, gs', hp, hb'⟩ := closeFrame_replay hb _ _ frame _ _ hclose
  rw [← he]
  refine ⟨⟨gs', ss, hb', hs⟩, (h, b, f), ?_⟩
  have hframe := (First.Close.recOf_putRec s ⟨none, frame, S⟩).1
  change (K9.putRec s ⟨none, frame, S⟩).live.frame = frame at hframe
  rw [hframe]
  exact hp

end FlashVerify.Lane.Prox.K12ReplayEntry
