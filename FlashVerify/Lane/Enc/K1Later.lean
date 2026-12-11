import FlashVerify.Lane.Enc.K1Plain
import Johnson.Desc.K1.AtS

/-!
# K1-3: variant B, the later moment (`K1.laterOwn`, `K1.commitOwn`, `K1.commitAtS`)

Spec ⇒ decide. The send gadget's spec at `own := true` (as in K1-2) plus the walk/frame tests before
(a moment is due, the frame awaits a later moment) and `joinOwnP` + `L3.commitStep`'s front and
behind tests after give a yes of `laterOwn`, `commitOwn` and the seat `commitAtS` (proof places
(1,some p,4/5/6/7)). The frame tests, the joining and the commit's front/behind are hypotheses
(state side), as is "nothing owed". `laterOwn_of_circuit` (K1-1e) starts from `Send.circuit`'s
constraints (`Send.Holds`) instead of the spec, through `Send.spec_of_holds`.
-/

namespace FlashVerify.Lane.Enc.K1Later
open OnBytes OnBytes.Model Desc.Plain
open VerifiableInference.Desc (Block)
open VerifiableInference.Desc.K1 (planOkOwn decideSend laterOwn commitOwn Owing)
open VerifiableInference.Desc.First.Send (joinOwnP)
open FlashVerify.Lane.Enc.Send (Spec)

/-- **`laterOwn`, from the spec** plus the frame tests and the joining. -/
theorem laterOwn_of_spec (P : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d d' : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (sd an : List E) (need : Nat) (Lk : _)
    (y : ReqFrame × DState Unit)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : d.st.codes = P.codes)
    (hs : Spec groundG P.gp true d P.sent r₁ r₂ (ids, sd, an, need, d'))
    (hdue : (c.inLink && decide (c.moments < c.momentsDue)) = true)
    (hLk : c.frame.shape.link[c.frame.link]? = some Lk)
    (hnext : (c.frame.next == ReqNext.laterOrClose && decide (c.frame.moment < reqMoments Lk)) = true)
    (hjoin : joinOwnP groundG P.gp d' { c.frame with moment := c.frame.moment + 1 }
      (c.frame.atMoment c.frame.moment) ids = some y) :
    laterOwn P none c d [r₁, r₂] =
      .ok ({ c with frame := y.1, sent := ids, moments := c.moments + 1 }, y.2) := by
  have h := FlashVerify.Lane.Enc.K1Plain.decide_of_spec P d d' r₁ r₂ ids sd an need hB hl hc hs
  simp only [laterOwn, hdue, hLk, hnext, h, hjoin, Bool.not_true]
  rfl

variable {Cl : Type}

/-- **`commitOwn`'s decide, from the spec** plus the place/notice test, the frame tests, the
joining and `commitStep`'s front and behind. -/
theorem commitOwn_of_spec (P : VerifiableInference.Desc.K1.Par) (link moment : Nat) (ts : List Nat)
    (s : L3.St (DState Unit)) (d' : DState Unit) (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (sd an : List E) (need : Nat) (Lk : _) (y : ReqFrame × DState Unit) (LF : LinkCtx × Fork)
    (gs : List (List (Nat × List UInt64)))
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.w.st.codes = P.codes)
    (hs : Spec groundG P.gp true s.w P.sent r₁ r₂ (ids, sd, an, need, d'))
    (hplace : (s.L.check.frame.link == link && s.L.check.frame.moment == moment &&
      ReqFrame.notices (s.L.check.frame.atMoment s.L.check.frame.moment) == P.sent) = true)
    (hfront : L3.commitFront s.L = .ok ())
    (hdue : (s.L.check.inLink && decide (s.L.check.moments < s.L.check.momentsDue)) = true)
    (hLk : s.L.check.frame.shape.link[s.L.check.frame.link]? = some Lk)
    (hnext : (s.L.check.frame.next == ReqNext.laterOrClose &&
      decide (s.L.check.frame.moment < reqMoments Lk)) = true)
    (hjoin : joinOwnP groundG P.gp d' { s.L.check.frame with moment := s.L.check.frame.moment + 1 }
      (s.L.check.frame.atMoment s.L.check.frame.moment) ids = some y)
    (hbehind : L3.commitBehind s.L
      { s.L.check with frame := y.1, sent := ids, moments := s.L.check.moments + 1 } s.F ts =
        .ok LF) :
    (commitOwn (Cl := Cl) P link moment (some ts)).decide { owed := none, held := s } [r₁, r₂] gs =
      .ok { owed := none, held := { s with L := LF.1, F := LF.2, w := y.2 } } := by
  have h := laterOwn_of_spec P s.L.check s.w d' r₁ r₂ ids sd an need Lk y hB hl hc hs hdue hLk
    hnext hjoin
  simp only [commitOwn, hplace, if_true, L3.commitStep, hfront, h]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hbehind]
  rfl

/-- **The seat `commitAtS`** (proof places (1,some p,4/5/6/7)), from the spec. -/
theorem commitAtS_of_spec (P : VerifiableInference.Desc.K1.Par) (link moment : Nat) (ts : List Nat)
    (s : VerifiableInference.Desc.First.S) (L : LinkCtx) (F : Fork) (tl : HTailF2)
    (d' : DState Unit) (r₁ r₂ : Fmt.RoundView) (ids : Array Nat)
    (sd an : List E) (need : Nat) (Lk : _) (y : ReqFrame × DState Unit) (LF : LinkCtx × Fork)
    (gs : List (List (Nat × List UInt64)))
    (hL : s.link? = some L) (hF : s.fork? = some F) (htl : s.tl? = some tl)
    (howed : VerifiableInference.Desc.K1.owedOf s = none)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : s.st.codes = P.codes)
    (hs : Spec groundG P.gp true (VerifiableInference.Desc.K1.stateOf s ()) P.sent r₁ r₂
      (ids, sd, an, need, d'))
    (hplace : (L.check.frame.link == link && L.check.frame.moment == moment &&
      ReqFrame.notices (L.check.frame.atMoment L.check.frame.moment) == P.sent) = true)
    (hfront : L3.commitFront L = .ok ())
    (hdue : (L.check.inLink && decide (L.check.moments < L.check.momentsDue)) = true)
    (hLk : L.check.frame.shape.link[L.check.frame.link]? = some Lk)
    (hnext : (L.check.frame.next == ReqNext.laterOrClose &&
      decide (L.check.frame.moment < reqMoments Lk)) = true)
    (hjoin : joinOwnP groundG P.gp d' { L.check.frame with moment := L.check.frame.moment + 1 }
      (L.check.frame.atMoment L.check.frame.moment) ids = some y)
    (hbehind : L3.commitBehind L
      { L.check with frame := y.1, sent := ids, moments := L.check.moments + 1 } F ts = .ok LF) :
    (VerifiableInference.Desc.K1.commitAtS (Cl := Cl) P link moment (some ts)).decide s [r₁, r₂] gs =
      .ok (((VerifiableInference.Desc.K1.laid s y.2).putLink LF.1).putFork LF.2) := by
  have h := commitOwn_of_spec (Cl := Cl) P link moment ts
    { L := L, F := F, tl := tl, w := VerifiableInference.Desc.K1.stateOf s () } d' r₁ r₂ ids sd an
    need Lk y LF gs hB hl hc hs hplace hfront hdue hLk hnext hjoin hbehind
  simp only [VerifiableInference.Desc.K1.commitAtS, hL, hF, htl, howed, h]
  rfl

/-- **Circuit ⇒ `laterOwn`** (K1-1e). `Send.circuit`'s constraints on cells that read the views, at
the plan, give the state after the sending `d'` (its `roots` the `roots'` cell); with the frame
tests and the joining at `d'`, `laterOwn` says yes. -/
theorem laterOwn_of_circuit (P : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (Lk : _) (Pl : Send.SendPlan) (hown : Pl.own = true)
    (x : Send.Cells Pl) (hcirc : Send.Holds Pl x) (pl : Send.PlanSend Pl P.gp d P.sent)
    (ht : Send.Tie Pl x d r₁ r₂)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true) (hc : d.st.codes = P.codes)
    (hdue : (c.inLink && decide (c.moments < c.momentsDue)) = true)
    (hLk : c.frame.shape.link[c.frame.link]? = some Lk)
    (hnext : (c.frame.next == ReqNext.laterOrClose && decide (c.frame.moment < reqMoments Lk)) = true) :
    ∃ d' : DState Unit, d'.roots = x.roots.r'.val ∧ ∀ y : ReqFrame × DState Unit,
      joinOwnP groundG P.gp d' { c.frame with moment := c.frame.moment + 1 }
        (c.frame.atMoment c.frame.moment) pl.ids = some y →
      laterOwn P none c d [r₁, r₂] =
        .ok ({ c with frame := y.1, sent := pl.ids, moments := c.moments + 1 }, y.2) := by
  obtain ⟨d', ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp d P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d', hr, fun y hjoin => laterOwn_of_spec P c d d' r₁ r₂ pl.ids _ _ _ Lk y hB hl hc hs hdue
    hLk hnext hjoin⟩

end FlashVerify.Lane.Enc.K1Later
