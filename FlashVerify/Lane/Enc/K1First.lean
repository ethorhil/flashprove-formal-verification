import FlashVerify.Lane.Enc.K1Plain
import Johnson.Desc.K1.First

/-!
# K1-4: variant C, the first segment's opening (`K1.firstOwn`, K1/First.lean:76,110)

Spec ⇒ decide. Proof place (1, some 0, 1). `firstOwn` runs its carried-record tests, opens the
segment's group (`newGroupP`), calls K1's `decideSend` at the record behind it, then cuts the new
numbers (own / fold mask / at-start) and joins the own ones (`joinOwnP`). Here the call is given by
the send gadget's spec at `own := true` (`K1Plain.decide_of_spec`); the other tests are hypotheses
named as `firstOwn` names them.

* `firstOwn_of_spec`: `firstOwn P none c d [r₁, r₂] = .ok (…)`.
* `firstSegmentOpening_of_spec`: the block at S (`atBetween`, `owedOf s = none`).
* `firstOwn_of_circuit` (K1-1e): the same from `Send.circuit`'s constraints (`Send.Holds`), through
  `Send.spec_of_holds`.
-/

namespace FlashVerify.Lane.Enc.K1First
open OnBytes OnBytes.Params OnBytes.Model Desc.Plain
open VerifiableInference.Desc.First.Send (joinOwnP)
open VerifiableInference.Desc.K1 (planOkOwn firstOwn)
open FlashVerify.Lane.Enc.Send (Spec)

/-- The notices the first segment's record announces (`firstOwn`'s `others`). -/
def othersOf (f : ReqFrame) : Array OracleNotice :=
  ReqFrame.notices (f.atMoment 0) ++ #[foldMaskNotice (f.foldShape f.link {})] ++
    f.shape.atStart.toArray

/-- The frame behind the sending, before the joining (`firstOwn`'s `f₁`). -/
def frame₁ (f : ReqFrame) (g mask : Nat) (ids : Array Nat) : ReqFrame :=
  { f with
      group := g, moment := 1, own := #[], plain := [], keptBefore := f.keptBefore,
      mask := some mask, atStart := (f.atStart ++ ids.extract ((f.atMoment 0).length + 1) ids.size) }

/-- **Spec ⇒ the first segment's decision.** -/
theorem firstOwn_of_spec (P : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (Lk : ReqLink) (Gr : ReqGroup) (g mask : Nat) (d₁ d₂ d₃ : DState Unit)
    (ids : Array Nat) (sd an : List E) (need : Nat) (f₂ : ReqFrame)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hlink : (!c.inLink && decide (c.link < c.links)) = true)
    (hnext : (c.frame.next == .first) = true) (h0 : (c.frame.link == 0) = true)
    (hL : c.frame.shape.link[c.frame.link]? = some Lk)
    (hG : c.frame.groups[c.frame.link]? = some Gr)
    (hothers : (othersOf c.frame == P.sent) = true)
    (hgrp : VerifiableInference.Desc.Ground.newGroupP d c.frame.shape.code c.frame.shape.maskCode =
      some (g, d₁))
    (hplain : (Lk.plain == 0) = true)
    (hc : d₁.st.codes = P.codes)
    (hs : Spec groundG P.gp true d₁ P.sent r₁ r₂ (ids, sd, an, need, d₂))
    (hsize : (ids.size == (othersOf c.frame).size) = true)
    (hmask : ids[(c.frame.atMoment 0).length]? = some mask)
    (hjoin : joinOwnP groundG P.gp d₂ (frame₁ c.frame g mask ids) (c.frame.atMoment 0)
      (ids.extract 0 (c.frame.atMoment 0).length) = some (f₂, d₃)) :
    firstOwn P none c d [r₁, r₂] =
      .ok ({ c with frame := { f₂ with next := .laterOrClose },
                    sent := ids.extract 0 (c.frame.atMoment 0).length, inLink := true,
                    moments := 1 }, d₃) := by
  have hd := FlashVerify.Lane.Enc.K1Plain.decide_of_spec P d₁ d₂ r₁ r₂ ids sd an need hB hl hc hs
  unfold othersOf at hothers hsize
  simp only [firstOwn, VerifiableInference.Desc.need, VerifiableInference.Desc.named, hlink, hnext,
    h0, hL, hG, hothers, hgrp, if_true, bind, Except.bind]
  simp only [hplain, if_true, hd, hsize, hmask, pure, Except.pure]
  unfold frame₁ at hjoin
  rw [hjoin]

variable {Cl : Type}

/-- **The first segment's opening at S** (proof (1, some 0, 1)), from the spec. -/
theorem firstSegmentOpening_of_spec (q : Params.First) (gp : GPar)
    (s : VerifiableInference.Desc.First.S) (gs : List (List (Nat × List UInt64)))
    (r₁ r₂ : Fmt.RoundView) (Lk : ReqLink) (Gr : ReqGroup) (g mask : Nat) (d₁ d₂ d₃ : DState Unit)
    (ids : Array Nat) (sd an : List E) (need : Nat) (f₂ : ReqFrame)
    (hB : planOkOwn (VerifiableInference.Desc.K1.firstPar q gp) = true)
    (hl : (VerifiableInference.Desc.K1.firstPar q gp).codes.lengthsOk = true)
    (hat : s.atBetween = true) (howed : VerifiableInference.Desc.K1.owedOf s = none)
    (hlink : (!s.check.inLink && decide (s.check.link < s.check.links)) = true)
    (hnext : (s.check.frame.next == .first) = true) (h0 : (s.check.frame.link == 0) = true)
    (hL : s.check.frame.shape.link[s.check.frame.link]? = some Lk)
    (hG : s.check.frame.groups[s.check.frame.link]? = some Gr)
    (hothers : (othersOf s.check.frame == (VerifiableInference.Desc.K1.firstPar q gp).sent) = true)
    (hgrp : VerifiableInference.Desc.Ground.newGroupP (VerifiableInference.Desc.K1.stateOf s ())
      s.check.frame.shape.code s.check.frame.shape.maskCode = some (g, d₁))
    (hplain : (Lk.plain == 0) = true)
    (hc : d₁.st.codes = (VerifiableInference.Desc.K1.firstPar q gp).codes)
    (hs : Spec groundG (VerifiableInference.Desc.K1.firstPar q gp).gp true d₁
      (VerifiableInference.Desc.K1.firstPar q gp).sent r₁ r₂ (ids, sd, an, need, d₂))
    (hsize : (ids.size == (othersOf s.check.frame).size) = true)
    (hmask : ids[(s.check.frame.atMoment 0).length]? = some mask)
    (hjoin : joinOwnP groundG (VerifiableInference.Desc.K1.firstPar q gp).gp d₂
      (frame₁ s.check.frame g mask ids) (s.check.frame.atMoment 0)
      (ids.extract 0 (s.check.frame.atMoment 0).length) = some (f₂, d₃)) :
    (VerifiableInference.Desc.K1.firstSegmentOpening (Cl := Cl) q gp).decide s [r₁, r₂] gs =
      .ok { VerifiableInference.Desc.K1.laid s d₃ with
        check := { s.check with
          frame := { f₂ with next := .laterOrClose },
          sent := ids.extract 0 (s.check.frame.atMoment 0).length, inLink := true, moments := 1 } } := by
  have h := firstOwn_of_spec _ s.check _ r₁ r₂ Lk Gr g mask d₁ d₂ d₃ ids sd an need f₂ hB hl hlink
    hnext h0 hL hG hothers hgrp hplain hc hs hsize hmask hjoin
  simp only [VerifiableInference.Desc.K1.firstSegmentOpening, VerifiableInference.Desc.need, hat,
    if_true, howed, h]
  rfl

/-- **Circuit ⇒ the first segment's decision** (K1-1e). `Send.circuit`'s constraints on cells that
read the views, at the plan, give the state after the sending `d₂` (its `roots` the `roots'` cell);
with the joining at `d₂`, `firstOwn` says yes. -/
theorem firstOwn_of_circuit (P : VerifiableInference.Desc.K1.Par) (c : ChainCheck) (d : DState Unit)
    (r₁ r₂ : Fmt.RoundView) (Lk : ReqLink) (Gr : ReqGroup) (g mask : Nat) (d₁ : DState Unit)
    (Pl : Send.SendPlan) (hown : Pl.own = true) (x : Send.Cells Pl) (hcirc : Send.Holds Pl x)
    (pl : Send.PlanSend Pl P.gp d₁ P.sent) (ht : Send.Tie Pl x d₁ r₁ r₂)
    (hB : planOkOwn P = true) (hl : P.codes.lengthsOk = true)
    (hlink : (!c.inLink && decide (c.link < c.links)) = true)
    (hnext : (c.frame.next == .first) = true) (h0 : (c.frame.link == 0) = true)
    (hL : c.frame.shape.link[c.frame.link]? = some Lk)
    (hG : c.frame.groups[c.frame.link]? = some Gr)
    (hothers : (othersOf c.frame == P.sent) = true)
    (hgrp : VerifiableInference.Desc.Ground.newGroupP d c.frame.shape.code c.frame.shape.maskCode =
      some (g, d₁))
    (hplain : (Lk.plain == 0) = true)
    (hc : d₁.st.codes = P.codes)
    (hsize : (pl.ids.size == (othersOf c.frame).size) = true)
    (hmask : pl.ids[(c.frame.atMoment 0).length]? = some mask) :
    ∃ d₂ : DState Unit, d₂.roots = x.roots.r'.val ∧ ∀ (f₂ : ReqFrame) (d₃ : DState Unit),
      joinOwnP groundG P.gp d₂ (frame₁ c.frame g mask pl.ids) (c.frame.atMoment 0)
        (pl.ids.extract 0 (c.frame.atMoment 0).length) = some (f₂, d₃) →
      firstOwn P none c d [r₁, r₂] =
        .ok ({ c with frame := { f₂ with next := .laterOrClose },
                      sent := pl.ids.extract 0 (c.frame.atMoment 0).length, inLink := true,
                      moments := 1 }, d₃) := by
  obtain ⟨d₂, ⟨hs⟩, hr⟩ := Send.spec_of_holds Pl x hcirc P.gp d₁ P.sent r₁ r₂ pl ht
  rw [hown] at hs
  exact ⟨d₂, hr, fun f₂ d₃ hjoin => firstOwn_of_spec P c d r₁ r₂ Lk Gr g mask d₁ d₂ d₃ pl.ids _ _ _
    f₂ hB hl hlink hnext h0 hL hG hothers hgrp hplain hc hs hsize hmask hjoin⟩

end FlashVerify.Lane.Enc.K1First
