import FlashVerify.Contract.QFrame
import FlashVerify.Front.BndSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The front chunk's spec at the run frame `qB` (Front run stack (3), rulings 140, 235)

`front_exported` needs a `JoinB.FrontE (QFrameData.qB D) Fs 1`: a chunk whose acceptance gives
`FrontSpec (qB D) Fs 1 c`, i.e. a start state `s₀` (`D.Init c.pub s₀`), one step of `Q` at position
`0` to `s₁`, and `Bnd (qB D) Fs 1 c.pub c.digOut s₁` (key chain 1's START cut, `Fs.Inv 1`, `Keep`).

With `St = qSteps y C PT PL PB` (the concrete boundary steps, `Front/BndSteps.lean`), `Q`'s step at
position `0` is `stepFront PT` (`bndAt_front`). This file proves the reduction, at the transfer
layer only:

* `segment_front`: `stepFront PT wf s₀ = some s₁` gives `Q.Segment 0 1 s₀ s₁` (any other witness
  fields are filled from `inhB`, they are never read at position `0`).
* `bnd_one_iff`: `Bnd (qB D) Fs 1 pub d s ↔ D.cT .one 0 pub d s ∧ Fs.Inv 1 s ∧ D.Keep s`.
* `frontSpec_of_step`: the five facts (start state, the step, key chain 1's start cut at the output
  digest, `Inv 1`, `Keep`) give `FrontSpec (qB D) Fs 1 c`.

What this does NOT do (named, owner this seat): the circuit that establishes those five facts from
cells (`Pilot/FrontQVm.lean` takes it as its check circuit and digest bridge), the concrete
`D.Init` (now `Front/InitRun.lean`, ruling 257) and `D.front`, ~~and `D.Keep`~~ (STRUCK, rulings 260/264:
the run-level `Keep` and the `Facts` family are owned by Composition (3), `keepOf` over the concrete
slots of `Front/QChains.lean`), and the instantiation obligations of `ArmTPub`'s function fields
(`frontOk`, `stmtT₁`, …; `BndSteps.lean` §ArmTPub).
-/

namespace FlashVerify.Front.RunSt.FrontQ

open FlashVerify.Contract
open FlashVerify.Contract.Join (DigPred)
open FlashVerify.Contract.JoinB (BFrame Facts Bnd FrontSpec)
open FlashVerify.Front.RunSt.Bnd

noncomputable section

variable {nP nO : ℕ} {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type} {y : Layout} {C : QChains}
  {PT : ArmTPub WF WS₁ WJ WS₂ WTl} {PL : ArmLbPub WLb} {PB : ArmBPub W₁ W₂ WJB}
  {inhB : ∀ _ : ℕ, Nonempty (BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)}

/-- A full boundary witness whose `front` field is `wf` (the other fields from `inhB`; never read
at position `0`). -/
def wOfFront (inhB : ∀ _ : ℕ, Nonempty (BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)) (wf : FrontW WF) :
    BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB :=
  { Classical.choice (inhB 0) with front := wf }

/-- **`Q`'s step at position `0` is `stepFront`.** -/
theorem q_step_zero (s : RunSt) (w : QWit (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) 0) :
    (Q y _ inhB (qSteps y C PT PL PB)).step 0 s w = stepFront PT w.2.front s := by
  rw [Q_step_bnd Layout.posAt_front (fun _ _ => rfl) s w]
  exact bndAt_front y PT PL PB s w.2

/-- **One front step is a segment `0 … 1` of `Q`.** -/
theorem segment_front (wf : FrontW WF) (s₀ s₁ : RunSt) (h : stepFront PT wf s₀ = some s₁) :
    (Q y _ inhB (qSteps y C PT PL PB)).Segment 0 1 s₀ s₁ := by
  refine ⟨fun _ => (⟨[], []⟩, wOfFront inhB wf), ?_⟩
  show ((Q y _ inhB (qSteps y C PT PL PB)).step 0 s₀ (⟨[], []⟩, wOfFront inhB wf)).bind
    (SeqSpec.runFrom _ _ 1 0) = some s₁
  rw [q_step_zero]
  show (stepFront PT wf s₀).bind _ = some s₁
  rw [h]
  rfl

variable (D : QFrameData nP nO y (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) inhB
  (qSteps y C PT PL PB))

/-- The run cut at index `1` is key chain 1's cut at local index `0`. -/
theorem qCut_one : D.qCut 1 = D.cT .one 0 := by
  rw [D.qCut_keyOne (k := 1) le_rfl (by unfold Layout.tc12; omega)]
  rfl

/-- **`Bnd 1` at the run frame**: key chain 1's start cut, the facts live at `1`, `Keep`. -/
theorem bnd_one_iff (Fs : Facts (Q y _ inhB (qSteps y C PT PL PB))) (pub : PubIn nP nO (F P))
    (d : Digest32 (F P)) (s : RunSt) :
    Bnd D.qB Fs 1 pub d s ↔ D.cT .one 0 pub d s ∧ Fs.Inv 1 s ∧ D.Keep s := by
  show D.qCut 1 pub d s ∧ Fs.Inv 1 s ∧ D.Keep s ↔ _
  rw [qCut_one]

/-- **The front chunk's spec from one front step.** A start state of the public input, the front
step to `s₁`, key chain 1's start cut of `s₁` at the output digest, the facts live at `1` and
`Keep` give `FrontSpec (qB D) Fs 1`. -/
theorem frontSpec_of_step (Fs : Facts (Q y _ inhB (qSteps y C PT PL PB)))
    (c : ChunkPub nP nO (F P)) (s₀ s₁ : RunSt) (wf : FrontW WF)
    (hI : D.Init c.pub s₀) (hs : stepFront PT wf s₀ = some s₁)
    (hcut : D.cT .one 0 c.pub c.digOut s₁) (hinv : Fs.Inv 1 s₁) (hk : D.Keep s₁) :
    FrontSpec D.qB Fs 1 c :=
  Or.inl ⟨s₀, s₁, hI, (bnd_one_iff D Fs c.pub c.digOut s₁).mpr ⟨hcut, hinv, hk⟩,
    segment_front wf s₀ s₁ hs⟩

/-- **The same, from one disjunction** (the shape a check circuit's bridge produces: the five facts,
or a collision; seat (2)'s form at 543fbab5). -/
theorem frontSpec_of_or (Fs : Facts (Q y _ inhB (qSteps y C PT PL PB)))
    (c : ChunkPub nP nO (F P))
    (h : (∃ (s₀ s₁ : RunSt) (wf : FrontW WF), D.Init c.pub s₀ ∧ stepFront PT wf s₀ = some s₁ ∧
        Bnd D.qB Fs 1 c.pub c.digOut s₁) ∨ Blake2bCollision) :
    FrontSpec D.qB Fs 1 c := by
  rcases h with ⟨s₀, s₁, wf, hI, hs, hB⟩ | hc
  · exact Or.inl ⟨s₀, s₁, hI, hB, segment_front wf s₀ s₁ hs⟩
  · exact Or.inr hc

end

end FlashVerify.Front.RunSt.FrontQ
