import Johnson.IMR.FrameSeat
import Johnson.Desc.ProofFile.Lots.H1
import Johnson.Top.H0.Walk.FrameLot
import FlashVerify.Lane.Head.K7FromFront

/-!
# The head link's «opened» frame, joined behind «H:1»

`ProofFile.chainBy` (Frames1.lean) joins, behind the base block `b` whose name is the role's `m`,
the frame block of role `.behind l m`:
`b.andThen b.name (x.2.guarded road.same fun _ => false)`, where (upstream `IM.behind_block`,
IMR/FrameSeat.lean) `x.2 = ProofFile.guardMark (IM.openedOf f).retype` for link `l`'s frame `f`.
At the head link `f = headFrame …` (`framesOf`, FrameLot.lean), whose `opened` is the identity
and whose `plan` is `planFlag X 2`.

* `opened_decide`: given `same` reflexive and `f.opened` the identity, the joined block decides as
  the base block on its own rounds' views, then refuses only at a mark of failure.
* `opened_ok`: the joined block's yes is exactly the base block's yes with no mark behind it.
* `opened_ok_own`: the same with the views cut to the base block's own (the joined block's rounds
  and openings are the base block's).
* `opened_rounds`, `opened_openings`, `opened_claims`, `opened_after`, `opened_place`,
  `opened_planOk`: the joined block carries the base block's rounds, openings, runs and place; its
  test on the plan is the base's and the frame's `plan`.
* `sameReply_refl`: `ProofFile.sameReply` is reflexive (the reply's `BEq` is reflexive).
* `head_opened`, `head_plan`: the head frame's `opened` is the identity, its `plan` is
  `planFlag X 2` (definitional).
* `h1_decide`: «H:1» (`ProofFile.h1Own`'s block) decides as `headFrontQ`, its reply guard, then
  the K7 core at the front's exit record (front roundless: the K7 core gets all the views).
* `h1_opened_ok`: behind a yes of the joined «H:1» block, the front keeps the reply, its exit record `s'` is K7's entry
  record (`KeptFromFront s' s'`, i.e. `kept_refl`), the K7 core accepts at `s'` with the joined
  block's output, and that output carries no mark.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Head.HeadOpened

open VerifiableInference.Desc (Block roundlessBlock seatSame)
open VerifiableInference.Desc.First (S)
open Johnson.Desc.First.Walk.Seat (LinkFrame headFrame)
open VerifiableInference.Desc.First.K2 (headFrontQ)

/-- The joined block as `chainBy` builds it behind `b` for the frame `f`. -/
abbrev joined (same : S → S → Bool) (b : Block S ProofFile.Cl) (f : LinkFrame) : Block S ProofFile.Cl :=
  b.andThen b.name ((ProofFile.guardMark ((IM.openedOf f).retype : Block S ProofFile.Cl)).guarded same
    fun _ => false)

/-- The mark test that `guardMark` puts behind a decision. -/
def markOk (t : S) : Except String S :=
  match t.failed with
  | none => .ok t
  | some m => .error ("marked: " ++ m)

theorem sameReply_refl (t : S) : ProofFile.sameReply t t = true := by
  unfold ProofFile.sameReply
  exact beq_self_eq_true _

theorem head_opened (X l first W) : (headFrame X l first W).opened = fun s => .ok s := rfl

theorem head_plan (X l first W) :
    (headFrame X l first W).plan = Johnson.Desc.First.Walk.planFlag X 2 := rfl

section Joined

variable {same : S → S → Bool} {b : Block S ProofFile.Cl} {f : LinkFrame}

/-- **The joined block's decision**: the base block's on its own views, then the mark test. -/
theorem opened_decide (hrefl : ∀ t, same t t = true) (hop : f.opened = fun s => .ok s)
    (s : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))) :
    (joined same b f).decide s rs gs =
      (b.decide s (rs.take b.rounds.length) (gs.take b.openings)).bind markOk := by
  simp only [joined, Block.andThen, Block.guarded, ProofFile.guardMark, Block.retype, IM.openedOf,
    roundlessBlock, hop]
  cases b.decide s (rs.take b.rounds.length) (gs.take b.openings) with
  | error e => rfl
  | ok t =>
    unfold markOk
    cases hf : t.failed <;> simp [Except.bind, hf, seatSame, hrefl]

/-- **The joined block's yes is the base block's yes with no mark behind it.** -/
theorem opened_ok (hrefl : ∀ t, same t t = true) (hop : f.opened = fun s => .ok s)
    (s t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64))) :
    (joined same b f).decide s rs gs = .ok t ↔
      b.decide s (rs.take b.rounds.length) (gs.take b.openings) = .ok t ∧ t.failed = none := by
  rw [opened_decide hrefl hop]
  cases h : b.decide s (rs.take b.rounds.length) (gs.take b.openings) with
  | error e => simp [Except.bind]
  | ok u =>
    simp only [Except.bind, markOk]
    cases hf : u.failed with
    | none =>
      constructor
      · intro e; cases e; exact ⟨rfl, hf⟩
      · rintro ⟨e, -⟩; cases e; rfl
    | some m =>
      constructor
      · intro e; cases e
      · rintro ⟨e, h2⟩; cases e; rw [hf] at h2; cases h2

/-- The same, with the views cut to the base block's own. -/
theorem opened_ok_own (hrefl : ∀ t, same t t = true) (hop : f.opened = fun s => .ok s)
    (s t : S) (rs : List Fmt.RoundView) (gs : List (List (ℕ × List UInt64)))
    (hr : rs.length ≤ b.rounds.length) (hg : gs.length ≤ b.openings) :
    (joined same b f).decide s rs gs = .ok t ↔ b.decide s rs gs = .ok t ∧ t.failed = none := by
  rw [opened_ok hrefl hop, List.take_of_length_le hr, List.take_of_length_le hg]

theorem opened_rounds : (joined same b f).rounds = b.rounds := by
  simp [joined, Block.andThen, Block.guarded, ProofFile.guardMark, Block.retype, IM.openedOf,
    roundlessBlock]

theorem opened_openings : (joined same b f).openings = b.openings := by
  unfold Block.openings; rw [opened_rounds]

theorem opened_claims : (joined same b f).claims = b.claims := by
  simp [joined, Block.andThen, Block.guarded, ProofFile.guardMark, Block.retype, IM.openedOf,
    roundlessBlock]

theorem opened_after : (joined same b f).after = b.after := by
  simp [joined, Block.andThen, Block.guarded, ProofFile.guardMark, Block.retype, IM.openedOf,
    roundlessBlock]

theorem opened_place : (joined same b f).place = b.place := rfl

theorem opened_planOk : (joined same b f).planOk = (b.planOk && f.plan) := by
  simp [joined, Block.andThen, Block.guarded, ProofFile.guardMark, Block.retype, IM.openedOf,
    roundlessBlock]

end Joined

section H1

/-- «H:1»'s decision: `headFrontQ`, its guard (the reply is kept), then the K7 core at the front's
exit record with all views (the front has no rounds). -/
theorem h1_decide (G : ProofFile.Ground) (s : S) (rs : List Fmt.RoundView)
    (gs : List (List (ℕ × List UInt64))) :
    ∀ b ∈ ProofFile.h1Own G, b.decide s rs gs =
      ((headFrontQ G.W.H.tl s).bind (seatSame ProofFile.sameReply s)).bind
        fun s' => (P4.k7Core G).decide s' rs gs := by
  intro b hb
  unfold ProofFile.h1Own at hb
  obtain rfl := List.mem_singleton.1 hb
  rfl

/-- **Behind a yes of the joined «H:1» block**: the front accepts at `s` with exit record `s'`,
K7's entry record is `s'` itself (`KeptFromFront s' s'`), the K7 core accepts there with the
joined block's output on the joined block's own views, and that output carries no mark. The seated
block is the lot's block carried over (`retype`, as in upstream `IM.k7_sits`). -/
theorem h1_opened_ok (G : ProofFile.Ground) {f : LinkFrame} (hop : f.opened = fun s => .ok s)
    {b : Block S Unit} (hb : b ∈ ProofFile.h1Own G) {s t : S} {rs : List Fmt.RoundView}
    {gs : List (List (ℕ × List UInt64))}
    (h : (joined ProofFile.sameReply (b.retype : Block S ProofFile.Cl) f).decide s rs gs = .ok t) :
    ∃ s', headFrontQ G.W.H.tl s = .ok s' ∧ ProofFile.sameReply s s' = true ∧
      K7FromFront.KeptFromFront s' s' ∧
      (P4.k7Core G).decide s' (rs.take b.rounds.length) (gs.take b.openings) = .ok t ∧
      t.failed = none := by
  obtain ⟨h1, h2⟩ := (opened_ok sameReply_refl hop s t rs gs).1 h
  change b.decide s (rs.take b.rounds.length) (gs.take b.openings) = .ok t at h1
  rw [h1_decide G s _ _ b hb] at h1
  cases e : headFrontQ G.W.H.tl s with
  | error x => rw [e] at h1; cases h1
  | ok s' =>
    rw [e] at h1
    cases hr : ProofFile.sameReply s s'
    · simp [Except.bind, seatSame, hr] at h1
    · simp only [Except.bind, seatSame, hr, if_true] at h1
      exact ⟨s', rfl, hr, K7FromFront.kept_refl s', h1, h2⟩

end H1

end FlashVerify.Lane.Head.HeadOpened

