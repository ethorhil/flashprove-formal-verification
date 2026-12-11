import FlashVerify.Compose.Laws
import Johnson.Desc.RunLaws
import Johnson.Top.H0.StepLaws.StepLaws
import Johnson.Desc.ProofFile.Lots.H1
import Johnson.Desc.ProofFile.LotCore
import Johnson.Top.H0.Walk.FrameLot

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The head link's "opened" frame, joined onto «H:1», changes nothing

Determination: `docs/lanes/head/opened-frame.md`. Upstream's first chain (`chainBy`,
`Johnson/Desc/ProofFile/Frames1.lean:161-175`) joins the frame block whose role is `.behind l m`
after the base block `b` with `b.name == m` at link `l`, as
`b.andThen b.name (x.guarded sameReply fun _ => false)`. At the head's link the frame's "opened"
block is `roundlessBlock "link l: opened" 1 (some l) 1 opened` with `planOk := plan`
(`ProofFile.frameBlocks`, `LotCore.lean:129-135`), and `headFrame`'s `opened` is the identity
(`Johnson/Top/H0/Walk/FrameLot.lean:75-78`). The base block at the head's first place is the one
member of `ProofFile.h1Own G` (`Lots/H1.lean:31-37`): the guarded quiet front `headFrontQ`, then
`P4.k7Core G = Reply.blockAt (G.built.size - 1) G.W.hS.V`.

* `sameReply_refl`: `sameReply t t = true`, from the actual instance: `out.reply : Option OnBytes.E`,
  `OnBytes.E` derives `DecidableEq`, so its `BEq` (and `Option`'s) is lawful. No hypothesis needed.
* `joined_decide`, `joined_decide_of_le` (item 1, decide level): an identity-decide block guarded by
  `sameReply` with `but := fun _ => false`, joined after any `b`, decides as `b` on `b`'s share of the
  rounds and groups (and as `b` outright when there are no more than that).
* `joined_step`, `joined_blockStep` (item 1, step level): with the joined block roundless, the joined
  block's `Block.step` succeeds with exactly `b`'s results, and `Contract.blockStep` is equal.
* `opened_blockStep`: the same for upstream's actual "opened" block at the head's frame.
* `h1_opened_blockStep` (item 2, the tie): the place «H:1» as the description builds it, with the
  opened frame joined, steps to `s''` iff the guarded front's decide (no round) gives some `s₇` and
  **the bare K7 block `Reply.blockAt (G.built.size - 1) G.W.hS.V`** steps from `s₇` to `s''` on the
  very same witness. So every `Contract.blockStep ft (Reply.blockAt link V)` statement of
  `Pilot/K7.lean` (`k7_step`), `Lane/Head/K7Tie.lean` (`k7_stepW`, `tie_step`) and
  `Lane/Head/K7Lens.lean` (`k7_sound_lens`) is about the place's K7 half, at the record the front
  leaves, with nothing joined behind it that could refuse or change the record. The record `s₇`
  is the front's exit itself (no frame stands between the two halves), which is
  `K7FromFront.kept_refl`.
* `h1_opened_head`: `h1_opened_blockStep` at the head's actual opened block.

**The name.** `h1Own`'s block is named `"H:1"` (a literal there). Whether the head frame's role is
`.behind l "H:1"` (i.e. whether the shape table's piece-1 name is that literal, so that `chainBy`
joins this frame here at all) is not read out of the shape table; the theorems quantify over the
joined name `n` and the frame block, so they hold whatever name is used, and say nothing about
whether the join happens.

**Not covered.**
* The front half: `(h1Front G).decide s [] []` is `headFrontQ G.W.H.tl s` under the reply guard
  (`h1Front_decide`); that it accepts is the front chunk's matter (`HeadFrontTie.front_sound`), not
  shown here.
* `planFlag X 2` (the head frame's `plan`) becomes a conjunct of the joined block's `planOk`
  (`Block.andThen`: `p.planOk && q.planOk`). `planOk` is a test on the plan, run at plan time;
  `Block.step` (hence `Contract.blockStep`) does not read it, so it does not enter any statement
  here. Whether the plan test passes on the stored plan is a class (c) fact for whoever owns the
  plan checks; it was not unfolded.
* Whether `framesOf` succeeds and supplies `headFrame` at the head's link (`FrameLot.lean:89`) is
  not shown; `h1_opened_head` takes the frame's data `X l first W` as given.

No premise is left open in the theorems below beyond their stated hypotheses (`hx`, `hid`: the
frame block is roundless and its decide is the identity; both closed by `rfl` for upstream's block in
`opened_blockStep`/`h1_opened_head`).
-/

namespace FlashVerify.Lane.Head.OpenedFrame

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.Kinds
open FlashVerify.Contract (blockStep)

/-- **The reply guard is reflexive**, from the actual `BEq` on `Option OnBytes.E` (lawful:
`OnBytes.E` derives `DecidableEq`). -/
theorem sameReply_refl (t : S) : ProofFile.sameReply t t = true := by
  unfold ProofFile.sameReply
  exact beq_self_eq_true _

/-- The guard with `but := fun _ => false` always runs, and passes the unchanged record. -/
theorem seatSame_refl (t : S) : seatSame ProofFile.sameReply t t = .ok t := by
  simp [seatSame, sameReply_refl]

/-- An identity-decide block, guarded on the reply at every place, decides as the identity. -/
theorem guarded_id_decide {Cl : Type} (x : Block S Cl)
    (hid : ∀ s rs gs, x.decide s rs gs = .ok s) (s : S) rs gs :
    (x.guarded ProofFile.sameReply fun _ => false).decide s rs gs = .ok s := by
  show (if (fun _ : Place => false) x.place = true then x.decide s rs gs
    else (x.decide s rs gs).bind (seatSame ProofFile.sameReply s)) = _
  simp only [Bool.false_eq_true, if_false, hid]
  exact seatSame_refl s

/-- **Item 1, decide level.** The joined block decides as `b` on `b`'s share of the rounds and
groups: the join adds no condition and changes no record. -/
theorem joined_decide {Cl : Type} (b x : Block S Cl) (n : String)
    (hid : ∀ s rs gs, x.decide s rs gs = .ok s) (s : S) rs gs :
    (b.andThen n (x.guarded ProofFile.sameReply fun _ => false)).decide s rs gs =
      b.decide s (rs.take b.rounds.length) (gs.take b.openings) := by
  show (b.decide s _ _).bind _ = _
  simp only [guarded_id_decide x hid]
  cases b.decide s (rs.take b.rounds.length) (gs.take b.openings) <;> rfl

/-- Item 1, decide level, when there are no more rounds and groups than `b`'s. -/
theorem joined_decide_of_le {Cl : Type} (b x : Block S Cl) (n : String)
    (hid : ∀ s rs gs, x.decide s rs gs = .ok s) (s : S) rs gs
    (hr : rs.length ≤ b.rounds.length) (hg : gs.length ≤ b.openings) :
    (b.andThen n (x.guarded ProofFile.sameReply fun _ => false)).decide s rs gs =
      b.decide s rs gs := by
  rw [joined_decide b x n hid, List.take_of_length_le hr, List.take_of_length_le hg]

/-- **Item 1, step level.** With the frame block roundless (as every frame block is), the joined
block's step succeeds exactly where `b`'s does, with the same record and the same columns taken. -/
theorem joined_step {Cl : Type} (b x : Block S Cl) (n : String) (hx : x.rounds = [])
    (hid : ∀ s, x.decide s [] [] = .ok s) (ft : ℕ) (s : S) (rs : List Fmt.RoundView)
    (cols : List OpenedColumn) (r : S × ℕ) :
    (b.andThen n (x.guarded ProofFile.sameReply fun _ => false)).step ft s rs cols = .ok r ↔
      b.step ft s rs cols = .ok r := by
  obtain ⟨s'', k⟩ := r
  rw [andThen_step_noRound n b (x.guarded ProofFile.sameReply fun _ => false) hx]
  have hq : ∀ t, (x.guarded ProofFile.sameReply fun _ => false).decide t [] [] = .ok t := by
    intro t
    show (if (fun _ : Place => false) x.place = true then x.decide t [] []
      else (x.decide t [] []).bind (seatSame ProofFile.sameReply t)) = _
    simp only [Bool.false_eq_true, if_false, hid]
    exact seatSame_refl t
  constructor
  · rintro ⟨s', h1, h2⟩
    rw [hq] at h2
    cases h2
    exact h1
  · intro h
    exact ⟨s'', h, hq s''⟩

/-- Item 1, as `Contract.blockStep` (the form our K7 statements use). -/
theorem joined_blockStep {Cl : Type} (b x : Block S Cl) (n : String) (hx : x.rounds = [])
    (hid : ∀ s, x.decide s [] [] = .ok s) (ft : ℕ) (s : S) (w : Compose.BWit) :
    blockStep ft (b.andThen n (x.guarded ProofFile.sameReply fun _ => false)) s w =
      blockStep ft b s w := by
  apply Option.ext
  intro s'
  rw [Compose.blockStep_eq_some, Compose.blockStep_eq_some]
  exact joined_step b x n hx hid ft s w.1 w.2 _

/-! ## The head's actual "opened" block -/

open Johnson.Desc.First.Walk.Seat (headFrame LinkFrame)

/-- The head frame's "opened" block, as `ProofFile.frameBlocks` builds it (`openedHead_mem`). -/
def openedHead (f : LinkFrame) : Block S Unit :=
  { roundlessBlock s!"link {f.link}: opened" 1 (some f.link) 1 f.opened with planOk := f.plan }

/-- It is the middle block of `frameBlocks` at the head's piece 1. -/
theorem openedHead_mem (f : LinkFrame) :
    ProofFile.frameBlocks f.link f.plan f.lay f.opened f.clear 1 f.last =
      [roundlessBlock s!"link {f.link}: lay" 1 (some f.link) 0 f.lay, openedHead f,
       roundlessBlock s!"link {f.link}: clear" 1 (some f.link) f.last f.clear] := rfl

/-- At the head's frame, the opened block is roundless and its decide is the identity. -/
theorem openedHead_rounds (X : Johnson.Desc.First.Walk.LinkPub) (l : ℕ) first W :
    (openedHead (headFrame X l first W)).rounds = [] := rfl

theorem openedHead_id (X : Johnson.Desc.First.Walk.LinkPub) (l : ℕ) first W :
    ∀ s rs gs, (openedHead (headFrame X l first W)).decide s rs gs = .ok s := fun _ _ _ => rfl

/-- **The head's opened block, joined after any block, changes no step.** -/
theorem opened_blockStep (X : Johnson.Desc.First.Walk.LinkPub) (l : ℕ) first W (b : Block S Unit)
    (n : String) (ft : ℕ) (s : S) (w : Compose.BWit) :
    blockStep ft (b.andThen n ((openedHead (headFrame X l first W)).guarded ProofFile.sameReply
      fun _ => false)) s w = blockStep ft b s w :=
  joined_blockStep b _ n rfl (fun _ => rfl) ft s w

/-! ## The tie at «H:1» -/

/-- The front half of «H:1», guarded (as in `ProofFile.h1Own`). -/
def h1Front (G : ProofFile.Ground) : Block S Unit :=
  ({ (roundlessBlock "H:1" 1 (some (G.built.size - 1)) 1 (VerifiableInference.Desc.First.K2.headFrontQ G.W.H.tl) : Block S Unit)
      with place := (P4.k7Core G).place }).guarded ProofFile.sameReply fun _ => false

/-- The block at «H:1», without the frame. -/
def h1Block (G : ProofFile.Ground) : Block S Unit := (h1Front G).andThen "H:1" (P4.k7Core G)

theorem h1Own_eq (G : ProofFile.Ground) : ProofFile.h1Own G = [h1Block G] := rfl

/-- The front's decide: `headFrontQ` under the reply guard. -/
theorem h1Front_decide (G : ProofFile.Ground) (s : S) :
    (h1Front G).decide s [] [] =
      (VerifiableInference.Desc.First.K2.headFrontQ G.W.H.tl s).bind (seatSame ProofFile.sameReply s) := rfl

/-- `P4.k7Core` is our K7 files' `Reply.blockAt`. -/
theorem k7Core_eq (G : ProofFile.Ground) :
    P4.k7Core G = Reply.blockAt (G.built.size - 1) G.W.hS.V := rfl

/-- A roundless first block, joined in front: its decide on no round, then the second's step. -/
theorem roundless_andThen_step {Cl : Type} (p q : Block S Cl) (name : String) (hp : p.rounds = [])
    (ft : ℕ) (s s'' : S) (rs : List Fmt.RoundView) (cols : List OpenedColumn) (k : ℕ) :
    (p.andThen name q).step ft s rs cols = .ok (s'', k) ↔
      ∃ s', p.decide s [] [] = .ok s' ∧ q.step ft s' rs cols = .ok (s'', k) := by
  rw [andThen_step]
  simp only [hp, List.length_nil, List.take_zero, List.drop_zero]
  constructor
  · rintro ⟨s', k1, k2, h1, h2, rfl⟩
    obtain ⟨-, -, hd, hk⟩ := Block.step_ok.1 h1
    simp only [hp, groupsOf, List.flatMap_nil, List.length_nil] at hk
    subst hk
    simp only [hp, groupsOf, List.map_nil, regroup] at hd
    refine ⟨s', hd, ?_⟩
    simpa using h2
  · rintro ⟨s', h1, h2⟩
    refine ⟨s', 0, k, ?_, by simpa using h2, by simp⟩
    refine Block.step_ok.2 ⟨?_, ?_, ?_, ?_⟩
    · simp [hp, roundsFit]
    · simp [hp, groupsOf]
    · simpa [hp, groupsOf, regroup] using h1
    · simp [hp, groupsOf]

/-- **Item 2, the tie.** The place «H:1» as the description builds it, with any roundless
identity-decide frame block joined behind under the reply guard (upstream's "opened" block is one,
`h1_opened_head`), steps on a witness `w` to `s''` iff the guarded front gives some `s₇` and the
bare K7 block `Reply.blockAt (G.built.size - 1) G.W.hS.V` — the block of `Pilot.K7.k7_step`,
`K7Tie.tie_step`, `K7Lens.k7_sound_lens` — steps from `s₇` to `s''` on the same `w`. -/
theorem h1_opened_blockStep (G : ProofFile.Ground) (x : Block S Unit) (n : String)
    (hx : x.rounds = []) (hid : ∀ s, x.decide s [] [] = .ok s) (ft : ℕ) (s s'' : S)
    (w : Compose.BWit) :
    blockStep ft ((h1Block G).andThen n (x.guarded ProofFile.sameReply fun _ => false)) s w =
        some s'' ↔
      ∃ s₇, (h1Front G).decide s [] [] = .ok s₇ ∧
        blockStep ft (Reply.blockAt (G.built.size - 1) G.W.hS.V) s₇ w = some s'' := by
  rw [joined_blockStep _ x n hx hid, Compose.blockStep_eq_some]
  unfold h1Block
  rw [roundless_andThen_step _ _ _ rfl]
  simp only [Compose.blockStep_eq_some, k7Core_eq]

/-- **Item 2 at the head's actual opened block.** -/
theorem h1_opened_head (G : ProofFile.Ground) (X : Johnson.Desc.First.Walk.LinkPub) (l : ℕ) first W
    (n : String) (ft : ℕ) (s s'' : S) (w : Compose.BWit) :
    blockStep ft ((h1Block G).andThen n
        ((openedHead (headFrame X l first W)).guarded ProofFile.sameReply fun _ => false)) s w =
        some s'' ↔
      ∃ s₇, (VerifiableInference.Desc.First.K2.headFrontQ G.W.H.tl s).bind (seatSame ProofFile.sameReply s) = .ok s₇ ∧
        blockStep ft (Reply.blockAt (G.built.size - 1) G.W.hS.V) s₇ w = some s'' :=
  h1_opened_blockStep G _ n rfl (fun _ => rfl) ft s s'' w

end FlashVerify.Lane.Head.OpenedFrame
