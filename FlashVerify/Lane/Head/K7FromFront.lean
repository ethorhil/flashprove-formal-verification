import FlashVerify.Lane.Head.HeadFrontTie
import FlashVerify.Lane.Head.K7Tie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K7's `hhead`/`hclosed` from the head front's exit (class (b))

`K7Tie.tie_step` wants `Tie p s` at K7's entry record; `Tie` gives `p.ent = entS s`, and the K7 step
(circuit: `ent = 1`) then yields `hhead`, `hclosed`. The entry cut's record comes from the chunk that
runs `headFrontQ` (`HeadFrontTie.front_sound`): its exit facts `entS s' = true`, `HeadUnheard tl s'`,
`absP x' = hfGet s'`.

In upstream's «H:1» the front is followed directly by `Reply.blockAt` (`front.andThen k7Core`), so
K7's entry record is the front's exit record `s'`. Whether it is the very same state (no frames or
other chunks between the two cuts) is the named hypothesis `KeptFromFront s' s₇` below; it is NOT
proved here.

* `KeptFromFront`: the entered flag at K7's entry record is the one at the front's exit record.
  Owner: the chain between 338's exit and K7's entry (`HeadRest.placeH2_rest` / `reply_unheard`
  for frames in between; with nothing in between it is `rfl` for `s₇ = s'`, `kept_refl`).
* `hhead_of_front`: `hhead`, `hclosed` at `s₇` from the front's exit and `KeptFromFront`.
* `tie_of_front`: `Tie p s₇` from the front's exit cells, the K7 entry cell reading the front's
  `ent` cell (`hp`), and the reply conjunct `hrep` (`hempty`'s class (a) source, `K7Tie.ReadsTie`).
* `k7_step_of_front`: `tie_step` at `s₇`.
* `front_sound_k7`: the root form on `front_sound`'s conclusion.
-/

namespace FlashVerify.Lane.Head.K7FromFront

open VerifiableInference.Desc.First (S HeadOwn)
open VerifiableInference.Desc.First.K2 (headFrontQ HeadUnheard)
open OnBytes.Model (HTailF2)
open FlashVerify.Contract
open FlashVerify.Lane.Head.HeadFront
open FlashVerify.Lane.Head.K7Tie (entS entS_iff Tie tie_step viewW)
open FlashVerify.Pilot.K7Chunk (K7P q7 elemOf)

/-- **Named hypothesis**: the entered flag is kept from the front's exit record `s'` to K7's entry
record `s₇` (source: upstream `HeadRest.placeH2_rest` / `reply_unheard` for any frames between; the
two records are equal when K7's cut directly follows the front's cut). -/
def KeptFromFront (s' s₇ : S) : Prop := entS s₇ = entS s'

theorem kept_refl (s' : S) : KeptFromFront s' s' := rfl

/-- **`hhead`, `hclosed` from the front's exit.** -/
theorem hhead_of_front {s' s₇ : S} (hent : entS s' = true) (hk : KeptFromFront s' s₇) :
    ∃ a : HeadOwn, s₇.here = .head a ∧ a.opened = false :=
  (entS_iff s₇).mp (hk.trans hent)

/-- **The tie at K7's entry from the front's exit**: K7's entry cell `ent` is the front's exit part's
`ent` (`hp`), the exit cells read `s'`, and the reply cell is the record's (`hrep`). -/
theorem tie_of_front {x' : HFCells (F P)} {s' s₇ : S} {p : K7P}
    (hx' : absP x' = HeadFrontTie.hfGet s') (hent : entS s' = true) (hk : KeptFromFront s' s₇)
    (hp : p.ent = (absP x').ent) (hrep : p.reply = s₇.out.reply) : Tie p s₇ := by
  refine ⟨?_, hrep⟩
  rw [hp, hx', hk]
  simp [HeadFrontTie.hfGet, hent]

/-- **K7's step at the front's exit record**: `tie_step` with `Tie` from the front. -/
theorem k7_step_of_front {x' : HFCells (F P)} {s' s₇ : S} {p p' : K7P} {lab r V : ℕ}
    (hx' : absP x' = HeadFrontTie.hfGet s') (hent : entS s' = true) (hk : KeptFromFront s' s₇)
    (hp : p.ent = (absP x').ent) (hrep : p.reply = s₇.out.reply)
    (hseg : (q7 lab r V).Segment 0 1 p p') (ft link : ℕ) :
    ∃ ws : List UInt64, ws.length = 3 ∧
      FlashVerify.Contract.blockStep ft (VerifiableInference.Desc.Kinds.Reply.blockAt link V) s₇
        ([viewW ws], []) = some (FlashVerify.Pilot.K7.writeReply s₇ (elemOf ws)) ∧
      p'.reply = some (elemOf ws) ∧
      Tie p' (FlashVerify.Pilot.K7.writeReply s₇ (elemOf ws)) :=
  tie_step (tie_of_front hx' hent hk hp hrep) hseg ft link

/-- **Root form on `front_sound`'s conclusion**: the front accepts at `s` with exit record `s'`
behind the exit cells `x'`, and every K7 entry record `s₇` kept from `s'` has `hhead`/`hclosed`
and the tie (given the entry cell reads the exit `ent` cell and the reply cell); or a collision. -/
theorem front_sound_k7 {tl : HTailF2} {s : S} {nP nO : ℕ} {c : ChunkPub nP nO (F P)}
    (hfs : (∃ x' s', digestOf c.digOut = stateHash (sbHF.enc x') ∧ absP x' = HeadFrontTie.hfGet s' ∧
      headFrontQ tl s = .ok s' ∧ entS s' = true ∧ HeadUnheard tl s' ∧ s'.lookHeard? = none) ∨
      HashCollision) :
    (∃ x' s', digestOf c.digOut = stateHash (sbHF.enc x') ∧ absP x' = HeadFrontTie.hfGet s' ∧
      headFrontQ tl s = .ok s' ∧
      ∀ s₇ : S, KeptFromFront s' s₇ →
        (∃ a : HeadOwn, s₇.here = .head a ∧ a.opened = false) ∧
        ∀ p : K7P, p.ent = (absP x').ent → p.reply = s₇.out.reply → Tie p s₇) ∨ HashCollision := by
  rcases hfs with ⟨x', s', hd, hx', hq, hent, -, -⟩ | h
  · exact Or.inl ⟨x', s', hd, hx', hq, fun s₇ hk =>
      ⟨hhead_of_front hent hk, fun p hp hrep => tie_of_front hx' hent hk hp hrep⟩⟩
  · exact Or.inr h

end FlashVerify.Lane.Head.K7FromFront
