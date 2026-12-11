import FlashVerify.Lane.Batch.K10Place

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Close[2]'s block in the chain: K9's `shut` behind the driver's guard (Batch (8), ruling 309)

The close[2] analogue of `K10Place.close1_step`. In a link built by the driver from `H`, behind the guard
`Link.guarded H.same hearsReply`, close[2] is a block with no rounds whose step, from a state with a link
open and no failure mark, is K9's `shut` write `putLink (closed L L.check.frame)`. The guard adds two tests:
`guardMark` refuses a state whose `failed` is set, and `seatSame sameReply` refuses a write of the reply
(`shut` writes only the mark, so the reply is kept).

* `shut_step`: the guarded, re-placed `guardMark (shut p piece)` steps as `shut` (given `failed = none`).
* **`close2_step`**: close[2] of a driver-built link is such a block.

**Instantiation obligations left to the caller (D7):** `hb` (the proof file's block list holds
`guardMark (K9.shut p piece)` at link `l`'s close[2] place) and `hsame` (the guard compares replies), as for
close[1].

**First caller (ruling 216):** `K9ShutDuty.shutDuty`'s `hb`/`hr`/`hstep`, through the chain's block list.
Until the duty is instantiated, PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K9ShutPlace

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Contract
open FlashVerify.Lane.Batch.K10Place

/-- **The guarded, re-placed `shut` steps as `shut`** from a state with a link open and no mark. -/
theorem shut_step (p : K9.Where) (piece : ℕ) (a : Place) (ha : First.hearsReply a = false)
    (ft : ℕ) (x : S) (L : OnBytes.Model.LinkCtx) (hL : x.link? = some L) (hf : x.failed = none) :
    blockStep ft (Block.guarded ProofFile.sameReply First.hearsReply
        { ProofFile.guardMark (K9.shut (Cl := ProofFile.Cl) p piece) with place := a }) x ([], []) =
      some (x.putLink (K9.closed L L.check.frame)) := by
  have hfail : (x.putLink (K9.closed L L.check.frame)).failed = none := by
    unfold S.putLink; split <;> (try split) <;> exact hf
  have hrep : (x.putLink (K9.closed L L.check.frame)).out = x.out := by
    unfold S.putLink; split <;> (try split) <;> rfl
  simp only [blockStep, Block.step, Block.guarded, ProofFile.guardMark, K9.shut, ha, hL,
    roundsFit, groupsOf, regroup, need, K9.there, if_true, Bool.false_eq_true, if_false]
  simp [Except.bind, Functor.map, Except.map, hfail, seatSame, ProofFile.sameReply, hrep, bind, pure,
    Except.pure]

/-- **Close[2] of a driver-built link** (behind the guard): a block with no rounds whose step is `shut`'s,
from a state with a link open and no mark. -/
theorem close2_step {H : First.Blocks S ProofFile.Cl} (hsame : H.same = ProofFile.sameReply)
    {l : ℕ} {sub : First.ModelPart} {L : Link S ProofFile.Cl} (hL : First.linkAt H l sub = some L)
    {p : K9.Where} {piece : ℕ}
    (hb : H.block ⟨1, some l, (First.kindsBeforeBatching sub (l == 0)).length + 3 + 2, .K9⟩ =
      some (ProofFile.guardMark (K9.shut p piece))) :
    ∃ b, (Link.guarded H.same First.hearsReply L).close[2]? = some b ∧ b.rounds = [] ∧
      ∀ ft (x : S) (L' : OnBytes.Model.LinkCtx), x.link? = some L' → x.failed = none →
        blockStep ft b x ([], []) = some (x.putLink (K9.closed L' L'.check.frame)) := by
  have hc := linkAt_close hL
  rw [closeAddresses_eq] at hc
  simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure] at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i b0 _
    split at hc
    · exact absurd hc (by simp)
    · rename_i b1 _
      split at hc
      · exact absurd hc (by simp)
      · rename_i b2 hb2
        simp only [Option.some.injEq] at hc
        rw [guarded_close_getElem, ← hc]
        simp only [First.blockAt, hb, Option.map_some, Option.some.injEq] at hb2
        subst hb2
        refine ⟨_, rfl, rfl, fun ft x L' hL' hf => ?_⟩
        rw [hsame]
        exact shut_step p piece _ (by rfl) ft x L' hL' hf

end FlashVerify.Lane.Batch.K9ShutPlace
