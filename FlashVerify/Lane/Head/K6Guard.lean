import FlashVerify.Lane.Head.K6Step
import Johnson.Goal.Meaning.OuterSeated
import Johnson.Desc.ProofFile.Frames1

/-!
# K6-C3: the seat's guard passes at K6's stored block

K6's chunk statements take `hb` at `Block.guarded same but (kindWithJoin …)` and the guard fact
`K6Step.GuardK6 same …` (K6's decision and runs keep `same`). Here that fact is closed at the
stored seat: `same = ProofFile.sameReply` (the first chain's `Blocks.same`), the seat
`Kinds.Head.seatAt h iU3` with the lookup's `K3.seatCalls claim`. Upstream's
`Meaning.Out.kindJoinAt_outer` says K6's block keeps `Outer` (`out`, `check`, `req` stay), so the
reply stays.

* `guardK6_of_whole`: any relation `R` K6's block keeps (`Keeps.Whole`) that gives `same` gives
  `GuardK6`.
* `guardK6_stored`: `GuardK6 ProofFile.sameReply` at the stored seat (class (c), upstream).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Head.K6Guard

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds.Head (kindWithJoin)
open VerifiableInference.Desc.Keeps (Whole)
open FlashVerify.Lane.Head.K6Step (GuardK6)

/-- A relation that K6's block keeps and that gives `same` gives the guard fact. -/
theorem guardK6_of_whole {S Cl : Type} {R : S → S → Prop} {same : S → S → Bool}
    {look : K3.Seat S Cl} {L : Kinds.Head.Seat S} {link piece : ℕ} {p : Kinds.Head.Par}
    (hR : ∀ s s', R s s' → same s s' = true) (hW : Whole R (kindWithJoin look L link piece p)) :
    GuardK6 same look L link piece p :=
  ⟨fun s rs gs s' h => hR _ _ (hW.1 s rs gs s' h),
    fun c hc n s y h => hR _ _ (hW.2.1 c hc n s y h),
    fun c hc s s' h => hR _ _ (hW.2.2 c hc s s' h)⟩

/-- **The guard passes at K6's stored block** (class (c), upstream `kindJoinAt_outer`): at the
seat `seatAt h iU3` with `seatCalls claim`, K6's decision and runs keep the reply, so
`ProofFile.sameReply` holds at every step. -/
theorem guardK6_stored {Cl : Type} (claim : OnBytes.Model.Aff → Cl) (h : OnBytes.Model.Head.Shape)
    (iU3 l piece : ℕ) (p : Kinds.Head.Par) :
    GuardK6 ProofFile.sameReply (K3.seatCalls claim) (Kinds.Head.seatAt h iU3) l piece p :=
  guardK6_of_whole (R := Meaning.Out.Outer) (fun s s' o => by
      unfold ProofFile.sameReply
      rw [o.1]
      exact beq_self_eq_true _)
    (Meaning.Out.kindJoinAt_outer claim h iU3 l piece p)

end FlashVerify.Lane.Head.K6Guard
