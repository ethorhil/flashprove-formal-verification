import FlashVerify.Lane.Batch.K10Chunk
import Johnson.Desc.First.Driver.Chain
import Johnson.Desc.SeatGuard

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Chunk D's block in the chain: close[1] of a driver-built link (D2; Batch (8), ruling 243)

Upstream's driver builds link `l` (`First.linkAt`, `Johnson/Desc/First/Driver/Chain.lean:217`) with a
closing of three blocks at `First.closeAddresses l n` (`closeKinds = [.K9, .K10, .K9]`), each
`blockAt H a = (H.block a).map ({· with place := a})`, and `firstChain` puts every link behind
`Link.guarded H.same hearsReply` (`SeatGuard.lean:73`). This file reads off that block:

* `closeAddresses_eq`: the three closing places, written out.
* `linkAt_close`: a driver-built link's closing IS the three `blockAt`s.
* `guarded_close_getElem`: the guard maps the closing.
* `step_guarded_place`: re-placing a guarded block keeps its step when the guard's test agrees on
  the two places (`Block.step` reads only `rounds` and `decide`).
* **`close1_step`**: in a link built by the driver from `H`, behind the guard, close[1] is a block
  whose step IS chunk D's member's step (`K10Chunk.member P`), given that `H` holds
  `guardMark (K9.closing P)` at close[1]'s place and `H.same = sameReply`.

**Instantiation obligations left to the caller (D7):** `hb` (the proof file's block list holds the
closing of the plan's `P` at link `l`'s close[1] place; the plan's `P` per link) and `hsame` (the
driver's guard is `sameReply`). Both concern public data (the block list built from the plan).

**First caller (ruling 216):** Batch's chunk D duty (`Duty.oneChunk` at each link's close[1], D6 of
`docs/lane-notes/batch8-chunkD-q-plan.md`), through `QBlock.segmentQ_of_plainBlock`'s `hb`. Until
then PROVED, NOT WIRED.
-/

namespace FlashVerify.Lane.Batch.K10Place

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)

variable {S' Cl : Type}

/-- The three closing places of link `l` (`n` blocks before its batching). -/
theorem closeAddresses_eq (l n : ℕ) :
    First.closeAddresses l n =
      [{ chain := 1, link := some l, piece := n + 3, kind := .K9 },
       { chain := 1, link := some l, piece := n + 3 + 1, kind := .K10 },
       { chain := 1, link := some l, piece := n + 3 + 2, kind := .K9 }] := by
  simp [First.closeAddresses, First.closeKinds, List.zipIdx]

/-- **A driver-built link's closing** is the `blockAt`s of its closing places. -/
theorem linkAt_close {H : First.Blocks S' Cl} {l : ℕ} {sub : First.ModelPart} {L : Link S' Cl}
    (h : First.linkAt H l sub = some L) :
    (First.closeAddresses l (First.kindsBeforeBatching sub (l == 0)).length).mapM
      (First.blockAt H) = some L.close := by
  unfold First.linkAt at h
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, close, hc, rfl⟩ := h
  exact hc

/-- The guard maps a link's closing blocks. -/
theorem guarded_close_getElem (same : S' → S' → Bool) (but : Place → Bool) (L : Link S' Cl)
    (m : ℕ) : (Link.guarded same but L).close[m]? = (L.close[m]?).map (Block.guarded same but) := by
  simp [Link.guarded]

/-- **Re-placing a guarded block keeps its step** when the guard's test agrees on the places. -/
theorem step_guarded_place (same : S' → S' → Bool) (but : Place → Bool) (b : Block S' Cl)
    (a : Place) (hp : but a = but b.place) (ft : ℕ) :
    (Block.guarded same but { b with place := a }).step ft =
      (Block.guarded same but b).step ft := by
  funext s rs cols
  simp only [Block.step, Block.guarded, hp]

/-- **Chunk D's block in the chain** (D2): behind the driver's guard, close[1] of a link built from
`H` is a block whose step is `K10Chunk.member P`'s, when `H` holds `guardMark (K9.closing P)` at
close[1]'s place and the guard compares replies. -/
theorem close1_step {H : First.Blocks S ProofFile.Cl} (hsame : H.same = ProofFile.sameReply)
    {l : ℕ} {sub : First.ModelPart} {L : Link S ProofFile.Cl} (hL : First.linkAt H l sub = some L)
    {P : First.Close.Par}
    (hb : H.block ⟨1, some l, (First.kindsBeforeBatching sub (l == 0)).length + 3 + 1, .K10⟩ =
      some (ProofFile.guardMark (K9.closing P))) :
    ∃ b, (Link.guarded H.same First.hearsReply L).close[1]? = some b ∧
      ∀ ft, b.step ft = (K10Chunk.member P).step ft := by
  have hc := linkAt_close hL
  rw [closeAddresses_eq] at hc
  simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure] at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i b0 _
    split at hc
    · exact absurd hc (by simp)
    · rename_i b1 hb1
      split at hc
      · exact absurd hc (by simp)
      · rename_i b2 _
        simp only [Option.some.injEq] at hc
        rw [guarded_close_getElem, ← hc]
        refine ⟨_, rfl, fun ft => ?_⟩
        simp only [First.blockAt, hb, Option.map_some, Option.some.injEq] at hb1
        subst hb1
        rw [hsame]
        exact step_guarded_place _ _ _ _ (by rfl) ft

end FlashVerify.Lane.Batch.K10Place
