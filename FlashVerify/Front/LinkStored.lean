import FlashVerify.Census.Link
import Johnson.Goal.Conditions.EntryWrittenLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The written link's description walks `Census.linkBlocks` (Front run stack (4), plan P5)

`Front/QChains.lean`'s link chain uses `Census.linkBlocks := (K15.linkProtocolChain K15.frP).blocksInOrder` as its
block list (`ChainsPub.StoredB.bsL`). Plan P5 asked for the tie to what the executable's link arm walks.
Upstream `Desc.K15.linkAt_full` (`Johnson/Goal/Conditions/EntryWrittenLaw.lean:47-48`) says the written link,
whole, is `linkAt frP recordPlan = .ok ⟨F, OnBytes.Flat.dsFull, OnBytes.Slice.frD.xs⟩` with
`F := linkDescriptionAt frP (linkDeclaredRounds frP) (linkRoundsMatchPlan frP recordPlan)`; the executable binds
exactly `dsF := dsFull`, `xsF := frD.xs` (upstream `EntryFive.lean:93, 97`, READ by a worker, not re-read here).
This file adds the two definitional steps to OUR names:
* `F.chain.blocksInOrder = Census.linkBlocks` (`linkDescriptionAt`'s `chain := linkProtocolChain P`,
  `Desc/Link/LinkDesc.lean:231`);
* `F.plan = linkBlocks.flatMap (·.rounds)` (`linkDeclaredRounds P := (linkProtocolChain P).blocksInOrder.flatMap
  (·.rounds)`, `Desc/Link/LinkWritten.lean:31`).

**Not proved here:** that the executable's `dsF`/`xsF` ARE `dsFull`/`frD.xs` (the `EntryFive.lean` binding is upstream
`abbrev`s, read, not stated as a theorem in our tree), and `dec` (not traced).

**Non-vacuity.** `link_written_blocks` pins the written link's description to the very block list `linkBlocks`; it
would be false of any other list (e.g. `[]`: `link_schedule` shows 8 blocks).

**First caller (ruling 216): none yet.** Owed by the link arm's instantiation (`ChainsPub.StoredB.bsL` already cites
`linkBlocks`; a consumer that needs the executable's `ds`/`xs` cites this); noted by Front run stack.
-/

namespace FlashVerify.Front.RunSt

/-- **The written link walks `linkBlocks`**: its description's chain is `linkBlocks`, its plan is `linkBlocks`'
rounds, and its `ds`/`xs` are `dsFull`/`frD.xs` (upstream `linkAt_full`). -/
theorem link_written_blocks :
    Desc.K15.linkAt Desc.K15.frP OnBytes.Params.recordPlan =
        .ok ⟨Desc.K15.linkDescriptionAt Desc.K15.frP (Desc.K15.linkDeclaredRounds Desc.K15.frP)
          (Desc.K15.linkRoundsMatchPlan Desc.K15.frP OnBytes.Params.recordPlan), OnBytes.Flat.dsFull,
          OnBytes.Slice.frD.xs⟩ ∧
      (Desc.K15.linkDescriptionAt Desc.K15.frP (Desc.K15.linkDeclaredRounds Desc.K15.frP)
          (Desc.K15.linkRoundsMatchPlan Desc.K15.frP OnBytes.Params.recordPlan)).chain.blocksInOrder =
        FlashVerify.Census.linkBlocks ∧
      (Desc.K15.linkDescriptionAt Desc.K15.frP (Desc.K15.linkDeclaredRounds Desc.K15.frP)
          (Desc.K15.linkRoundsMatchPlan Desc.K15.frP OnBytes.Params.recordPlan)).plan =
        FlashVerify.Census.linkBlocks.flatMap (·.rounds) :=
  ⟨Desc.K15.linkAt_full, rfl, rfl⟩

end FlashVerify.Front.RunSt
