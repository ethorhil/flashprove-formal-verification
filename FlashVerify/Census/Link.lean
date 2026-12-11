import Johnson.Desc.Link.LinkWritten

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FlashVerify.Census
open VerifiableInference.Desc

/- These are the actual blocks that linkAt frP recordPlan puts in its F.
No planner, proof witness, hash function, or successful run is evaluated. -/
def linkBlocks := (Desc.K15.linkProtocolChain Desc.K15.frP).blocksInOrder

theorem link_schedule :
    linkBlocks.map (fun b => (b.place.kind, b.rounds.length)) =
      [(.frame, 0), (.K15, 1), (.K1, 2), (.K15, 0), (.K15, 1), (.K15, 1),
       (.K12, 36), (.frame, 0)] := by decide +kernel

theorem link_before : linkBlocks.map (·.before) =
    [[], [], [], [], [(1, 0)], [(1, 0)], [(1, 0)], []] := by decide +kernel

theorem link_claims_after :
    linkBlocks.map (fun b => (b.claims.map (·.1), b.after.map (·.1))) =
      List.replicate 8 ([], []) := by decide +kernel

theorem link_size : linkBlocks.length = 8 ∧
    (linkBlocks.map (·.rounds.length)).sum = 41 := by decide +kernel

theorem link_stored_reads :
    (Desc.K15.readsAtLink Desc.K15.frP.S).map
      (fun s => (s.sh.a, s.sh.W, s.salt, s.item, s.lo, s.count)) =
        [(32, 2048, 40, 0, 0, 62), (32, 2048, 40, 1, 62, 62)] := by decide +kernel

/- The end is unsealed and fin is true; runEnd still checks planWord,
okStart, viewWordsBelowPrime, chainAt and this fin. -/
theorem link_fin (x : OnBytes.TableKey × OnBytes.TableKey) (s : Desc.K15.St) :
    (Desc.K15.linkDescriptionAt Desc.K15.frP
      (Desc.K15.linkDeclaredRounds Desc.K15.frP) true).fin x s = true := rfl

end FlashVerify.Census
