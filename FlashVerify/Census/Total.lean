import FlashVerify.Census.Proof
import FlashVerify.Census.Key
import FlashVerify.Census.Link

/-! Step 4.2 census totals (lead, on Codex's `9fa21be` census): 417 steps = proof 374 + key 35 +
link 8, and 67,381 rounds = 48,391 + 18,949 + 41.

Proof lists are tied to upstream's written cuts (`proofFirst_tie` …), the link list is upstream's
`linkProtocolChain frP` itself, and the key round sums agree with upstream's `dryKeyFull`
(`key_written_rounds`). The key first-chain list `keyFirst` is tied to the live wanted table only
under `key_first_wanted`'s numeric premises (see docs/census.md, "Not reached"). Lane ownership of
each step is tested evidence (`evidence/census/ownership.csv`), not a theorem. -/

set_option autoImplicit false

namespace FlashVerify.Census

theorem census_total :
    proofFirst.length + proofShared.length + proofThird.length +
      (keyFirst.length + keyShared.length + keyThird.length) + linkBlocks.length = 417 ∧
    ((proofFirst ++ proofShared ++ proofThird).map (·.2.1)).sum +
      ((keyFirst.map (·.2)).sum + (keyShared.map (·.2)).sum + (keyThird.map (·.2)).sum) +
      (linkBlocks.map (·.rounds.length)).sum = 67381 := by
  obtain ⟨p1, p2⟩ := proof_total
  obtain ⟨k1, k2⟩ := key_size
  simp only [Prod.mk.injEq] at k1 k2
  obtain ⟨l1, l2⟩ := link_size
  omega

/-- The key rounds of the census lists equal upstream's dry key rounds, chain by chain. -/
theorem key_rounds_dry :
    (keyFirst.map (·.2)).sum = Johnson.G.dryKeyFull.1.length ∧
    (keyShared.map (·.2)).sum = Johnson.G.dryKeyFull.2.1.length ∧
    (keyThird.map (·.2)).sum = Johnson.G.dryKeyFull.2.2.length := by
  obtain ⟨_, k2⟩ := key_size
  have hd := key_written_rounds
  simp only [Prod.mk.injEq] at k2 hd
  omega

end FlashVerify.Census
