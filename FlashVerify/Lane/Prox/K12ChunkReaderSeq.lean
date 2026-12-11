import FlashVerify.Lane.Prox.K12ChunkBaseRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option Elab.async false

/-! Executable refinement of the deferred BASE reader, independent of the
K12 record relation. This is only the read phase; no BASE claim is committed. -/
namespace FlashVerify.Lane.Prox.K12ChunkReaderSeq

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel
open K12ChunkBaseRead

def seq (lab : Nat) (ds : List Fmt.DeclaredRound) : SeqSpec where
  σ := ChainCarry
  len := 1
  ω _ := List (List Fmt.ItemValue × Nat)
  inh _ := ⟨[]⟩
  step _ c w := (readRounds lab c ds w).map Prod.snd

/-- The saved reader spec yields the actual executable chain segment.
Roots and work come from RC-1's transition; neither is guessed at commit. -/
theorem segment_of_spec (lab : Nat) (d1 d2 : Fmt.DeclaredRound) (k1 k2 : Fmt.Kind)
    (hk1 : KindOf d1 k1) (hk2 : KindOf d2 k2) (hlab : lab < P)
    (hw1 : itemWords d1.items = msgWords d1) (hw2 : itemWords d2.items = msgWords d2)
    (a : Input d1 d2 (F P)) (o : Saved d1 d2 (F P))
    (hs : Spec lab d1 d2 k1 k2 a o) (c : ChainCarry) (hc : o.entry.Holds c) :
    ∃ c', o.after.Holds c' ∧ (seq lab [d1, d2]).Segment 0 1 c c' ∧
      c'.roots = c.roots ++ (inputOf o []).rounds.flatMap (fun r => rootsOf r.1) ∧
      c'.work = c.work := by
  have hr := read_chain lab d1 d2 k1 k2 hk1 hk2 hlab hw1 hw2 a o hs
  obtain ⟨c', hread, hout, hroots, hwork⟩ := readsOfChain lab _ _ _ _ _ c hr hc
  refine ⟨c', hout, ⟨fun _ => (inputOf o []).rounds, ?_⟩, hroots, hwork⟩
  simp [SeqSpec.runFrom, seq, hread]

end FlashVerify.Lane.Prox.K12ChunkReaderSeq
