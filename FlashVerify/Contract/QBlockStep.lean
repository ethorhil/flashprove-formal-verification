import FlashVerify.Contract.ChainSeq
import FlashVerify.Contract.QLens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# One block of a chain as one step of `Q` (D1; Batch (8), ruling 243)

The whole-step lemma a **one-chunk block** (`QBlock.Duty.oneChunk`) needs: a block's own step on its
rounds and leaves, with the arm's checks (`readRounds` on the carry, `opensOK` at the state's
context, `wordsOK`), is one step of the run `Q` at `k`, through the chain's `QLens`. The context
`R` is kept. Generic in the run `Q`, the lens and the block, so it serves chunk D (K10 at each link's
close[1]), K9's close[0]/close[2], and Head's K6 (341) and K11 (346).

* `segmentQ_of_block`: the general form (the block may open leaves).
* `segmentQ_of_plainBlock`: a block whose rounds store and open nothing (K10, K9's zero-round
  blocks, K11): no leaves, `opensOK` discharged by `Arm.opensOK_nil`; `wordsOK` stays (the round
  views' words below the prime are a real check).
* `getElem_blocks_at_link`: the block at a link slot, for `hb`, under `BlocksDecomp`.

**First caller (ruling 216):** Batch's chunk D duty, `Duty.oneChunk` at each link's close[1]
(D6 of `docs/lane-notes/batch8-chunkD-q-plan.md`). Until it cites this file, PROVED, NOT WIRED.

**Layer.** The run-sequence layer: this says nothing about cells. Which block sits at `ℓ.lpos k`
(`hb`), and that the lens's chain IS `chainSeq K lab ft bs` (the instance of `St.C.LB c`), are the
caller's instantiation obligations.
-/

namespace FlashVerify.Front.RunSt.QBlock

open FlashVerify.Contract
open FlashVerify.Contract.ChainSeq
open FlashVerify.Contract.JoinB (QLens)
open VerifiableInference.Desc (Block Chain Link)

variable {S Cl : Type} {Q : SeqSpec} {K : Arm.BCfg} {lab ft : ℕ} {bs : List (Block S Cl)}

/-- **A block of the chain is one step of `Q`**: at a position `k` of the chain's span, in its
phase, a block `b` at the local position whose rounds read from the carry, whose leaves pass
`opensOK` at the state's context and whose words are below the prime, and whose own step returns
`x'`, gives the run segment `k … k + 1` to `ℓ.put s ((x', cr'), R)` (the context kept). -/
theorem segmentQ_of_block (ℓ : QLens Q (chainSeq K lab ft bs)) {k : ℕ} (hlo : ℓ.lo ≤ k)
    (hhi : k < ℓ.hi) {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b) {s : Q.σ} (hPh : ℓ.Ph s)
    {x : S} {cr : ChainCarry} {R : Arm.RunCtx} (hget : ℓ.get s = ((x, cr), R)) {w : BlockWit}
    {vs : List Fmt.RoundView} {cr' : ChainCarry} {x' : S}
    (hr : FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds w.rounds = some (vs, cr'))
    (ho : Arm.opensOK (Arm.BCtx.of K R) cr.roots b.rounds (vs.map (·.drawn)) w.rounds w.leaves =
      true)
    (hw : Arm.wordsOK vs (w.leaves.map Arm.colOfLeaf) = true)
    (hs : blockStep ft b x (vs, w.leaves.map Arm.colOfLeaf) = some x') :
    Q.Segment k (k + 1) s (ℓ.put s ((x', cr'), R)) := by
  have hstep : (chainSeq K lab ft bs).step (ℓ.lpos k) ((x, cr), R) w = some ((x', cr'), R) :=
    (chainSeq_step_iff K lab ft bs (ℓ.lpos k) x x' cr cr' R R w).2
      ⟨rfl, b, vs, hb, hr, ho, hw, hs⟩
  have hseg := segment_of_step K lab ft bs (ℓ.lpos k) _ _ w hstep
  rw [← hget, ← ℓ.lpos_succ k hlo hhi] at hseg
  exact ℓ.law k (k + 1) s _ hlo (Nat.le_succ k) hhi hPh hseg

/-- **A block that stores and opens nothing is one step of `Q`** (no leaves): as
`segmentQ_of_block`, with `opensOK` discharged and the columns empty. -/
theorem segmentQ_of_plainBlock (ℓ : QLens Q (chainSeq K lab ft bs)) {k : ℕ} (hlo : ℓ.lo ≤ k)
    (hhi : k < ℓ.hi) {b : Block S Cl} (hb : bs[ℓ.lpos k]? = some b)
    (hplain : ∀ d ∈ b.rounds, d.stored = [] ∧ d.opens = []) {s : Q.σ} (hPh : ℓ.Ph s)
    {x : S} {cr : ChainCarry} {R : Arm.RunCtx} (hget : ℓ.get s = ((x, cr), R))
    {rws : List (List Fmt.ItemValue × ℕ)} {vs : List Fmt.RoundView} {cr' : ChainCarry} {x' : S}
    (hr : FlashVerify.Lane.Head.RoundChannel.readRounds lab cr b.rounds rws = some (vs, cr'))
    (hw : Arm.wordsOK vs [] = true) (hs : blockStep ft b x (vs, []) = some x') :
    Q.Segment k (k + 1) s (ℓ.put s ((x', cr'), R)) :=
  segmentQ_of_block (w := ⟨rws, []⟩) ℓ hlo hhi hb hPh hget hr
    (Arm.opensOK_nil _ _ _ _ _ hplain) hw hs

/-- **The block at a link slot** (for `hb`): under `BlocksDecomp`, the chain's block at
`|chainPre c| + linkOff linkOf j + i` is block `i` of link `j`. -/
theorem getElem_blocks_at_link {c : Chain S Cl} {n : ℕ} {linkOf : ℕ → Link S Cl}
    (hD : BlocksDecomp c n linkOf) {j i : ℕ} (hj : j < n)
    (hi : i < (linkOf j).blocksInOrder.length) {b : Block S Cl}
    (hb : (linkOf j).blocksInOrder[i]? = some b) :
    c.blocksInOrder[(chainPre c).length + linkOff linkOf j + i]? = some b := by
  rw [blocks_at_link hD hj hi, hb]

end FlashVerify.Front.RunSt.QBlock
