import FlashVerify.Contract.QBlock

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A one-chunk block at a proof-chain-1 boundary, read through its lens (D3; Batch (8), ruling 243)

`QBlock.Duty.oneChunk` asks for `ChunkFwd (Bnd qB Fs k) (qB.ArmCut (k+1) ∧ Out) k (k+1)`. At an index
of proof chain 1 (`y.lb + 1 ≤ k`, `k + 1 ≤ y.c12`) both cuts are `cutQ (lensProof .one) …` of the
chain's local cut (`QFrameData.qCut_proofOne`). This file takes that rewriting off the chunk's hands:

* **`chunkFwd_proofOne`**: the forward chunk follows from its **chain-local content**: for every state
  in the chain's phase whose entry digest wraps a chain digest `di` standing for the chain state
  (`A di (ℓ.get s)`), the chunk's exit digest wraps a chain digest `di'` standing for a new chain
  state `u`, under the SAME frame handle, with the run segment `k … k+1` to `ℓ.put s u` and `Out`.
* **`chunkFwd_proofOne_cells`**: the same with the local cut written out on cells (`ChainCut.At C` is
  this with `hash := stateHash ∘ C.sb.enc`, `Rel := C.Rel`): the chunk is handed entry cells `yc`
  hashing to the entry chain digest and standing for the chain state, and must produce exit cells
  `yc'` hashing to the exit chain digest and standing for the new state. (`LB .one`'s state type is
  abstract in `QSteps`, so the cut is taken in this generic form.)

The local content is what a circuit's soundness gives: the frame handle copied, the chain digest
opened and re-hashed. The segment comes from `QBlockStep.segmentQ_of_block` (D1).

**Instantiation obligations (the caller's):** `hA` (the frame's chain-1 local cut is `A` at every
local index, i.e. `D.BB .one = armB C …`, where `armB`'s cut ignores the index) and `hph` (the facts at
`k` give the chain's phase, as `phaseFacts` does).

**First caller (ruling 216):** Batch's chunk D duty (`Duty.oneChunk` at each link's close[1], D6 of
`docs/lane-notes/batch8-chunkD-q-plan.md`). Generic in the block, so K9's close[0]/close[2] and Head's
chain-1 one-chunk blocks may use it too. Until a duty cites it, PROVED, NOT WIRED.

**Layer.** Digest/state layer: nothing here is about a circuit's cells beyond the cut's own cells.
-/

namespace FlashVerify.Front.RunSt.QBlock

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred Wrap ChunkFwd)
open FlashVerify.Contract.JoinB (QLens BFrame Facts Bnd)

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- **A one-chunk forward step at a proof-chain-1 boundary, from its chain-local content.** -/
theorem chunkFwd_proofOne (D : QFrameData nP nO y BW inhB St) (Fs : Facts (Q y BW inhB St))
    {k : ℕ} (h1 : y.lb + 1 ≤ k) (h2 : k + 1 ≤ y.c12)
    {A : Digest32 (F P) → (St.C.LB .one).σ → Prop}
    (hA : ∀ i pub di t, (D.BB .one).ArmCut i pub di t ↔ A di t)
    (hph : ∀ s, Fs.Inv k s → (lensProof (y := y) (inhB := inhB) (St := St) .one).Ph s)
    {Out : (Q y BW inhB St).σ → Prop} (c : ChunkPub nP nO (F P))
    (hloc : ∀ (s : (Q y BW inhB St).σ) (di : Digest32 (F P)),
      (lensProof (y := y) (inhB := inhB) (St := St) .one).Ph s → Fs.Inv k s → D.Keep s →
      D.W c.digIn di (D.fhB .one ((lensProof (y := y) (inhB := inhB) (St := St) .one).frame s)) →
      A di ((lensProof (y := y) (inhB := inhB) (St := St) .one).get s) →
      (∃ (di' : Digest32 (F P)) (u : (St.C.LB .one).σ),
        D.W c.digOut di'
          (D.fhB .one ((lensProof (y := y) (inhB := inhB) (St := St) .one).frame s)) ∧
        A di' u ∧
        (Q y BW inhB St).Segment k (k + 1) s
          ((lensProof (y := y) (inhB := inhB) (St := St) .one).put s u) ∧
        Out ((lensProof (y := y) (inhB := inhB) (St := St) .one).put s u)) ∨ Blake2bCollision) :
    ChunkFwd (Bnd D.qB Fs k) (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1) c := by
  intro s ⟨hA0, hI, hK⟩
  rw [D.qB_armCut, D.qCut_proofOne h1 (by omega)] at hA0
  obtain ⟨di, hW, hB⟩ := hA0
  rcases hloc s di (hph s hI) hI hK hW ((hA _ _ _ _).1 hB) with ⟨di', u, hW', hA', hseg, hO⟩ | hc
  · refine Or.inl ⟨_, ⟨?_, hO⟩, hseg⟩
    rw [D.qB_armCut, D.qCut_proofOne (by omega) h2]
    refine ⟨di', ?_, ?_⟩
    · rw [QLens.frame_put]; exact hW'
    · rw [QLens.get_put]; exact (hA _ _ _ _).2 hA'
  · exact Or.inr hc

/-- **The same on the chain cut's cells**: when the local cut is "`di` is the hash of cells standing
for the state" (`ChainCut.At C`, with `hash := stateHash ∘ C.sb.enc` and `Rel := C.Rel`), the chunk
opens the entry chain digest into cells `yc` standing for the chain state, and writes exit cells
`yc'` standing for the new chain state, whose hash is the exit chain digest. -/
theorem chunkFwd_proofOne_cells (D : QFrameData nP nO y BW inhB St) (Fs : Facts (Q y BW inhB St))
    {k : ℕ} (h1 : y.lb + 1 ≤ k) (h2 : k + 1 ≤ y.c12) {Cl : Type} (hash : Cl → ByteArray)
    (Rel : Cl → (St.C.LB .one).σ → Prop)
    (hA : ∀ i pub di t, (D.BB .one).ArmCut i pub di t ↔
      ∃ yc : Cl, digestOf di = hash yc ∧ Rel yc t)
    (hph : ∀ s, Fs.Inv k s → (lensProof (y := y) (inhB := inhB) (St := St) .one).Ph s)
    {Out : (Q y BW inhB St).σ → Prop} (c : ChunkPub nP nO (F P))
    (hloc : ∀ (s : (Q y BW inhB St).σ) (di : Digest32 (F P)) (yc : Cl),
      (lensProof (y := y) (inhB := inhB) (St := St) .one).Ph s → Fs.Inv k s → D.Keep s →
      D.W c.digIn di (D.fhB .one ((lensProof (y := y) (inhB := inhB) (St := St) .one).frame s)) →
      digestOf di = hash yc →
      Rel yc ((lensProof (y := y) (inhB := inhB) (St := St) .one).get s) →
      (∃ (di' : Digest32 (F P)) (yc' : Cl) (u : (St.C.LB .one).σ),
        D.W c.digOut di'
          (D.fhB .one ((lensProof (y := y) (inhB := inhB) (St := St) .one).frame s)) ∧
        digestOf di' = hash yc' ∧ Rel yc' u ∧
        (Q y BW inhB St).Segment k (k + 1) s
          ((lensProof (y := y) (inhB := inhB) (St := St) .one).put s u) ∧
        Out ((lensProof (y := y) (inhB := inhB) (St := St) .one).put s u)) ∨ Blake2bCollision) :
    ChunkFwd (Bnd D.qB Fs k) (fun pub d s => D.qB.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1) c := by
  refine chunkFwd_proofOne (A := fun di t => ∃ yc : Cl, digestOf di = hash yc ∧ Rel yc t)
    D Fs h1 h2 hA hph c ?_
  intro s di hPh hI hK hW hAt
  obtain ⟨yc, hy, hR⟩ := hAt
  rcases hloc s di yc hPh hI hK hW hy hR with ⟨di', yc', u, hW', hy', hR', hseg, hO⟩ | hc
  · exact Or.inl ⟨di', u, hW', ⟨yc', hy', hR'⟩, hseg, hO⟩
  · exact Or.inr hc

end FlashVerify.Front.RunSt.QBlock
