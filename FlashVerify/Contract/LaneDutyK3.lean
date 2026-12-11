import FlashVerify.Contract.LaneDuty

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT: the first fit test of `LaneDuty` (K3-C skeleton)

Generic part (proved): a lane already proved in the `ChunkSpecR` form (one cell layout `R`, a
cut schedule `cuts`) gives a `LaneDuty` over the one-relation frame `frameOfR`, with every cut
(entry, mid, exit) the same predicate `cellsB` and zero position facts.

K3-C instance (not here, K3 is not on main): `lane/lookup`'s
`FlashVerify.Lane.Lookup.K3Chunk.ensemble_soundness` is `ChunkSpecR K3Chunk.R cuts K3Chunk.sb T3 T3 i`
for any cut schedule of `placeQ`, so `laneOfChunks (Q := placeQ lab shapes plan) K3Chunk.R
K3Chunk.sb Init cuts hN ens T3 T3 hsound` is the K3-C duty, where `ens i` is K3's chunk ensemble.
Open: K3's ensemble is `(K3Chunk.ens … balance).ensemble`, written with the balance check, while
`LaneDuty.ens` must not depend on it; check that `.ensemble` does not (or take it at one balance).
This instance spans the whole place as one "block" span `0 … Q.len` of the place's own `Q`; it does
not test the arm layout, the lens law or a block-level `Q`.
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat

variable {nP nO : ℕ} {Q : SeqSpec}

/-- One cell layout, one relation: the frame a single K lane has today (no position facts, no
chain-wide facts; `Rel` ignores the block and `pub`). -/
def frameOfR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L : ℕ} (sb : StateBytes R.Cells L)
    (Init : PubIn nP nO (F P) → Q.σ → Prop) : JoinFrame nP nO Q where
  Cells := R.Cells
  L := L
  sb := sb
  Rel _ _ x s := R.Rel x s
  PosInv _ _ := True
  Keep _ := True
  Init := Init

/-- Cells behind the digest stand for the state. -/
def cellsB {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L : ℕ} (sb : StateBytes R.Cells L) :
    DigPred nP nO Q :=
  fun _ d s => ∃ x, digestOf d = stateHash (sb.enc x) ∧ R.Rel x s

theorem cutP_frameOfR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L : ℕ}
    (sb : StateBytes R.Cells L) (Init : PubIn nP nO (F P) → Q.σ → Prop) (k k' M j : ℕ) :
    cutP (frameOfR R sb Init) k k' M (fun _ => cellsB R sb) j = cellsB R sb := by
  funext pub d s
  apply propext
  unfold cutP
  split_ifs <;> simp [BlockCut, ExitCut, ArmCut, frameOfR, cellsB]

/-- **The adapter** `ChunkSpecR → ChunkFwd` (its forward half; the `Start` half is not used). -/
theorem chunkFwd_of_chunkSpecR {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {N L : ℕ}
    (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (c : ChunkPub nP nO (F P)) (h : ChunkSpecR R cuts sb Start Finish i c) :
    ChunkFwd (cellsB R sb) (cellsB R sb) (cuts.pos i.val) (cuts.pos (i.val + 1)) c := by
  rintro s ⟨x, hd, hr⟩
  rcases h.2 x s hd hr with ⟨x', s', hd', hr', hseg, _⟩ | hc
  · exact Or.inl ⟨s', ⟨x', hd', hr'⟩, hseg⟩
  · exact Or.inr hc.toBlake2b

theorem Cuts.mono' {N : ℕ} (cuts : Cuts Q N) : ∀ j i, i ≤ j → j ≤ N → cuts.pos i ≤ cuts.pos j
  | 0, i, h, _ => by rw [Nat.le_zero.mp h]
  | j + 1, i, h, hj => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact le_trans (Cuts.mono' cuts j i (by omega) (by omega)) (cuts.mono j (by omega))
    · rw [show i = j + 1 by omega]

/-- **A `ChunkSpecR` lane as a `LaneDuty`** over its own `Q` (one span `0 … Q.len`). -/
def laneOfChunks {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {L : ℕ} (sb : StateBytes R.Cells L)
    (Init : PubIn nP nO (F P) → Q.σ → Prop) {N : ℕ} (cuts : Cuts Q N) (hN : 0 < N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i)) :
    LaneDuty (frameOfR R sb Init) 0 Q.len where
  M := N
  hM := hN
  Mid _ := cellsB R sb
  posAt := cuts.pos
  pos0 := cuts.zero
  posM := cuts.last
  mono i j hij hj := Cuts.mono' cuts j i hij hj
  ens := ens
  fwd i balance pubC heights ha hst := by
    rw [cutP_frameOfR, cutP_frameOfR]
    exact chunkFwd_of_chunkSpecR R cuts sb Start Finish i pubC (hsound i balance pubC heights ha hst)
  keeps _ _ _ _ _ := trivial

end FlashVerify.Contract.Join
