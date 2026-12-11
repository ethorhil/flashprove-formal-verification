import FlashVerify.Contract.ChainSeqDuty

/-!
# K12-DUTY, generic part: an `N`-chunk duty for ONE block of `L` with zero-step mid cuts

4.4's `blockDuty` (`ChainSeqDuty.lean`) has two chunks. A K12 block has `N` chunks (its stage
chunks and the BASE chunk), all inside ONE block `k … k+1` of `L_c`. This file is generic in `L`,
`Lloc` and the frame:

* positions `posN N k i = k` for `i < N`, `k + 1` at `N` (every chunk but the last is zero-step);
* cuts: entry `Bnd k`, mid `mf.cut (cp.pos j)` (4.4's `MidFrame.cut` at the local cut `cp.pos j` of
  `cp : Cuts Lloc N`), exit `ArmCut (k+1) ∧ Out`;
* each chunk's obligation in **local framed form** `LocFwd` (the lane's chunk law: records behind
  `digIn` that frame `s` and stand for `t` go to records behind `digOut` framing the same `s`,
  standing for `t'`, with `Lloc.Segment (cp.pos i) (cp.pos (i+1)) t t'`; the last also `Fin`);
* three block-level ties, as named premises: `EntryTie` (the arm cut `Bnd k` gives a record that
  frames `s` and stands for `init s`), `ExitTie` (the last record, passing `Fin` after the whole
  local run, gives the arm cut at `k+1`), and `WholeStepS` (the lane's whole-step lemma).

`WholeStepS` differs from 4.4's `MidFrame.WholeStep` in one point: its `Done` also sees the block's
start state `s` (`Done s t s'`). A seat's `leave` (K12: `Block.inside enter (kind i) leave`) builds
the end state from `s` and the inner end state, so `Done t s'` alone cannot fix `s'`.
`WholeStep` is the special case `Done s t s' := D t s'` (`wholeStepS_of_wholeStep`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Prox.K12DutyGen

open FlashVerify.Contract FlashVerify.Contract.ChainSeq
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd)
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty)

variable {nP nO : ℕ} {L Lloc : SeqSpec}

/-- Positions of `N` chunks inside one block: `k` before the last chunk's end, `k + 1` after. -/
def posN (N k i : ℕ) : ℕ := if i < N then k else k + 1

/-- **A chunk's local framed law** (forward form, collision exit). -/
def LocFwd (mf : MidFrame nP nO L Lloc) (Fn : PubIn nP nO (F P) → mf.X → Prop) (j j' : ℕ)
    (last : Prop) (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ x t s, mf.W c.pub c.digIn x → mf.Frame x s → mf.Rel x t →
    (∃ x' t', mf.W c.pub c.digOut x' ∧ mf.Frame x' s ∧ mf.Rel x' t' ∧ Lloc.Segment j j' t t' ∧
      (last → Fn c.pub x')) ∨ Blake2bCollision

/-- **Entry tie**: the arm's boundary record at `k` yields a record framing `s` that stands for
the local start `init s`. -/
def EntryTie (B : BFrame nP nO L) (Fs : Facts L) (k : ℕ) (mf : MidFrame nP nO L Lloc) : Prop :=
  ∀ pub d s, Bnd B Fs k pub d s →
    (∃ x, mf.W pub d x ∧ mf.Frame x s ∧ mf.Rel x (mf.init s)) ∨ Blake2bCollision

/-- **Whole-step lemma, start-state form**: a whole local run from `init s` to `t` with
`Done s t s'` is one step of `L` at `k`. -/
def WholeStepS (mf : MidFrame nP nO L Lloc) (k : ℕ) (Done : L.σ → Lloc.σ → L.σ → Prop) : Prop :=
  ∀ s t s', Lloc.Segment 0 Lloc.len (mf.init s) t → Done s t s' → L.Segment k (k + 1) s s'

theorem wholeStepS_of_wholeStep (mf : MidFrame nP nO L Lloc) {k : ℕ}
    {D : Lloc.σ → L.σ → Prop} (h : mf.WholeStep k D) :
    WholeStepS mf k (fun _ t s' => D t s') :=
  fun s t s' hseg hd => h s t s' hseg hd

/-- **Exit tie**: the last record (behind `d`, framing `s`, standing for `t` reached by the whole
local run, passing `Fn`) gives the end state `s'` with `Done s t s'`, the arm cut at `k + 1` and
the lane's `Out`. -/
def ExitTie (B : BFrame nP nO L) (k : ℕ) (mf : MidFrame nP nO L Lloc)
    (Fn : PubIn nP nO (F P) → mf.X → Prop) (Out : L.σ → Prop)
    (Done : L.σ → Lloc.σ → L.σ → Prop) : Prop :=
  ∀ pub d x t s, mf.W pub d x → mf.Frame x s → mf.Rel x t → Fn pub x →
    Lloc.Segment 0 Lloc.len (mf.init s) t →
    (∃ s', Done s t s' ∧ B.ArmCut (k + 1) pub d s' ∧ Out s') ∨ Blake2bCollision

/-- Soundness is monotone in the spec. -/
theorem soundness_mono {e : Ensemble (F P) (ChunkPub nP nO)} {balance : Balance (F P)}
    {S S' : ChunkPub nP nO (F P) → Prop} (h : e.Soundness balance (fun _ _ => True) S)
    (himp : ∀ c, S c → S' c) : e.Soundness balance (fun _ _ => True) S' :=
  fun c hts ha hs => himp c (h c hts ha hs)

/-- Two soundness facts of one ensemble give the conjunction. -/
theorem soundness_and {e : Ensemble (F P) (ChunkPub nP nO)} {balance : Balance (F P)}
    {S S' : ChunkPub nP nO (F P) → Prop} (h : e.Soundness balance (fun _ _ => True) S)
    (h' : e.Soundness balance (fun _ _ => True) S') :
    e.Soundness balance (fun _ _ => True) (fun c => S c ∧ S' c) :=
  fun c hts ha hs => ⟨h c hts ha hs, h' c hts ha hs⟩

section Chunk

variable (B : BFrame nP nO L) (Fs : Facts L) (mf : MidFrame nP nO L Lloc) {N : ℕ}
  (cp : Cuts Lloc N) (k : ℕ) (Fn : PubIn nP nO (F P) → mf.X → Prop) (Out : L.σ → Prop)
  (Done : L.σ → Lloc.σ → L.σ → Prop)

/-- The cut family of the `N`-chunk block duty. -/
abbrev cutN : ℕ → DigPred nP nO L :=
  dcut B Fs k (k + 1) N (fun j => mf.cut (cp.pos j)) Out

/-- **Chunk `i` of the block** (`i < N`): its local framed law, with the entry tie (chunk 0) and the
exit tie plus whole-step lemma (chunk `N - 1`), is its `ChunkFwd` between the duty's cuts. -/
theorem chunkFwd_of_loc (hE : EntryTie B Fs k mf) (hW : WholeStepS mf k Done)
    (hX : ExitTie B k mf Fn Out Done) (i : ℕ) (hi : i < N) (c : ChunkPub nP nO (F P))
    (h : LocFwd mf Fn (cp.pos i) (cp.pos (i + 1)) (i + 1 = N) c) :
    ChunkFwd (cutN B Fs mf cp k Out i) (cutN B Fs mf cp k Out (i + 1))
      (posN N k i) (posN N k (i + 1)) c := by
  intro s hs
  have hin : mf.cut (cp.pos i) c.pub c.digIn s ∨ Blake2bCollision := by
    by_cases h0 : i = 0
    · subst h0
      have hb : Bnd B Fs k c.pub c.digIn s := by
        simpa [cutN, dcut] using hs
      rcases hE _ _ _ hb with ⟨x, hWx, hF, hR⟩ | hc
      · left; rw [cp.zero]; exact mf.cut_start x hWx hF hR
      · exact Or.inr hc
    · have hs' := hs
      simp only [cutN, dcut, if_neg h0, if_neg (show i ≠ N by omega)] at hs'
      exact Or.inl hs'
  rcases hin with ⟨x, t, hWx, hF, hR, hseg⟩ | hc
  · have hpi : posN N k i = k := if_pos hi
    rcases h x t s hWx hF hR with ⟨x', t', hW', hF', hR', hseg', hfin⟩ | hc
    · have hseg2 := Lloc.segment_trans (Nat.zero_le _) (cp.mono i hi) hseg hseg'
      by_cases hN : i + 1 = N
      · have hlast : cp.pos (i + 1) = Lloc.len := by rw [hN]; exact cp.last
        rw [hlast] at hseg2
        rcases hX c.pub c.digOut x' t' s hW' hF' hR' (hfin hN) hseg2 with
          ⟨s', hD, hA, hO⟩ | hc
        · refine Or.inl ⟨s', ?_, ?_⟩
          · simp only [cutN, dcut, if_neg (show i + 1 ≠ 0 by omega), if_pos hN]
            exact ⟨hA, hO⟩
          · rw [hpi, show posN N k (i + 1) = k + 1 from if_neg (by omega)]
            exact hW s t' s' hseg2 hD
        · exact Or.inr hc
      · refine Or.inl ⟨s, ?_, ?_⟩
        · simp only [cutN, dcut, if_neg (show i + 1 ≠ 0 by omega), if_neg hN]
          exact ⟨x', t', hW', hF', hR', hseg2⟩
        · rw [hpi, show posN N k (i + 1) = k from if_pos (by omega)]
          exact L.segment_refl k s
    · exact Or.inr hc
  · exact Or.inr hc

/-- **The `N`-chunk block duty** `k … k+1`. Chunk soundness in local framed form (`hens`); the
ties `hE`, `hW`, `hX`; `Keep` by `hkeep`; the facts made in the span (`made = k + 1`) by `hmakes`. -/
def blockDutyN (hN : 0 < N) (hE : EntryTie B Fs k mf) (hW : WholeStepS mf k Done)
    (hX : ExitTie B k mf Fn Out Done) (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (hens : ∀ (i : Fin N) (balance : Balance (F P)), (ens i).Soundness balance (fun _ _ => True)
      (LocFwd mf Fn (cp.pos i.val) (cp.pos (i.val + 1)) (i.val + 1 = N)))
    (hkeep : ∀ s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → Out s' →
      (Fs.fact i).made = k + 1 → k + 1 ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    Duty B Fs k (k + 1) where
  M := N
  hM := hN
  Mid := fun j => mf.cut (cp.pos j)
  Out := Out
  posAt := posN N k
  pos0 := if_pos hN
  posM := if_neg (Nat.lt_irrefl N)
  mono := by
    intro i j hij hj
    unfold posN
    split_ifs <;> omega
  ens := ens
  fwd := by
    intro i balance
    exact soundness_mono (hens i balance)
      (fun c h => chunkFwd_of_loc B Fs mf cp k Fn Out Done hE hW hX i.val i.isLt c h)
  keeps := fun s s' hI hK hseg => hkeep s s' hI hK hseg
  makes := fun i s s' hI hK hseg hO hm hm' hu =>
    hmakes i s s' hI hK hseg hO (by omega) hu

end Chunk

end FlashVerify.Lane.Prox.K12DutyGen
