import FlashVerify.Contract.LaneFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The frame wrapper lifted to the whole run (Layers; 4.7 review task 7, items 4 and 5)

The whole run `Q` is block-level; a lane's local positions may be finer, so a mid-block cut of a
lane sits at one whole position (a block `k`) and a local position `j` past the block's start.

4. `liftAt ℓ k j B`: a whole state `s` stands behind digest `d` at block `k`, local position `j`, if
   the lane's part `ℓ.get s`, run on from `ℓ.lpos k` to `j`, gives a state `t` with `B` on
   `(t, ℓ.frame s)`. `liftAt_self`: at `j = ℓ.lpos k` it is `B` on `(ℓ.get s, ℓ.frame s)`.
   `chunkFwd_liftAt`: a framed forward chunk `j … j'` is a whole forward chunk `k … k'`.
5. `Duty.ofFramed`: a whole-run `Duty` from the wrapped chunk ensembles of one lane (sound for
   `ChunkSpecR` of `frameRel` on the shifted cuts `frameCuts`), its whole cut positions `wpos`, the
   entry/exit bridges `hin`/`hout`, `keeps` and `makes`; `Out := True`. Replaces the abstract
   `LiftData`/`WrapsStmt` of `LaneBnd.lean` §11.
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty chunkFwd_mono segment_split
  segment_self)

variable {nP nO : ℕ} {Q L : SeqSpec}

/-! ## 4. The block lens lift -/

/-- **A framed cut predicate at whole block `k`, local position `j`.** -/
def liftAt (ℓ : Lens Q L) (k j : ℕ) (B : DigPred nP nO (withFrame L ℓ.Fr)) : DigPred nP nO Q :=
  fun pub d s => ∃ t : L.σ, B pub d ((t, ℓ.frame s) : (withFrame L ℓ.Fr).σ) ∧
    L.Segment (ℓ.lpos k) j (ℓ.get s) t

theorem liftAt_self (ℓ : Lens Q L) (k : ℕ) (B : DigPred nP nO (withFrame L ℓ.Fr))
    (pub : PubIn nP nO (F P)) (d : Digest32 (F P)) (s : Q.σ) :
    liftAt ℓ k (ℓ.lpos k) B pub d s ↔
      B pub d ((ℓ.get s, ℓ.frame s) : (withFrame L ℓ.Fr).σ) := by
  constructor
  · rintro ⟨t, hB, hseg⟩
    rwa [segment_self hseg]
  · intro h
    exact ⟨ℓ.get s, h, SeqSpec.segment_refl L _ _⟩

/-- **A framed forward chunk is a whole forward chunk**: frame fixed (`withFrame_segment`), the
local segments concatenated and split at `ℓ.lpos k'`, the whole segment from the lens law. -/
theorem chunkFwd_liftAt (ℓ : Lens Q L) (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    {k k' j j' : ℕ} (hlo : ℓ.lo ≤ k) (hkk : k ≤ k') (hhi : k' ≤ ℓ.hi) (hj : ℓ.lpos k ≤ j)
    (hjj : j ≤ j') (hj' : ℓ.lpos k' ≤ j') {B B' : DigPred nP nO (withFrame L ℓ.Fr)}
    {c : ChunkPub nP nO (F P)} (h : ChunkFwd (Q := withFrame L ℓ.Fr) B B' j j' c) :
    ChunkFwd (liftAt ℓ k j B) (liftAt ℓ k' j' B') k k' c := by
  rintro s ⟨t, hB, hseg⟩
  rcases h (t, ℓ.frame s) hB with ⟨⟨t'', f''⟩, hB', hseg'⟩ | hc
  · obtain ⟨hl, rfl⟩ := withFrame_segment.mp hseg'
    have hall := SeqSpec.segment_trans L hj hjj hseg hl
    obtain ⟨u, hu1, hu2⟩ := segment_split (hmono k k' hkk) hj' hall
    refine Or.inl ⟨ℓ.put s u, ⟨t'', ?_, ?_⟩, ℓ.law k k' s u hlo hkk hhi hu1⟩
    · rw [ℓ.frame_put]; exact hB'
    · rw [ℓ.get_put _ _ _ _ hu1]; exact hu2
  · exact Or.inr hc

/-! ## 5. A whole-run duty from wrapped chunks -/

/-- **A whole-run `Duty` from one lane's wrapped chunks.** Mid cut `j`: the framed cut cells at whole
block `wpos j`, local position `cuts.pos j`; chunk `i` is the wrapped chunk `ens i` (wrapped index
`i.succ`, so it owes no start clause). The run's entry record gives the lane's framed entry cells
(`hin`), its framed exit cells give the whole arm cut (`hout`).

**SUPERSEDED: use `Duty.ofFramedConv` (`Contract/LaneFrameConv.lean`).** Here `hin`/`hout` are premises, and
they are dischargeable only when the arm cut is the nested `framedCut` or through 4.4's `hin_of_embed`; against
the flat `cut₁`, `hin_forces_size` makes `hin` a dead end. `ofFramedConv` replaces them with entry/exit
converter chunks whose soundness is a class (a) obligation. Kept only because `ofFramedConv` reuses its parts. -/
def Duty.ofFramed {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} (ℓ : Lens Q L)
    (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    (R : StateRelR L.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) (bf : Ledger.BlobFor ℓ.Fr)
    {N : ℕ} (cuts : Cuts L N) (hN : 0 < N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (StartW FinishW : PubIn nP nO (F P) → FrameCells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True)
        (ChunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW FinishW i.succ))
    (wpos : ℕ → ℕ) (wpos0 : wpos 0 = k) (wposN : wpos N = k')
    (wmono : ∀ i j, i ≤ j → j ≤ N → wpos i ≤ wpos j)
    (hwpos : ∀ i, i ≤ N → ℓ.lpos (wpos i) ≤ cuts.pos i)
    (hlo : ℓ.lo ≤ k) (hhi : k' ≤ ℓ.hi)
    (hin : ∀ pub d s, Bnd Bq Fq k pub d s →
      liftAt ℓ k (cuts.pos 0) (cellsB (frameRel R sb bf) frameSb) pub d s)
    (hout : ∀ pub d s, liftAt ℓ k' (cuts.pos N) (cellsB (frameRel R sb bf) frameSb) pub d s →
      Bq.ArmCut k' pub d s)
    (keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s')
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' where
  M := N
  hM := hN
  Mid j := liftAt ℓ (wpos j) (cuts.pos j) (cellsB (frameRel R sb bf) frameSb)
  Out _ := True
  posAt := wpos
  pos0 := wpos0
  posM := wposN
  mono := wmono
  ens := ens
  fwd i balance := fun c hts ha hst => by
    have hs := hsound i balance c hts ha hst
    have h1 : ChunkFwd (Q := withFrame L ℓ.Fr) (cellsB (frameRel R sb bf) frameSb)
        (cellsB (frameRel R sb bf) frameSb) (cuts.pos i.val) (cuts.pos (i.val + 1)) c :=
      chunkFwd_of_chunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW FinishW i.succ c hs
    have hk : k ≤ wpos i.val := by
      have := wmono 0 i.val (Nat.zero_le _) (Nat.le_of_lt i.isLt); rwa [wpos0] at this
    have hk' : wpos (i.val + 1) ≤ k' := by
      have := wmono (i.val + 1) N i.isLt le_rfl; rwa [wposN] at this
    have hl := chunkFwd_liftAt ℓ hmono (le_trans hlo hk)
      (wmono i.val (i.val + 1) (Nat.le_succ _) i.isLt) (le_trans hk' hhi)
      (hwpos i.val (Nat.le_of_lt i.isLt)) (cuts.mono i.val i.isLt) (hwpos (i.val + 1) i.isLt) h1
    refine chunkFwd_mono ?_ ?_ hl
    · intro pub d s hs
      by_cases h0 : i.val = 0
      · simp only [dcut, if_pos h0] at hs ⊢
        rw [h0, wpos0]
        exact hin pub d s hs
      · have hM : i.val ≠ N := Nat.ne_of_lt i.isLt
        simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact hs
    · intro pub d s hs
      have h0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hM : i.val + 1 = N
      · simp only [dcut, if_neg h0, if_pos hM] at hs ⊢
        rw [hM, wposN] at hs
        exact ⟨hout pub d s hs, trivial⟩
      · simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact hs
  keeps := keeps
  makes i s s' h1 h2 h3 _ := makes i s s' h1 h2 h3

/-- `Duty.ofFramed`'s chunk `i` is the wrapped chunk `ens i`. -/
theorem Duty.ofFramed_ens {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} (ℓ : Lens Q L)
    (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    (R : StateRelR L.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) (bf : Ledger.BlobFor ℓ.Fr)
    {N : ℕ} (cuts : Cuts L N) (hN : 0 < N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (StartW FinishW : PubIn nP nO (F P) → FrameCells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True)
        (ChunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW FinishW i.succ))
    (wpos : ℕ → ℕ) (wpos0 : wpos 0 = k) (wposN : wpos N = k')
    (wmono : ∀ i j, i ≤ j → j ≤ N → wpos i ≤ wpos j)
    (hwpos : ∀ i, i ≤ N → ℓ.lpos (wpos i) ≤ cuts.pos i)
    (hlo : ℓ.lo ≤ k) (hhi : k' ≤ ℓ.hi)
    (hin : ∀ pub d s, Bnd Bq Fq k pub d s →
      liftAt ℓ k (cuts.pos 0) (cellsB (frameRel R sb bf) frameSb) pub d s)
    (hout : ∀ pub d s, liftAt ℓ k' (cuts.pos N) (cellsB (frameRel R sb bf) frameSb) pub d s →
      Bq.ArmCut k' pub d s)
    (keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s')
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s')
    (i : Fin N) :
    (Duty.ofFramed ℓ hmono R sb bf cuts hN ens StartW FinishW hsound wpos wpos0 wposN wmono hwpos
      hlo hhi hin hout keeps makes).ens i = ens i := rfl

end FlashVerify.Contract.Join
