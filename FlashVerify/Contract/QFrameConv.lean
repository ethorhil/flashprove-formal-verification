import FlashVerify.Contract.QLens
import FlashVerify.Contract.LaneFrameConv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The frame-wrapper route through `Q`'s chain lenses (run stack P4: the hwrap bridge, converter template)

**The question (ruling 120, plan P4).** `JoinB.LiftQData` (`QLens.lean`) lifts a chain duty to `Q` with
wrapper chunks sound for `WrapsStmt W (D.ens i)` (`hwrap`). Nothing produces those: a lane's framed
chunks come from `ChunkVmM.MKind.frame_soundness` (`Pilot/ChunkVmFrameKind.lean`), whose spec is
`ChunkSpecR (frameRel R sb bf) (frameCuts cuts) …` (cells and frame handle under ONE digest, no inner
ensemble, no `W`). On `main` the framed route to a whole-run duty is `Join.Duty.ofFramedConv`
(`LaneFrameConv.lean`; `Duty.ofFramed` is marked SUPERSEDED by it), but it needs a TOTAL
`Join.Lens`, and `Q`'s chain lenses are phase-conditioned `QLens`es (`get` is junk outside the
phase, so `Join.Lens.inj` fails).

**The answer here.** No `WrapsStmt` bridge: port the framed route to `QLens`.
* `liftAtQ ℓ k j B`: `liftAt` plus the phase `ℓ.Ph s`.
* `chunkFwd_liftAtQ`: a framed forward chunk `j … j'` is a whole forward chunk `k … k'`, from the
  derived segment law `QLens.law` (which needs the phase at the entry) and `ph_put` (phase at the exit).
* `Duty.ofFramedConvQ`: `Join.Duty.ofFramedConv` with those two swapped in. The entry/exit conversion
  chunks (`hsIn`/`hsOut`) are the lane's class (a) obligations, as on `main`; against `QFrame.qB` the
  exit converter writes `cutQ`'s wrapped cut and the entry converter opens it.

So a chain lane (Layers' K5, Prox K12, Batch K10, Enc K2) whose chunks are `MKind.frame` kinds gets
its `Q` duty from `Duty.ofFramedConvQ`, never from `LiftQData`.
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty chunkFwd_mono segment_split QLens)

variable {nP nO : ℕ} {Q L : SeqSpec}

/-- **A framed cut predicate at whole block `k`, local position `j`, through a `QLens`**: `liftAt`
with the chain's phase. -/
def liftAtQ (ℓ : QLens Q L) (k j : ℕ) (B : DigPred nP nO (withFrame L ℓ.Fr)) : DigPred nP nO Q :=
  fun pub d s => ℓ.Ph s ∧ ∃ t : L.σ, B pub d ((t, ℓ.frame s) : (withFrame L ℓ.Fr).σ) ∧
    L.Segment (ℓ.lpos k) j (ℓ.get s) t

theorem liftAtQ_self (ℓ : QLens Q L) (k : ℕ) (B : DigPred nP nO (withFrame L ℓ.Fr))
    (pub : PubIn nP nO (F P)) (d : Digest32 (F P)) (s : Q.σ) :
    liftAtQ ℓ k (ℓ.lpos k) B pub d s ↔
      ℓ.Ph s ∧ B pub d ((ℓ.get s, ℓ.frame s) : (withFrame L ℓ.Fr).σ) := by
  constructor
  · rintro ⟨hPh, t, hB, hseg⟩
    exact ⟨hPh, by rwa [JoinB.segment_self hseg]⟩
  · rintro ⟨hPh, h⟩
    exact ⟨hPh, ℓ.get s, h, SeqSpec.segment_refl L _ _⟩

/-- **A framed forward chunk is a whole forward chunk through a `QLens`**: frame fixed
(`withFrame_segment`), the local segments joined and split at `ℓ.lpos k'`, the whole segment from
`QLens.law` under the entry's phase; the exit's phase from `ph_put`. -/
theorem chunkFwd_liftAtQ (ℓ : QLens Q L) (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    {k k' j j' : ℕ} (hlo : ℓ.lo ≤ k) (hkk : k ≤ k') (hhi : k' ≤ ℓ.hi) (hj : ℓ.lpos k ≤ j)
    (hjj : j ≤ j') (hj' : ℓ.lpos k' ≤ j') {B B' : DigPred nP nO (withFrame L ℓ.Fr)}
    {c : ChunkPub nP nO (F P)} (h : ChunkFwd (Q := withFrame L ℓ.Fr) B B' j j' c) :
    ChunkFwd (liftAtQ ℓ k j B) (liftAtQ ℓ k' j' B') k k' c := by
  rintro s ⟨hPh, t, hB, hseg⟩
  rcases h (t, ℓ.frame s) hB with ⟨⟨t'', f''⟩, hB', hseg'⟩ | hc
  · obtain ⟨hl, rfl⟩ := withFrame_segment.mp hseg'
    have hall := SeqSpec.segment_trans L hj hjj hseg hl
    obtain ⟨u, hu1, hu2⟩ := segment_split (hmono k k' hkk) hj' hall
    refine Or.inl ⟨ℓ.put s u, ⟨ℓ.ph_put s u, t'', ?_, ?_⟩, ℓ.law k k' s u hlo hkk hhi hPh hu1⟩
    · rw [ℓ.frame_put]; exact hB'
    · rw [ℓ.get_put]; exact hu2
  · exact Or.inr hc

/-- **`Duty.ofFramedConv` through a phase-conditioned lens** (`QLens`, a chain of `Q`). Text and proof
are `Join.Duty.ofFramedConv`'s with `liftAt`/`chunkFwd_liftAt` replaced by their `Q` versions; the
entry conversion chunk `ensIn` must also give the chain's phase (in `liftAtQ`), which `Bnd` carries
as `phaseFact`.

**A whole-run `Duty` from one lane's wrapped chunks plus an entry and an exit conversion chunk.**
Mid cut `j + 1` (`j ≤ N`): the framed cut cells at whole block `wpos j`, local position
`cuts.pos j`. Chunk `0` (`ensIn`, at `k … k`) carries `Bnd k` to the framed entry cells; chunk
`i + 1` is the wrapped chunk `ens i`; chunk `N + 1` (`ensOut`, at `k' … k'`) carries the framed exit
cells to the arm cut. `Out := True`. -/
def Duty.ofFramedConvQ {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} (ℓ : QLens Q L)
    (hmono : ∀ p p', p ≤ p' → ℓ.lpos p ≤ ℓ.lpos p')
    (R : StateRelR L.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) (bf : Ledger.BlobFor ℓ.Fr)
    {N : ℕ} (cuts : Cuts L N)
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (StartW FinishW : PubIn nP nO (F P) → FrameCells (F P) → Prop)
    (hsound : ∀ (i : Fin N) (balance : Balance (F P)),
      (ens i).Soundness balance (fun _ _ => True)
        (ChunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW FinishW i.succ))
    (wpos : ℕ → ℕ) (wpos0 : wpos 0 = k) (wposN : wpos N = k')
    (wmono : ∀ i j, i ≤ j → j ≤ N → wpos i ≤ wpos j)
    (hwpos : ∀ i, i ≤ N → ℓ.lpos (wpos i) ≤ cuts.pos i)
    (hlo : ℓ.lo ≤ k) (hhi : k' ≤ ℓ.hi)
    (ensIn ensOut : Ensemble (F P) (ChunkPub nP nO))
    (hsIn : ∀ balance : Balance (F P), ensIn.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd Bq Fq k) (liftAtQ ℓ k (cuts.pos 0) (cellsB (frameRel R sb bf) frameSb)) k k))
    (hsOut : ∀ balance : Balance (F P), ensOut.Soundness balance (fun _ _ => True)
      (ChunkFwd (liftAtQ ℓ k' (cuts.pos N) (cellsB (frameRel R sb bf) frameSb))
        (fun pub d s => Bq.ArmCut k' pub d s ∧ True) k' k'))
    (keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s')
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' where
  M := N + 2
  hM := Nat.succ_pos _
  Mid j := liftAtQ ℓ (wpos (j - 1)) (cuts.pos (j - 1)) (cellsB (frameRel R sb bf) frameSb)
  Out _ := True
  posAt := convPos wpos N
  pos0 := (convPos_eq wpos (by omega)).trans wpos0
  posM := (convPos_eq wpos (by omega)).trans wposN
  mono i j hij hj := by
    rw [convPos, convPos]
    exact wmono _ _ (by omega) (by omega)
  ens := convEns ensIn ensOut ens
  fwd i balance := by
    by_cases h0 : i.val = 0
    · -- the entry chunk `k … k`
      rw [show i = 0 from Fin.ext h0, convEns_zero]
      intro c hts ha hst
      have hs := hsIn balance c hts ha hst
      refine chunkFwd_congr ?_ ?_ ?_ ?_ hs
      · intro pub d s h
        simpa only [Fin.val_zero, dcut, if_pos rfl] using h
      · intro pub d s h
        have h1 : (0 : Fin (N + 2)).val + 1 ≠ 0 := Nat.succ_ne_zero _
        have h2 : (0 : Fin (N + 2)).val + 1 ≠ N + 2 := by simp
        simp only [dcut, if_neg h1, if_neg h2]
        rw [show (0 : Fin (N + 2)).val + 1 - 1 = 0 by simp, wpos0]
        exact h
      · exact ((convPos_eq wpos (by simp)).trans wpos0).symm
      · exact ((convPos_eq wpos (by simp)).trans wpos0).symm
    by_cases hN : i.val - 1 < N
    · -- a wrapped chunk
      set j : Fin N := ⟨i.val - 1, hN⟩ with hj
      have hi : i = j.castSucc.succ := Fin.ext (by simp [hj]; omega)
      rw [hi, convEns_succ]
      intro c hts ha hst
      have hs := hsound j balance c hts ha hst
      have h1 : ChunkFwd (Q := withFrame L ℓ.Fr) (cellsB (frameRel R sb bf) frameSb)
          (cellsB (frameRel R sb bf) frameSb) (cuts.pos j.val) (cuts.pos (j.val + 1)) c :=
        chunkFwd_of_chunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW FinishW j.succ c
          hs
      have hk : k ≤ wpos j.val := by
        have := wmono 0 j.val (Nat.zero_le _) (Nat.le_of_lt j.isLt); rwa [wpos0] at this
      have hk' : wpos (j.val + 1) ≤ k' := by
        have := wmono (j.val + 1) N j.isLt le_rfl; rwa [wposN] at this
      have hl := chunkFwd_liftAtQ ℓ hmono (le_trans hlo hk)
        (wmono j.val (j.val + 1) (Nat.le_succ _) j.isLt) (le_trans hk' hhi)
        (hwpos j.val (Nat.le_of_lt j.isLt)) (cuts.mono j.val j.isLt) (hwpos (j.val + 1) j.isLt) h1
      have ev : (j.castSucc.succ : Fin (N + 2)).val = j.val + 1 := rfl
      refine chunkFwd_congr ?_ ?_ ?_ ?_ hl
      · intro pub d s h
        have e1 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have e2 : j.val + 1 ≠ N + 2 := by omega
        rw [ev] at h
        simp only [dcut, if_neg e1, if_neg e2, Nat.add_sub_cancel] at h
        exact h
      · intro pub d s h
        have e1 : j.val + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
        have e2 : j.val + 1 + 1 ≠ N + 2 := by omega
        rw [ev]
        simp only [dcut, if_neg e1, if_neg e2, Nat.add_sub_cancel]
        exact h
      · rw [ev]; exact (convPos_eq wpos (by omega)).symm
      · rw [ev]; exact (convPos_eq wpos (by omega)).symm
    · -- the exit chunk `k' … k'`
      have hi : i = Fin.last (N + 1) := Fin.ext (by simp; omega)
      rw [hi, convEns_last]
      intro c hts ha hst
      have hs := hsOut balance c hts ha hst
      have ev : (Fin.last (N + 1)).val = N + 1 := rfl
      refine chunkFwd_congr ?_ ?_ ?_ ?_ hs
      · intro pub d s h
        have e1 : N + 1 ≠ 0 := Nat.succ_ne_zero _
        have e2 : N + 1 ≠ N + 2 := by omega
        rw [ev] at h
        simp only [dcut, if_neg e1, if_neg e2, Nat.add_sub_cancel] at h
        rw [wposN] at h
        exact h
      · intro pub d s h
        have e1 : N + 1 + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [ev]
        simp only [dcut, if_neg e1]
        exact h
      · rw [ev]; exact ((convPos_eq wpos (by omega)).trans wposN).symm
      · rw [ev]; exact ((convPos_eq wpos (by omega)).trans wposN).symm
  keeps := keeps
  makes i s s' h1 h2 h3 _ := makes i s s' h1 h2 h3

end FlashVerify.Contract.Join
