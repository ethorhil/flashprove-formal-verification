import FlashVerify.Contract.LaneFrameLift

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A whole-run duty with its own entry and exit chunks (Layers; interface change 2)

`Duty.ofFramedConv`: like `Duty.ofFramed`, but the entry and exit bridges are chunks of their own
instead of implications: `ensIn` carries the run's entry record `Bnd k` to the lane's framed entry
cells at whole block `k` (`hsIn`), `ensOut` carries the framed exit cells at `k'` to the arm cut
(`hsOut`). Both convert at one position (`k … k` and `k' … k'`). So `M = N + 2`: chunk `0` is
`ensIn`, chunk `i + 1` the wrapped chunk `ens i` (`i < N`), chunk `N + 1` is `ensOut`.
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty chunkFwd_mono)

variable {nP nO : ℕ} {Q L : SeqSpec}

/-- Cut positions of `Duty.ofFramedConv`: cut `0` and cut `1` at `wpos 0`, cut `j + 1` at
`wpos j` (`j ≤ N`), cut `N + 2` at `wpos N`. -/
def convPos (wpos : ℕ → ℕ) (N j : ℕ) : ℕ := wpos (min (j - 1) N)

theorem convPos_eq (wpos : ℕ → ℕ) {N j m : ℕ} (h : min (j - 1) N = m) :
    convPos wpos N j = wpos m := by
  rw [convPos, h]

/-- Chunks of `Duty.ofFramedConv`: `ensIn`, then `ens 0 … ens (N - 1)`, then `ensOut`. -/
def convEns {N : ℕ} (ensIn ensOut : Ensemble (F P) (ChunkPub nP nO))
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (i : Fin (N + 2)) :
    Ensemble (F P) (ChunkPub nP nO) :=
  if _h0 : i.val = 0 then ensIn else if h : i.val - 1 < N then ens ⟨i.val - 1, h⟩ else ensOut

theorem convEns_zero {N : ℕ} (ensIn ensOut : Ensemble (F P) (ChunkPub nP nO))
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) :
    convEns ensIn ensOut ens 0 = ensIn := dif_pos rfl

theorem convEns_succ {N : ℕ} (ensIn ensOut : Ensemble (F P) (ChunkPub nP nO))
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (i : Fin N) :
    convEns ensIn ensOut ens i.castSucc.succ = ens i := by
  have h0 : (i.castSucc.succ : Fin (N + 2)).val ≠ 0 := Nat.succ_ne_zero _
  have h : (i.castSucc.succ : Fin (N + 2)).val - 1 < N := i.isLt
  rw [convEns, dif_neg h0, dif_pos h]
  exact congrArg ens (Fin.ext (by simp))

theorem convEns_last {N : ℕ} (ensIn ensOut : Ensemble (F P) (ChunkPub nP nO))
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) :
    convEns ensIn ensOut ens (Fin.last (N + 1)) = ensOut := by
  have h0 : (Fin.last (N + 1)).val ≠ 0 := Nat.succ_ne_zero _
  have h : ¬ (Fin.last (N + 1)).val - 1 < N := by simp
  rw [convEns, dif_neg h0, dif_neg h]

/-- `ChunkFwd` up to weaker entry, stronger exit and equal positions. -/
theorem chunkFwd_congr {Bin Bin' Bout Bout' : DigPred nP nO Q} {p p' q q' : ℕ}
    {c : ChunkPub nP nO (F P)} (hi : ∀ pub d s, Bin' pub d s → Bin pub d s)
    (ho : ∀ pub d s, Bout pub d s → Bout' pub d s) (hp : p = p') (hq : q = q')
    (h : ChunkFwd Bin Bout p q c) : ChunkFwd Bin' Bout' p' q' c := by
  subst hp hq; exact chunkFwd_mono hi ho h

/-- **A whole-run `Duty` from one lane's wrapped chunks plus an entry and an exit conversion chunk.**
Mid cut `j + 1` (`j ≤ N`): the framed cut cells at whole block `wpos j`, local position
`cuts.pos j`. Chunk `0` (`ensIn`, at `k … k`) carries `Bnd k` to the framed entry cells; chunk
`i + 1` is the wrapped chunk `ens i`; chunk `N + 1` (`ensOut`, at `k' … k'`) carries the framed exit
cells to the arm cut. `Out := True`. -/
def Duty.ofFramedConv {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} (ℓ : Lens Q L)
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
      (ChunkFwd (Bnd Bq Fq k) (liftAt ℓ k (cuts.pos 0) (cellsB (frameRel R sb bf) frameSb)) k k))
    (hsOut : ∀ balance : Balance (F P), ensOut.Soundness balance (fun _ _ => True)
      (ChunkFwd (liftAt ℓ k' (cuts.pos N) (cellsB (frameRel R sb bf) frameSb))
        (fun pub d s => Bq.ArmCut k' pub d s ∧ True) k' k'))
    (keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s')
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' where
  M := N + 2
  hM := Nat.succ_pos _
  Mid j := liftAt ℓ (wpos (j - 1)) (cuts.pos (j - 1)) (cellsB (frameRel R sb bf) frameSb)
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
      have hl := chunkFwd_liftAt ℓ hmono (le_trans hlo hk)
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

section
variable {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} (ℓ : Lens Q L)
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
      (ChunkFwd (Bnd Bq Fq k) (liftAt ℓ k (cuts.pos 0) (cellsB (frameRel R sb bf) frameSb)) k k))
    (hsOut : ∀ balance : Balance (F P), ensOut.Soundness balance (fun _ _ => True)
      (ChunkFwd (liftAt ℓ k' (cuts.pos N) (cellsB (frameRel R sb bf) frameSb))
        (fun pub d s => Bq.ArmCut k' pub d s ∧ True) k' k'))
    (keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s')
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s')

/-- `Duty.ofFramedConv` has `N + 2` chunks. -/
theorem Duty.ofFramedConv_M :
    (Duty.ofFramedConv ℓ hmono R sb bf cuts ens StartW FinishW hsound wpos wpos0 wposN wmono hwpos
      hlo hhi ensIn ensOut hsIn hsOut keeps makes).M = N + 2 := rfl

/-- `Duty.ofFramedConv`'s chunk `i + 1` is the wrapped chunk `ens i`. -/
theorem Duty.ofFramedConv_ens (i : Fin N) :
    (Duty.ofFramedConv ℓ hmono R sb bf cuts ens StartW FinishW hsound wpos wpos0 wposN wmono hwpos
      hlo hhi ensIn ensOut hsIn hsOut keeps makes).ens i.castSucc.succ = ens i :=
  convEns_succ ensIn ensOut ens i

/-- `Duty.ofFramedConv`'s chunk `0` is the entry chunk `ensIn`. -/
theorem Duty.ofFramedConv_ens_zero :
    (Duty.ofFramedConv ℓ hmono R sb bf cuts ens StartW FinishW hsound wpos wpos0 wposN wmono hwpos
      hlo hhi ensIn ensOut hsIn hsOut keeps makes).ens (0 : Fin (N + 2)) = ensIn :=
  convEns_zero ensIn ensOut ens

/-- `Duty.ofFramedConv`'s chunk `N + 1` is the exit chunk `ensOut`. -/
theorem Duty.ofFramedConv_ens_last :
    (Duty.ofFramedConv ℓ hmono R sb bf cuts ens StartW FinishW hsound wpos wpos0 wposN wmono hwpos
      hlo hhi ensIn ensOut hsIn hsOut keeps makes).ens (Fin.last (N + 1)) = ensOut :=
  convEns_last ensIn ensOut ens

end

end FlashVerify.Contract.Join

