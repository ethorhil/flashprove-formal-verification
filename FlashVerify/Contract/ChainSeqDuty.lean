import FlashVerify.Contract.ChainSeq
import FlashVerify.Contract.LaneBnd

/-!
# A built mini-instance: one block of `L_c` as a `JoinB.Duty` with a zero-step mid cut

The rule "a new cross-lane relation ships with one small built instance" for `ChainSeq.lean`:
`blockDuty` is a two-chunk duty over one block `k … k+1` of any sequence `L` (in particular
`L_c = chainSeq K lab ft bs`, `blockDutyLc₁` at chain 1): chunk 0 goes from the entry `Bnd k` to the
lane's mid cut `mf.cut j₀` without moving (`posAt 0 = posAt 1 = k`), chunk 1 ends the block
(`posAt 2 = k + 1`). It makes no fact (`Facts.ofList []`) and keeps `Keep` by a hypothesis. The
chunks' soundness is taken as hypotheses in exactly the form of the `fwd` field, so the instance is
generic in the ensembles (and in `ChunkFwd`'s collision disjunct). `blockDuty_fwd_of_local`
shows a lane how chunk 1's `ChunkFwd` comes from `MidFrame.fwd_end` (local run to the block's end
plus the lane's whole-step lemma).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Contract.ChainSeq

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd)
open FlashVerify.Contract.JoinB (BFrame Facts Bnd dcut Duty)

variable {nP nO : ℕ} {L Lloc : SeqSpec}

/-- Positions of the two chunks: `k, k, k + 1`. -/
def pos2 (k : ℕ) (i : ℕ) : ℕ := if i < 2 then k else k + 1

/-- **The mini duty**: one block, an entry chunk to the mid cut `j₀` (zero steps), an end chunk. -/
def blockDuty (B : BFrame nP nO L) (mf : MidFrame nP nO L Lloc) (j₀ k : ℕ) (Out : L.σ → Prop)
    (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B (Facts.ofList []) k) (mf.cut j₀) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut j₀) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hkeep : ∀ s s', B.Keep s → L.Segment k (k + 1) s s' → B.Keep s') :
    Duty B (Facts.ofList []) k (k + 1) where
  M := 2
  hM := by omega
  Mid := fun _ => mf.cut j₀
  Out := Out
  posAt := pos2 k
  pos0 := rfl
  posM := rfl
  mono := by
    intro i j hij hj
    unfold pos2
    split_ifs <;> omega
  ens := fun i => if i.val = 0 then e₀ else e₁
  fwd := by
    intro i balance
    match i with
    | ⟨0, _⟩ => exact h₀ balance
    | ⟨1, _⟩ => exact h₁ balance
  keeps := fun s s' _ hK hseg => hkeep s s' hK hseg
  makes := by
    intro i
    exact absurd i.2 (by simp)

/-- **The end chunk's `ChunkFwd` from the lane's local facts** (`MidFrame.fwd_end` with the
collision exit unfolded by `ChunkFwd`). -/
theorem blockDuty_fwd_of_local (mf : MidFrame nP nO L Lloc) {j₀ k : ℕ} (hj : j₀ ≤ Lloc.len)
    {Done : Lloc.σ → L.σ → Prop} (hW : mf.WholeStep k Done) (Bout : DigPred nP nO L)
    (c : ChunkPub nP nO (F P))
    (hloc : ∀ x t s, mf.W c.pub c.digIn x → mf.Frame x s → mf.Rel x t →
      (∃ t' s', Lloc.Segment j₀ Lloc.len t t' ∧ Done t' s' ∧ Bout c.pub c.digOut s') ∨
        Blake2bCollision) :
    ChunkFwd (mf.cut j₀) Bout k (k + 1) c :=
  mf.fwd_end hj hW hloc

/-- **At chain 1** (`Lc₁`, the proof arm's state `(F.S₁ × ChainCarry) × Arm.RunCtx`; only the
static `K` is a parameter, the per-proof context is in the state): the same duty over `L_c`. -/
abbrev blockDutyLc₁ {Xi : Type} (F : VerifiableInference.Desc.FileDescription Xi)
    (K : Arm.BCfg) (lab : ℕ) (B : BFrame nP nO (Lc₁ F K lab))
    (mf : MidFrame nP nO (Lc₁ F K lab) Lloc) (j₀ k : ℕ) (Out : (Lc₁ F K lab).σ → Prop)
    (e₀ e₁ : Ensemble (_root_.F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B (Facts.ofList []) k) (mf.cut j₀) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut j₀) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hkeep : ∀ s s', B.Keep s → (Lc₁ F K lab).Segment k (k + 1) s s' → B.Keep s') :
    Duty B (Facts.ofList []) k (k + 1) :=
  blockDuty B mf j₀ k Out e₀ e₁ h₀ h₁ hkeep

/-- The mini duty over `L_c` is a sound span (`Duty.sound`). -/
theorem blockDutyLc₁_sound {Xi : Type} (F : VerifiableInference.Desc.FileDescription Xi)
    (K : Arm.BCfg) (lab : ℕ) (B : BFrame nP nO (Lc₁ F K lab))
    (mf : MidFrame nP nO (Lc₁ F K lab) Lloc) (j₀ k : ℕ) (Out : (Lc₁ F K lab).σ → Prop)
    (e₀ e₁ : Ensemble (_root_.F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B (Facts.ofList []) k) (mf.cut j₀) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut j₀) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hkeep : ∀ s s', B.Keep s → (Lc₁ F K lab).Segment k (k + 1) s s' → B.Keep s') :
    JoinB.SpanSound B (Facts.ofList []) k (k + 1)
      (blockDutyLc₁ F K lab B mf j₀ k Out e₀ e₁ h₀ h₁ hkeep).Acc :=
  (blockDutyLc₁ F K lab B mf j₀ k Out e₀ e₁ h₀ h₁ hkeep).sound

end FlashVerify.Contract.ChainSeq
