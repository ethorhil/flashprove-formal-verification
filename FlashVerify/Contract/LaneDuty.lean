import FlashVerify.Contract.Compose

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT (12 Nov 2026, branch `draft/laneduty`): the join table as a Lean structure

**Not frozen.** A head start for the 4.4 session and the Fable review (design: docs/lane-notes/
sp1-duties-for-lanes.md section 3, docs/reviews/fable52-4-7-design.md sections 2–3; notes on this
draft: docs/lane-notes/laneduty-draft.md).

* `ChunkFwd` / `ChunkProd`: what one chunk proves, at the digest level (`B pub d s`: "digest `d`
  stands for state `s`"); no cell types in the composition.
* `JoinFrame`: what 4.4 owns: the block-cut layout (`Cells`, `sb`), the value law `Rel` (a
  **parameter** until the value law lands), the per-position facts `PosInv`, the chain-wide
  conjuncts `Keep`, the start predicate `Init`.
* `ArmCut k` / `BlockCut k`: the one cross-lane cut.
* `LaneDuty J k k'`: what one lane owes for the span of blocks `k … k'`.
* `FrontDuty`, `SpanPlan`, `Flat` (the flat chunk family and where each duty's chunks sit in it).
* `mainB_of_duties`: **proved** (no hypothesis beyond the duties, the layout facts of `Flat`, and
  the arm lemma `harm`).
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat

variable {nP nO : ℕ} {Q : SeqSpec}

/-! ## 1. Digest-level chunk specs -/

/-- A digest-level cut predicate: at public input `pub`, digest `d` stands for state `s`. -/
abbrev DigPred (nP nO : ℕ) (Q : SeqSpec) : Type :=
  PubIn nP nO (F P) → Digest32 (F P) → Q.σ → Prop

/-- **A forward chunk** from position `p` to `p'`: every state behind `digIn` is carried by the
sequence to a state behind `digOut`, or the cut hash collides. -/
def ChunkFwd (Bin Bout : DigPred nP nO Q) (p p' : ℕ) (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ s, Bin c.pub c.digIn s → (∃ s', Bout c.pub c.digOut s' ∧ Q.Segment p p' s s') ∨ Blake2bCollision

/-- **The producer chunk** (chunk 0): a start state for `pub`, carried from position `0` to `p'`,
behind `digOut`; or a collision. Its `digIn` is not read. -/
def ChunkProd (Init : PubIn nP nO (F P) → Q.σ → Prop) (Bout : DigPred nP nO Q) (p' : ℕ)
    (c : ChunkPub nP nO (F P)) : Prop :=
  (∃ s₀ s₁, Init c.pub s₀ ∧ Bout c.pub c.digOut s₁ ∧ Q.Segment 0 p' s₀ s₁) ∨ Blake2bCollision

/-! ## 2. The frame (4.4's) -/

/-- **The join frame** (owned by 4.4; the only file lanes do not edit). DRAFT: `Cells`/`sb` are
fields here because the arm layout does not exist yet; the plan is to fix them as constants and keep
only `Rel` abstract. -/
structure JoinFrame (nP nO : ℕ) (Q : SeqSpec) where
  /-- the block-cut cells (one flat layout for every block cut) -/
  Cells : TypeMap
  /-- their byte length -/
  L : ℕ
  /-- their byte form -/
  sb : StateBytes Cells L
  /-- the value law at block `k`: cells `x` stand for state `s` at public input `pub` -/
  Rel : ℕ → PubIn nP nO (F P) → Cells (F P) → Q.σ → Prop
  /-- per-position facts at block `k` (0 cells; the union of every lane's needs) -/
  PosInv : ℕ → Q.σ → Prop
  /-- chain-wide conjuncts (`ReqFit`, `failed = none`, the round counter, …) -/
  Keep : Q.σ → Prop
  /-- the start state of a public input -/
  Init : PubIn nP nO (F P) → Q.σ → Prop

variable (J : JoinFrame nP nO Q)

/-- **The arm cut** at block `k`: the digest is the hash of cells standing for the state. -/
def ArmCut (k : ℕ) : DigPred nP nO Q := fun pub d s =>
  ∃ x : J.Cells (F P), digestOf d = stateHash (J.sb.enc x) ∧ J.Rel k pub x s

/-- **A lane's exit** at block `k'`: the arm cut and the position facts. -/
def ExitCut (k : ℕ) : DigPred nP nO Q := fun pub d s => ArmCut J k pub d s ∧ J.PosInv k s

/-- **A block cut** (a lane's entry; the composition invariant): exit plus the chain-wide facts. -/
def BlockCut (k : ℕ) : DigPred nP nO Q := fun pub d s => ExitCut J k pub d s ∧ J.Keep s

/-- Cut `j` of a lane with `M` chunks over blocks `k … k'`: its entry, its exit, else its own
mid-cut predicate. -/
def cutP (k k' M : ℕ) (Mid : ℕ → DigPred nP nO Q) (j : ℕ) : DigPred nP nO Q :=
  if j = 0 then BlockCut J k else if j = M then ExitCut J k' else Mid j

/-! ## 3. Duties -/

/-- **What a lane owes for blocks `k … k'`** (`k' = k + 1` except fused spans): `M` chunks, its
own mid cuts, their positions (mid-block cuts are zero-step: `posAt j = k`), the chunk ensembles
with their soundness against the cut predicates, and the keeper of `Keep` across the span (spec
level, no circuits). -/
structure LaneDuty (k k' : ℕ) where
  M : ℕ
  hM : 0 < M
  Mid : ℕ → DigPred nP nO Q
  posAt : ℕ → ℕ
  pos0 : posAt 0 = k
  posM : posAt M = k'
  mono : ∀ i j, i ≤ j → j ≤ M → posAt i ≤ posAt j
  ens : Fin M → Ensemble (F P) (ChunkPub nP nO)
  fwd : ∀ (i : Fin M) (balance : Balance (F P)),
    (ens i).Soundness balance (fun _ _ => True)
      (ChunkFwd (cutP J k k' M Mid i.val) (cutP J k k' M Mid (i.val + 1)) (posAt i.val) (posAt (i.val + 1)))
  keeps : ∀ s s', J.PosInv k s → J.Keep s → Q.Segment k k' s s' → J.Keep s'

/-- **The front chunk** (chunk 0): produces the block cut at `k₀` from `Init`. -/
structure FrontDuty (k₀ : ℕ) where
  ens : Ensemble (F P) (ChunkPub nP nO)
  prod : ∀ balance : Balance (F P),
    ens.Soundness balance (fun _ _ => True) (ChunkProd J.Init (BlockCut J k₀) k₀)

/-- **The spans:** span `r < R` covers blocks `start r … start (r + 1)`; the last ends at `Q.len`.
(Positions `0 … start 0` are the front chunk's.) -/
structure SpanPlan (Q : SeqSpec) where
  R : ℕ
  start : ℕ → ℕ
  mono : ∀ r, r < R → start r ≤ start (r + 1)
  last : start R = Q.len

variable {J}

/-- **The flat chunk family** and where every duty's chunks sit in it: chunk `0` is the front's,
span `r`'s chunk `i` is flat chunk `off r + i`. DRAFT: a structure the export fills; a canonical
builder (`List`-based, symbolic) is open. -/
structure Flat {plan : SpanPlan Q} (front : FrontDuty J (plan.start 0))
    (duty : ∀ r : Fin plan.R, LaneDuty J (plan.start r.val) (plan.start (r.val + 1))) where
  N : ℕ
  ens : Fin N → Ensemble (F P) (ChunkPub nP nO)
  off : ℕ → ℕ
  off0 : off 0 = 1
  offS : ∀ r : Fin plan.R, off (r.val + 1) = off r.val + (duty r).M
  offR : off plan.R = N
  at0 : ∀ h : 0 < N, ens ⟨0, h⟩ = front.ens
  atD : ∀ (r : Fin plan.R) (i : Fin (duty r).M) (h : off r.val + i.val < N),
    ens ⟨off r.val + i.val, h⟩ = (duty r).ens i

/-! ## 4. Composition -/

/-- One lane's span composes: entry block cut to exit block cut, by its chunks and its keeper. -/
theorem span_run {k k' : ℕ} (D : LaneDuty J k k') (pub : PubIn nP nO (F P))
    (dg : ℕ → Digest32 (F P)) (base : ℕ)
    (h : ∀ i : Fin D.M, ChunkFwd (cutP J k k' D.M D.Mid i.val) (cutP J k k' D.M D.Mid (i.val + 1))
      (D.posAt i.val) (D.posAt (i.val + 1)) ⟨pub, dg (base + i.val), dg (base + i.val + 1)⟩)
    (s : Q.σ) (hs : BlockCut J k pub (dg base) s) :
    (∃ s', BlockCut J k' pub (dg (base + D.M)) s' ∧ Q.Segment k k' s s') ∨ Blake2bCollision := by
  have key : ∀ n, n ≤ D.M →
      (∃ s', cutP J k k' D.M D.Mid n pub (dg (base + n)) s' ∧ Q.Segment k (D.posAt n) s s') ∨
        Blake2bCollision := by
    intro n
    induction n with
    | zero =>
      intro _
      refine Or.inl ⟨s, ?_, ?_⟩
      · simp only [cutP, if_pos]; exact hs
      · rw [D.pos0]; exact Q.segment_refl k s
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨s1, hc1, hseg1⟩ | hc
      · rcases h ⟨n, by omega⟩ s1 hc1 with ⟨s2, hc2, hseg2⟩ | hc
        · refine Or.inl ⟨s2, hc2, ?_⟩
          have h0 : k ≤ D.posAt n := by
            have := D.mono 0 n (Nat.zero_le n) (by omega); rw [D.pos0] at this; exact this
          exact Q.segment_trans h0 (D.mono n (n + 1) (by omega) hn) hseg1 hseg2
        · exact Or.inr hc
      · exact Or.inr hc
  rcases key D.M le_rfl with ⟨s', hc, hseg⟩ | hc
  · have hM0 : D.M ≠ 0 := Nat.pos_iff_ne_zero.mp D.hM
    simp only [cutP, if_neg hM0, if_true] at hc
    rw [D.posM] at hseg
    exact Or.inl ⟨s', ⟨hc, D.keeps s s' hs.1.2 hs.2 hseg⟩, hseg⟩
  · exact Or.inr hc

theorem Flat.off_mono {plan : SpanPlan Q} {front : FrontDuty J (plan.start 0)}
    {duty : ∀ r : Fin plan.R, LaneDuty J (plan.start r.val) (plan.start (r.val + 1))}
    (fl : Flat front duty) : ∀ b a, a ≤ b → b ≤ plan.R → fl.off a ≤ fl.off b
  | 0, a, h, _ => by rw [Nat.le_zero.mp h]
  | b + 1, a, h, hb => by
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have h1 := fl.off_mono b a (by omega) (by omega)
      have h2 := fl.offS ⟨b, by omega⟩
      dsimp only at h2
      omega
    · rw [show a = b + 1 by omega]

/-- **THE JOIN THEOREM (DRAFT statement).** The front chunk, one duty per span, the flat layout,
and the arm lemma give `MainStatementB` for the flat family. Every per-lane obligation is a field
of a duty; neighbouring duties meet at `BlockCut` by type. -/
theorem mainB_of_duties (plan : SpanPlan Q) (front : FrontDuty J (plan.start 0))
    (duty : ∀ r : Fin plan.R, LaneDuty J (plan.start r.val) (plan.start (r.val + 1)))
    (fl : Flat front duty)
    (harm : ∀ pub s₀ d s, J.Init pub s₀ → BlockCut J Q.len pub d s → Q.Runs s₀ s →
      SoundSpec nP nO pub ∨ Blake2bCollision) :
    MainStatementB nP nO fl.ens := by
  intro balance pub digs heights hchain
  let dg : ℕ → Digest32 (F P) := fun j => if h : j < fl.N + 1 then digs ⟨j, h⟩ else digs 0
  have hst : ∀ j (hj : j < fl.N),
      (fl.ens ⟨j, hj⟩).Statement balance ⟨pub, dg j, dg (j + 1)⟩ (heights ⟨j, hj⟩) := by
    intro j hj
    have e1 : dg j = digs (Fin.castSucc ⟨j, hj⟩) := by
      simp only [dg, dif_pos (show j < fl.N + 1 by omega)]; rfl
    have e2 : dg (j + 1) = digs (Fin.succ ⟨j, hj⟩) := by
      simp only [dg, dif_pos (show j + 1 < fl.N + 1 by omega)]; rfl
    rw [e1, e2]
    exact hchain ⟨j, hj⟩
  have hNR : fl.off plan.R = fl.N := fl.offR
  have hN : 0 < fl.N := by
    have := fl.off_mono plan.R 0 (Nat.zero_le _) le_rfl
    rw [fl.off0] at this; omega
  -- the front
  have hprod : ChunkProd J.Init (BlockCut J (plan.start 0)) (plan.start 0)
      (⟨pub, dg 0, dg (0 + 1)⟩ : ChunkPub nP nO (F P)) := by
    have h0 := hst 0 hN
    rw [fl.at0 hN] at h0
    exact front.prod balance _ _ trivial h0
  -- the spans, by induction
  have inv : ∀ r, r ≤ plan.R →
      (∃ s₀ s, J.Init pub s₀ ∧ Q.Segment 0 (plan.start r) s₀ s ∧
        BlockCut J (plan.start r) pub (dg (fl.off r)) s) ∨ Blake2bCollision := by
    intro r
    induction r with
    | zero =>
      intro _
      rcases hprod with ⟨s₀, s₁, hI, hB, hseg⟩ | hc
      · refine Or.inl ⟨s₀, s₁, hI, hseg, ?_⟩
        rw [fl.off0]; exact hB
      · exact Or.inr hc
    | succ r ih =>
      intro hr
      rcases ih (by omega) with ⟨s₀, s, hI, hseg, hB⟩ | hc
      · have hoffS := fl.offS ⟨r, by omega⟩
        dsimp only at hoffS
        have hle : fl.off (r + 1) ≤ fl.N := hNR ▸ fl.off_mono plan.R (r + 1) hr le_rfl
        have hch : ∀ i : Fin (duty ⟨r, by omega⟩).M,
            ChunkFwd (cutP J (plan.start r) (plan.start (r + 1)) (duty ⟨r, by omega⟩).M
                (duty ⟨r, by omega⟩).Mid i.val)
              (cutP J (plan.start r) (plan.start (r + 1)) (duty ⟨r, by omega⟩).M
                (duty ⟨r, by omega⟩).Mid (i.val + 1))
              ((duty ⟨r, by omega⟩).posAt i.val) ((duty ⟨r, by omega⟩).posAt (i.val + 1))
              ⟨pub, dg (fl.off r + i.val), dg (fl.off r + i.val + 1)⟩ := by
          intro i
          have hj : fl.off r + i.val < fl.N := by have := i.isLt; omega
          have h1 := hst _ hj
          rw [fl.atD ⟨r, by omega⟩ i hj] at h1
          exact (duty ⟨r, by omega⟩).fwd i balance _ _ trivial h1
        rcases span_run (duty ⟨r, by omega⟩) pub dg (fl.off r) hch s hB with ⟨s', hB', hseg'⟩ | hc
        · refine Or.inl ⟨s₀, s', hI, ?_, ?_⟩
          · exact Q.segment_trans (Nat.zero_le _) (plan.mono r (by omega)) hseg hseg'
          · rw [hoffS]; exact hB'
        · exact Or.inr hc
      · exact Or.inr hc
  rcases inv plan.R le_rfl with ⟨s₀, s, hI, hseg, hB⟩ | hc
  · rw [plan.last] at hseg hB
    exact harm pub s₀ _ s hI hB hseg
  · exact Or.inr hc

end FlashVerify.Contract.Join
