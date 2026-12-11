import FlashVerify.Contract.LaneBnd

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Position facts and zero-step spans (contract §19.2 items 3 and 6)

Generic pieces on top of the frozen `LaneBnd.lean` (nothing there changes).

1. `posFact R k`: a position-dependent conjunct as a `Fact` with `made = used = k` (frame vacuous).
   `Facts.pos R` is the ℕ-indexed family; `Facts.inv_pos`: its `Inv k` is exactly `R k`.
2. `Facts.sum` (index `ι₁ ⊕ ι₂`), `Facts.withPos Fs R = Fs.sum (Facts.pos R)`, with `Inv` iff lemmas
   (`inv_sum`, `inv_withPos`, `inv_ofList`, `inv_ofList_withPos`).
3. `MakesFor B E Gs k k' Out`: `Duty.makes` literally, with the entry family `E` and the made family
   `Gs` apart (`Duty.makes : MakesFor B Fs Fs k k' D.Out`, `Duty.makes_eq`). `makesFor_withPos_iff`:
   making `Fs.withPos R` = making `Fs` plus `Out → k < k' → R k'`. `Duty.addPos` turns a duty over
   `Fs` into one over `Fs.withPos R` from that one extra obligation. Reader side: `Bnd.pos`,
   `Bnd.of_withPos`.
4. Zero-step: `accComp_refl_left/right` (`SpanSound.refl` is neutral for `Span.comp`), `makesFor_zero`
   (a zero-step span makes nothing), `SpanSound.zero_same` (a zero-step span changes nothing),
   `Duty.zeroStep` (a one-chunk `Duty k k`; a duty with no chunk is impossible: `hM : 0 < M`),
   `keeps_of_idStep` (an identity position step keeps `Keep`).
-/

namespace FlashVerify.Contract.JoinB

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd)

variable {nP nO : ℕ} {Q : SeqSpec}

/-! ## 1. Position facts -/

/-- **A position fact**: the conjunct `R k` at block `k`, made and read at `k` (frame vacuous). -/
def posFact (R : ℕ → Q.σ → Prop) (k : ℕ) : Fact Q where
  made := k
  used := k
  P := R k
  frame := fun _ _ _ h1 h2 _ _ => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl k)

/-- A position fact is live only at its own position. -/
theorem posFact_live (R : ℕ → Q.σ → Prop) {k j : ℕ} (h1 : (posFact R k).made ≤ j)
    (h2 : j ≤ (posFact R k).used) : j = k := by
  change k ≤ j at h1; change j ≤ k at h2; omega

/-- The ℕ-indexed family of position facts. -/
@[reducible] def Facts.pos (R : ℕ → Q.σ → Prop) : Facts Q := ⟨ℕ, posFact R⟩

theorem Facts.inv_pos {R : ℕ → Q.σ → Prop} {k : ℕ} {s : Q.σ} : (Facts.pos R).Inv k s ↔ R k s := by
  constructor
  · intro h; exact h k le_rfl le_rfl
  · intro h i hm hu
    have hik : i = k := by
      have h1 : (posFact R i).made ≤ k := hm
      have h2 : k ≤ (posFact R i).used := hu
      exact (le_antisymm h1 h2 : (posFact R i).made = k)
    subst hik; exact h

/-- One position fact alone: its `Inv j` is `R k` at `j = k`, vacuous elsewhere. -/
theorem Facts.inv_ofList_posFact {R : ℕ → Q.σ → Prop} {k j : ℕ} {s : Q.σ} :
    (Facts.ofList [posFact R k]).Inv j s ↔ (j = k → R k s) := by
  constructor
  · intro h hjk; subst hjk; exact h ⟨_, List.mem_singleton_self _⟩ le_rfl le_rfl
  · rintro h ⟨f, hf⟩ hm hu
    rw [List.mem_singleton] at hf; subst hf
    exact h (posFact_live R hm hu)

/-! ## 2. Sums of fact families -/

/-- Two fact families as one (index `ι₁ ⊕ ι₂`). -/
def Facts.sum (A C : Facts Q) : Facts Q := ⟨A.ι ⊕ C.ι, Sum.elim A.fact C.fact⟩

theorem Facts.inv_sum {A C : Facts Q} {k : ℕ} {s : Q.σ} :
    (A.sum C).Inv k s ↔ A.Inv k s ∧ C.Inv k s := by
  constructor
  · intro h; exact ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩
  · rintro ⟨hA, hC⟩ (i | i)
    · exact hA i
    · exact hC i

theorem Facts.inv_ofList {l : List (Fact Q)} {k : ℕ} {s : Q.σ} :
    (Facts.ofList l).Inv k s ↔ ∀ f ∈ l, f.made ≤ k → k ≤ f.used → f.P s := by
  constructor
  · intro h f hf; exact h ⟨f, hf⟩
  · rintro h ⟨f, hf⟩; exact h f hf

/-- Ordinary facts plus the position family `R`. -/
def Facts.withPos (Fs : Facts Q) (R : ℕ → Q.σ → Prop) : Facts Q := Fs.sum (Facts.pos R)

theorem Facts.inv_withPos {Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k : ℕ} {s : Q.σ} :
    (Fs.withPos R).Inv k s ↔ Fs.Inv k s ∧ R k s :=
  Facts.inv_sum.trans (and_congr Iff.rfl Facts.inv_pos)

theorem Facts.inv_ofList_withPos {l : List (Fact Q)} {R : ℕ → Q.σ → Prop} {k : ℕ} {s : Q.σ} :
    ((Facts.ofList l).withPos R).Inv k s ↔
      (∀ f ∈ l, f.made ≤ k → k ≤ f.used → f.P s) ∧ R k s :=
  Facts.inv_withPos.trans (and_congr Facts.inv_ofList Iff.rfl)

/-! ## 3. Makers and readers -/

/-- `Duty.makes`, literally, with the entry family `E` and the family `Gs` to make apart. -/
def MakesFor (B : BFrame nP nO Q) (E Gs : Facts Q) (k k' : ℕ) (Out : Q.σ → Prop) : Prop :=
  ∀ i s s', E.Inv k s → B.Keep s → Q.Segment k k' s s' → Out s' →
    k < (Gs.fact i).made → (Gs.fact i).made ≤ k' → k' ≤ (Gs.fact i).used → (Gs.fact i).P s'

variable {B : BFrame nP nO Q}

theorem Duty.makes_eq {Fs : Facts Q} {k k' : ℕ} (D : Duty B Fs k k') : MakesFor B Fs Fs k k' D.Out :=
  D.makes

/-- A stronger entry family keeps a maker obligation. -/
theorem MakesFor.entry_mono {E E' Gs : Facts Q} {k k' : ℕ} {Out : Q.σ → Prop}
    (hE : ∀ s, E'.Inv k s → E.Inv k s) (h : MakesFor B E Gs k k' Out) : MakesFor B E' Gs k k' Out :=
  fun i s s' hI => h i s s' (hE s hI)

theorem makesFor_sum_iff {E A C : Facts Q} {k k' : ℕ} {Out : Q.σ → Prop} :
    MakesFor B E (A.sum C) k k' Out ↔ MakesFor B E A k k' Out ∧ MakesFor B E C k k' Out := by
  constructor
  · intro h; exact ⟨fun i => h (Sum.inl i), fun i => h (Sum.inr i)⟩
  · rintro ⟨hA, hC⟩ (i | i)
    · exact hA i
    · exact hC i

/-- **Making the position family** at the span `k … k'` is exactly `R k'` at the exit (when `k < k'`). -/
theorem makesFor_pos_iff {E : Facts Q} {R : ℕ → Q.σ → Prop} {k k' : ℕ} {Out : Q.σ → Prop} :
    MakesFor B E (Facts.pos R) k k' Out ↔
      ∀ s s', E.Inv k s → B.Keep s → Q.Segment k k' s s' → Out s' → k < k' → R k' s' := by
  constructor
  · intro h s s' hI hK hseg hO hlt; exact h k' s s' hI hK hseg hO hlt le_rfl le_rfl
  · intro h j s s' hI hK hseg hO h1 h2 h3
    have hj : j = k' := by
      have e1 : ((Facts.pos R).fact j).made ≤ k' := h2
      have e2 : k' ≤ ((Facts.pos R).fact j).used := h3
      exact (le_antisymm e1 e2 : ((Facts.pos R).fact j).made = k')
    subst hj
    exact h s s' hI hK hseg hO h1

/-- **The maker lemma**: making `Fs.withPos R` = making `Fs` plus `Out → k < k' → R k'`. -/
theorem makesFor_withPos_iff {E Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k k' : ℕ} {Out : Q.σ → Prop} :
    MakesFor B E (Fs.withPos R) k k' Out ↔ MakesFor B E Fs k k' Out ∧
      ∀ s s', E.Inv k s → B.Keep s → Q.Segment k k' s s' → Out s' → k < k' → R k' s' :=
  makesFor_sum_iff.trans (and_congr Iff.rfl makesFor_pos_iff)

/-- **Reader side**: the entry record gives the position fact. -/
theorem Bnd.pos {Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k : ℕ} {pub : PubIn nP nO (F P)}
    {d : Digest32 (F P)} {s : Q.σ} (h : Bnd B (Fs.withPos R) k pub d s) : R k s :=
  (Facts.inv_withPos.mp h.2.1).2

theorem Bnd.of_withPos {Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k : ℕ} {pub : PubIn nP nO (F P)}
    {d : Digest32 (F P)} {s : Q.σ} (h : Bnd B (Fs.withPos R) k pub d s) : Bnd B Fs k pub d s :=
  ⟨h.1, (Facts.inv_withPos.mp h.2.1).1, h.2.2⟩

theorem dcut_withPos_le {Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k k' M : ℕ}
    {Mid : ℕ → DigPred nP nO Q} {Out : Q.σ → Prop} (j : ℕ) (pub : PubIn nP nO (F P))
    (d : Digest32 (F P)) (s : Q.σ) (h : dcut B (Fs.withPos R) k k' M Mid Out j pub d s) :
    dcut B Fs k k' M Mid Out j pub d s := by
  unfold dcut at h ⊢
  by_cases h0 : j = 0
  · rw [if_pos h0] at h ⊢; exact Bnd.of_withPos h
  · rw [if_neg h0] at h ⊢; exact h

theorem dcut_withPos_succ {Fs : Facts Q} {R : ℕ → Q.σ → Prop} {k k' M : ℕ}
    {Mid : ℕ → DigPred nP nO Q} {Out : Q.σ → Prop} (j : ℕ) :
    dcut B (Fs.withPos R) k k' M Mid Out (j + 1) = dcut B Fs k k' M Mid Out (j + 1) := by
  unfold dcut; rw [if_neg (Nat.succ_ne_zero j), if_neg (Nat.succ_ne_zero j)]

/-- **Add the position family to a duty**: same chunks, cuts and `Out`; the one new obligation is
`R k'` at the exit (it may read `R k` from the stronger entry). -/
def Duty.addPos {Fs : Facts Q} {k k' : ℕ} (R : ℕ → Q.σ → Prop) (D : Duty B Fs k k')
    (hP : ∀ s s', (Fs.withPos R).Inv k s → B.Keep s → Q.Segment k k' s s' → D.Out s' → k < k' →
      R k' s') : Duty B (Fs.withPos R) k k' where
  M := D.M
  hM := D.hM
  Mid := D.Mid
  Out := D.Out
  posAt := D.posAt
  pos0 := D.pos0
  posM := D.posM
  mono := D.mono
  ens := D.ens
  fwd i balance := fun c hts ha hst => by
    refine chunkFwd_mono ?_ ?_ (D.fwd i balance c hts ha hst)
    · exact dcut_withPos_le _
    · intro pub d s h; rw [dcut_withPos_succ]; exact h
  keeps s s' hI hK hseg := D.keeps s s' (Facts.inv_withPos.mp hI).1 hK hseg
  makes := makesFor_withPos_iff.mpr
    ⟨D.makes_eq.entry_mono (fun _ h => (Facts.inv_withPos.mp h).1), hP⟩

theorem Duty.addPos_acc {Fs : Facts Q} {k k' : ℕ} (R : ℕ → Q.σ → Prop) (D : Duty B Fs k k') hP :
    (D.addPos R hP).Acc = D.Acc := rfl

/-! ## 4. Zero-step spans (identity positions) -/

variable {Fs : Facts Q}

/-- `SpanSound.refl`'s acceptance is neutral for `Span.comp` (left). -/
theorem accComp_refl_left (A : SpanAcc nP nO) : AccComp (fun _ d d' => d = d') A = A := by
  funext pub d d''
  apply propext
  constructor
  · rintro ⟨_, rfl, h⟩; exact h
  · intro h; exact ⟨d, rfl, h⟩

theorem accComp_refl_right (A : SpanAcc nP nO) : AccComp A (fun _ d d' => d = d') = A := by
  funext pub d d''
  apply propext
  constructor
  · rintro ⟨_, h, rfl⟩; exact h
  · intro h; exact ⟨d'', h, rfl⟩

/-- Composing with a zero-step identity span gives back the same span (both sides). -/
theorem SpanSound.comp_refl_iff {k k' : ℕ} {A : SpanAcc nP nO} :
    (SpanSound B Fs k k' (AccComp (fun _ d d' => d = d') A) ↔ SpanSound B Fs k k' A) ∧
      (SpanSound B Fs k k' (AccComp A (fun _ d d' => d = d')) ↔ SpanSound B Fs k k' A) := by
  rw [accComp_refl_left, accComp_refl_right]; exact ⟨Iff.rfl, Iff.rfl⟩

/-- **A zero-step span makes nothing**: no fact has `k < made ≤ k`. -/
theorem makesFor_zero {E Gs : Facts Q} {k : ℕ} {Out : Q.σ → Prop} : MakesFor B E Gs k k Out :=
  fun _ _ _ _ _ _ _ h1 h2 _ => absurd (lt_of_lt_of_le h1 h2) (lt_irrefl k)

/-- **A zero-step span changes nothing**: the exit record holds of the entry state. -/
theorem SpanSound.zero_same {k : ℕ} {A : SpanAcc nP nO} (h : SpanSound B Fs k k A)
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)} {s : Q.σ} (ha : A pub d d')
    (hs : Bnd B Fs k pub d s) : Bnd B Fs k pub d' s ∨ Blake2bCollision := by
  rcases h.2 pub d d' ha s hs with ⟨s', hs', hseg⟩ | hc
  · rw [← segment_self hseg] at hs'; exact Or.inl hs'
  · exact Or.inr hc

theorem dcut_zero (Out : Q.σ → Prop) {k k' M : ℕ} {Mid : ℕ → DigPred nP nO Q} :
    dcut B Fs k k' M Mid Out 0 = Bnd B Fs k := by unfold dcut; rw [if_pos rfl]

theorem dcut_one (Out : Q.σ → Prop) {k k' : ℕ} {Mid : ℕ → DigPred nP nO Q} :
    dcut B Fs k k' 1 Mid Out 1 = fun pub d s => B.ArmCut k' pub d s ∧ Out s := by
  unfold dcut; rw [if_neg Nat.one_ne_zero, if_pos rfl]

/-- **The zero-step duty** (one chunk, all positions `k`): its chunk carries `Bnd k` to the arm cut
`ArmCut k` and `Out`; `keeps` and `makes` are free. A duty with no chunk cannot exist (`hM`). -/
def Duty.zeroStep {k : ℕ} (Out : Q.σ → Prop) (e : Ensemble (F P) (ChunkPub nP nO))
    (fwd : ∀ balance : Balance (F P), e.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (fun pub d s => B.ArmCut k pub d s ∧ Out s) k k)) :
    Duty B Fs k k where
  M := 1
  hM := Nat.one_pos
  Mid := fun _ => Bnd B Fs k
  Out := Out
  posAt := fun _ => k
  pos0 := rfl
  posM := rfl
  mono := fun _ _ _ _ => le_rfl
  ens := fun _ => e
  fwd i balance := fun c hts ha hst => by
    obtain ⟨iv, hi⟩ := i
    obtain rfl : iv = 0 := by omega
    refine chunkFwd_mono ?_ ?_ (fwd balance c hts ha hst)
    · intro pub d s h
      exact h
    · intro pub d s h
      exact h
  keeps s s' _ hK hseg := by rw [← segment_self hseg]; exact hK
  makes := makesFor_zero

/-- **An identity position step keeps `Keep`** (the `keeps` field of a duty over an identity
position `k … k+1`, F5's fix). -/
theorem keeps_of_idStep {k : ℕ} (hid : ∀ s s', Q.Segment k (k + 1) s s' → s' = s) :
    ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k (k + 1) s s' → B.Keep s' := by
  intro s s' _ hK hseg; rw [hid s s' hseg]; exact hK

end FlashVerify.Contract.JoinB
