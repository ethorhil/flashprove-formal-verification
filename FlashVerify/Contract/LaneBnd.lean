import FlashVerify.Contract.LaneLens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# DRAFT (12 Nov 2026, branch `draft/laneduty`): one boundary record, set-once facts, `Span.comp`

**Not frozen.** The proposal of docs/lane-notes/p0-sp1-duties.md §2 (SP1's recursion verifier) as
a skeleton. Notes: docs/lane-notes/laneduty-draft.md ("One boundary record" section).

1. `BFrame`: the arm cut `ArmCut k` (**abstract**: a parameter until the arm layout lands; then
   `Join.ArmCut J k`), the chain-wide `Keep`, the start predicate `Init`.
2. `Fact`: a set-once fact, made at block `made`, read at `used`, carried untouched in between
   (`frame`, one block step at a time). `Facts`: an indexed family (a list or a family in the link
   index `j`); `Facts.Inv k`: every fact live at `k`. `Fact.frame_seg`, `Facts.carry`: proved.
3. `Bnd B Fs k := ArmCut k ∧ Fs.Inv k ∧ Keep`: **the one record at every block cut** (SP1's
   public-values record).
4. `Duty B Fs k k'`: what a lane fills (chunks, mid cuts, `keeps`, and `makes` for the facts made in
   its span only). `Duty.sound`: a duty's span is sound (`SpanSound`). Proved.
5. `Span.comp` (SP1's compress), proved once for all `k k' k''`; `SpanSound.fold`.
6. `mainB`: front + fold + `harm`, giving `SoundSpec ∨ Blake2bCollision`, over an abstract span
   count `R` (or an abstract block list, `mainB_list`); `FlatB` + `mainStatementB`: the flat chunk
   family gives `MainStatementB`. Nothing is evaluated.
7. The K3 → K6 `Handover` (`LaneLens.lean` §4) as one `Fact` (`Handover.factAt`): its frame from the
   lenses of the lanes in between (`recFixed_of_lenses`), made by K3's exit conjunct
   (`Handover.made_of_liftB`), read by K6 from `Bnd k₆` (`Handover.posInv_of_bnd`).
-/

namespace FlashVerify.Contract.JoinB

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd Lens Handover Wrap liftB K3LayOwes JoinFrame
  LaneDuty cutP CopiesHandle chunkFwd_lift)

variable {nP nO : ℕ} {Q : SeqSpec}

/-! ## 0. Segments split -/

theorem segment_self {k : ℕ} {s s' : Q.σ} (h : Q.Segment k k s s') : s = s' := by
  obtain ⟨ws, h⟩ := h
  rw [Nat.sub_self] at h
  exact Option.some.inj h

/-- **A segment splits** at any position in between. -/
theorem segment_split {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {x x'' : Q.σ}
    (h : Q.Segment k₁ k₃ x x'') : ∃ x', Q.Segment k₁ k₂ x x' ∧ Q.Segment k₂ k₃ x' x'' := by
  obtain ⟨ws, h⟩ := h
  rw [show k₃ - k₁ = (k₂ - k₁) + (k₃ - k₂) by omega, SeqSpec.runFrom_add] at h
  cases hm : Q.runFrom ws k₁ (k₂ - k₁) x with
  | none => rw [hm] at h; cases h
  | some x' =>
    rw [hm] at h
    refine ⟨x', ⟨ws, hm⟩, ws, ?_⟩
    have h' : Q.runFrom ws (k₁ + (k₂ - k₁)) (k₃ - k₂) x' = some x'' := h
    rwa [show k₁ + (k₂ - k₁) = k₂ by omega] at h'

/-! ## 1. The frame -/

/-- **The boundary frame** (4.4's). `ArmCut k` is abstract here: once the arm layout lands it is
`Join.ArmCut J k` (cells hashed to the digest, standing for the state by the value law). -/
structure BFrame (nP nO : ℕ) (Q : SeqSpec) where
  /-- the arm cut at block `k` (parameter) -/
  ArmCut : ℕ → DigPred nP nO Q
  /-- chain-wide conjuncts (`ReqFit`, `failed = none`, the round counter, …) -/
  Keep : Q.σ → Prop
  /-- the start state of a public input -/
  Init : PubIn nP nO (F P) → Q.σ → Prop

/-! ## 2. Set-once facts -/

/-- **A set-once fact** (SP1's `committed_value_digest`): made at block `made` (by the lane whose
span contains it), read at block `used`, and untouched by every block step in between (`frame`;
from the lens law "the rest is fixed", `recFixed_of_lenses`). `made`, `used` are terms in the link
index, never decided. -/
structure Fact (Q : SeqSpec) where
  made : ℕ
  used : ℕ
  P : Q.σ → Prop
  frame : ∀ k s s', made ≤ k → k < used → P s → Q.Segment k (k + 1) s s' → P s'

/-- **The facts** at the boundary: an indexed family (the producer-less premises, one entry each,
or a family in the link index). `Facts.ofList` for a plain list. -/
structure Facts (Q : SeqSpec) where
  ι : Type
  fact : ι → Fact Q

def Facts.ofList (l : List (Fact Q)) : Facts Q := ⟨{ f // f ∈ l }, Subtype.val⟩

/-- Every fact live at block `k` holds. -/
def Facts.Inv (Fs : Facts Q) (k : ℕ) (s : Q.σ) : Prop :=
  ∀ i, (Fs.fact i).made ≤ k → k ≤ (Fs.fact i).used → (Fs.fact i).P s

/-- A fact carried over `n` block steps inside `[made, used]`. -/
theorem Fact.frame_seg (f : Fact Q) : ∀ (n k : ℕ) (s s' : Q.σ), f.made ≤ k → k + n ≤ f.used →
    f.P s → Q.Segment k (k + n) s s' → f.P s'
  | 0, k, s, s', _, _, hp, hseg => by
    rw [Nat.add_zero] at hseg
    rw [← segment_self hseg]; exact hp
  | n + 1, k, s, s', hm, hu, hp, hseg => by
    obtain ⟨m, h1, h2⟩ := segment_split (Nat.le_add_right k n) (by omega) hseg
    have hpm := f.frame_seg n k s m hm (by omega) hp h1
    exact f.frame (k + n) m s' (by omega) (by omega) hpm (by rwa [← Nat.add_assoc] at h2)

/-- **Pass-through is free.** Facts live at `k'` are either carried from `k` by their frames or
made inside the span `k … k'` (`hmk`, the lane's only obligation). -/
theorem Facts.carry (Fs : Facts Q) {k k' : ℕ} (hk : k ≤ k') {s s' : Q.σ} (hI : Fs.Inv k s)
    (hseg : Q.Segment k k' s s')
    (hmk : ∀ i, k < (Fs.fact i).made → (Fs.fact i).made ≤ k' → k' ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Fs.Inv k' s' := by
  intro i hm hu
  rcases Nat.lt_or_ge k (Fs.fact i).made with h | h
  · exact hmk i h hm hu
  · refine (Fs.fact i).frame_seg (k' - k) k s s' h (by omega) (hI i h (by omega)) ?_
    rwa [show k + (k' - k) = k' by omega]

/-! ## 3. The boundary record -/

variable (B : BFrame nP nO Q) (Fs : Facts Q)

/-- **The one boundary record** at block `k`, the same for every lane. -/
def Bnd (k : ℕ) : DigPred nP nO Q := fun pub d s => B.ArmCut k pub d s ∧ Fs.Inv k s ∧ B.Keep s

/-- Cut `j` of a lane with `M` chunks over blocks `k … k'`: entry `Bnd k`; exit the arm cut and the
lane's own state facts `Out` (what its last chunk's checks prove: K3-lay's `FromK3Lay6`); else its
own mid cut. `Fs.Inv k'` and `Keep` at the exit come from the spec level (`Duty.sound`). -/
def dcut (k k' M : ℕ) (Mid : ℕ → DigPred nP nO Q) (Out : Q.σ → Prop) (j : ℕ) : DigPred nP nO Q :=
  if j = 0 then Bnd B Fs k else if j = M then fun pub d s => B.ArmCut k' pub d s ∧ Out s else Mid j

/-! ## 4. The duty record -/

/-- **What a lane fills for blocks `k … k'`.** Its chunks with their soundness against its cuts,
the keeper of `Keep`, and `makes`: only the facts made in its span (`k < made ≤ k'`); facts it does
not make pass through by their frames. -/
structure Duty (k k' : ℕ) where
  M : ℕ
  hM : 0 < M
  Mid : ℕ → DigPred nP nO Q
  Out : Q.σ → Prop
  posAt : ℕ → ℕ
  pos0 : posAt 0 = k
  posM : posAt M = k'
  mono : ∀ i j, i ≤ j → j ≤ M → posAt i ≤ posAt j
  ens : Fin M → Ensemble (F P) (ChunkPub nP nO)
  fwd : ∀ (i : Fin M) (balance : Balance (F P)),
    (ens i).Soundness balance (fun _ _ => True)
      (ChunkFwd (dcut B Fs k k' M Mid Out i.val) (dcut B Fs k k' M Mid Out (i.val + 1))
        (posAt i.val) (posAt (i.val + 1)))
  keeps : ∀ s s', Fs.Inv k s → B.Keep s → Q.Segment k k' s s' → B.Keep s'
  makes : ∀ i s s', Fs.Inv k s → B.Keep s → Q.Segment k k' s s' → Out s' →
    k < (Fs.fact i).made → (Fs.fact i).made ≤ k' → k' ≤ (Fs.fact i).used → (Fs.fact i).P s'

/-! ## 5. Spans and their composition -/

/-- What a span's chunks accepting from digest `d` to digest `d'` means (abstract). -/
abbrev SpanAcc (nP nO : ℕ) : Type := PubIn nP nO (F P) → Digest32 (F P) → Digest32 (F P) → Prop

/-- **A sound span** `k … k'`: acceptance carries `Bnd k` to `Bnd k'` (or a collision). Same
record in and out: spans compose into spans (SP1's reduce tree). -/
def SpanSound (k k' : ℕ) (A : SpanAcc nP nO) : Prop :=
  k ≤ k' ∧ ∀ pub d d', A pub d d' → ChunkFwd (Bnd B Fs k) (Bnd B Fs k') k k' ⟨pub, d, d'⟩

/-- Two spans' acceptance, meeting at one digest. -/
def AccComp (A₁ A₂ : SpanAcc nP nO) : SpanAcc nP nO := fun pub d d'' => ∃ d', A₁ pub d d' ∧ A₂ pub d' d''

variable {B Fs}

/-- **`Span.comp`** (SP1's compress), once for all `k k' k''`. -/
theorem Span.comp {k k' k'' : ℕ} {A₁ A₂ : SpanAcc nP nO} (h₁ : SpanSound B Fs k k' A₁)
    (h₂ : SpanSound B Fs k' k'' A₂) : SpanSound B Fs k k'' (AccComp A₁ A₂) := by
  refine ⟨le_trans h₁.1 h₂.1, ?_⟩
  rintro pub d d'' ⟨d', ha₁, ha₂⟩ s hs
  rcases h₁.2 pub d d' ha₁ s hs with ⟨s', hs', hseg⟩ | hc
  · rcases h₂.2 pub d' d'' ha₂ s' hs' with ⟨s'', hs'', hseg'⟩ | hc
    · exact Or.inl ⟨s'', hs'', Q.segment_trans h₁.1 h₂.1 hseg hseg'⟩
    · exact Or.inr hc
  · exact Or.inr hc

theorem SpanSound.refl (k : ℕ) : SpanSound B Fs k k (fun _ d d' => d = d') := by
  refine ⟨le_rfl, ?_⟩
  rintro pub d d' rfl s hs
  exact Or.inl ⟨s, hs, Q.segment_refl k s⟩

/-- A duty's acceptance: its `M` chunks accept along one digest chain from `d` to `d'`. -/
def Duty.Acc {k k' : ℕ} (D : Duty B Fs k k') : SpanAcc nP nO := fun pub d d' =>
  ∃ dg : ℕ → Digest32 (F P), dg 0 = d ∧ dg D.M = d' ∧
    ∀ i : Fin D.M, ∃ balance heights, (D.ens i).Statement balance ⟨pub, dg i.val, dg (i.val + 1)⟩ heights

/-- **A duty's span is sound.** Chunks carry the cuts; at the exit `Keep` comes from `keeps`, the
facts from `Facts.carry` (frames for the facts it does not make, `makes` for the rest). -/
theorem Duty.sound {k k' : ℕ} (D : Duty B Fs k k') : SpanSound B Fs k k' D.Acc := by
  have hkk : k ≤ k' := by
    have := D.mono 0 D.M (Nat.zero_le _) le_rfl; rwa [D.pos0, D.posM] at this
  refine ⟨hkk, ?_⟩
  rintro pub d d' ⟨dg, h0, hMd, hch⟩ s hs
  have hfw : ∀ i : Fin D.M, ChunkFwd (dcut B Fs k k' D.M D.Mid D.Out i.val)
      (dcut B Fs k k' D.M D.Mid D.Out (i.val + 1)) (D.posAt i.val) (D.posAt (i.val + 1))
      ⟨pub, dg i.val, dg (i.val + 1)⟩ := by
    intro i
    obtain ⟨bal, hts, hst⟩ := hch i
    exact D.fwd i bal _ _ trivial hst
  have key : ∀ n, n ≤ D.M →
      (∃ s', dcut B Fs k k' D.M D.Mid D.Out n pub (dg n) s' ∧ Q.Segment k (D.posAt n) s s') ∨
        Blake2bCollision := by
    intro n
    induction n with
    | zero =>
      intro _
      refine Or.inl ⟨s, ?_, ?_⟩
      · simp only [dcut, if_pos]; rw [h0]; exact hs
      · rw [D.pos0]; exact Q.segment_refl k s
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨s1, hc1, hseg1⟩ | hc
      · rcases hfw ⟨n, by omega⟩ s1 hc1 with ⟨s2, hc2, hseg2⟩ | hc
        · refine Or.inl ⟨s2, hc2, ?_⟩
          have h0' : k ≤ D.posAt n := by
            have := D.mono 0 n (Nat.zero_le n) (by omega); rwa [D.pos0] at this
          exact Q.segment_trans h0' (D.mono n (n + 1) (by omega) hn) hseg1 hseg2
        · exact Or.inr hc
      · exact Or.inr hc
  rcases key D.M le_rfl with ⟨s', hc, hseg⟩ | hc
  · have hM0 : D.M ≠ 0 := Nat.pos_iff_ne_zero.mp D.hM
    simp only [dcut, if_neg hM0, if_true] at hc
    rw [D.posM] at hseg
    rw [hMd] at hc
    refine Or.inl ⟨s', ⟨hc.1, ?_, D.keeps s s' hs.2.1 hs.2.2 hseg⟩, hseg⟩
    exact Fs.carry hkk hs.2.1 hseg
      (fun i h1 h2 h3 => D.makes i s s' hs.2.1 hs.2.2 hseg hc.2 h1 h2 h3)
  · exact Or.inr hc

/-! ## 6. `mainB`: front, fold, `harm` -/

/-- **The front** (chunk 0): produces `Bnd k₀` from `Init`; it owns every fact live at `k₀`
(the ends own the boundary). -/
structure Front (B : BFrame nP nO Q) (Fs : Facts Q) (k₀ : ℕ) where
  Acc : PubIn nP nO (F P) → Digest32 (F P) → Prop
  prod : ∀ pub d, Acc pub d →
    (∃ s₀ s₁, B.Init pub s₀ ∧ Bnd B Fs k₀ pub d s₁ ∧ Q.Segment 0 k₀ s₀ s₁) ∨ Blake2bCollision

/-- The first `r` spans' acceptance, folded by `AccComp`. -/
def AccFold (acc : ℕ → SpanAcc nP nO) : ℕ → SpanAcc nP nO
  | 0 => fun _ d d' => d = d'
  | r + 1 => AccComp (AccFold acc r) (acc r)

/-- **Fold `Span.comp`** over spans `0 … R`. -/
theorem SpanSound.fold (start : ℕ → ℕ) (acc : ℕ → SpanAcc nP nO) (R : ℕ)
    (sp : ∀ r, r < R → SpanSound B Fs (start r) (start (r + 1)) (acc r)) :
    ∀ r, r ≤ R → SpanSound B Fs (start 0) (start r) (AccFold acc r)
  | 0, _ => SpanSound.refl _
  | r + 1, h => Span.comp (SpanSound.fold start acc R sp r (by omega)) (sp r (by omega))

/-- **`mainB`** (Acc level): the front, the fold of the spans, and the arm lemma `harm` at
`Bnd Q.len`: the verifier accepts, or a collision. `R`, `start` abstract. -/
theorem mainB (start : ℕ → ℕ) (acc : ℕ → SpanAcc nP nO) (R : ℕ) (front : Front B Fs (start 0))
    (sp : ∀ r, r < R → SpanSound B Fs (start r) (start (r + 1)) (acc r)) (hlast : start R = Q.len)
    (harm : ∀ pub s₀ d s, B.Init pub s₀ → Bnd B Fs Q.len pub d s → Q.Runs s₀ s →
      SoundSpec nP nO pub ∨ Blake2bCollision)
    {pub : PubIn nP nO (F P)} {d₀ d : Digest32 (F P)} (hf : front.Acc pub d₀)
    (ha : AccFold acc R pub d₀ d) : SoundSpec nP nO pub ∨ Blake2bCollision := by
  rcases front.prod pub d₀ hf with ⟨s₀, s₁, hI, hB, hseg⟩ | hc
  · have hR := SpanSound.fold start acc R sp R le_rfl
    rcases hR.2 pub d₀ d ha s₁ hB with ⟨s, hs, hseg'⟩ | hc
    · have hrun := Q.segment_trans (Nat.zero_le _) hR.1 hseg hseg'
      rw [hlast] at hs hrun
      exact harm pub s₀ d s hI hs hrun
    · exact Or.inr hc
  · exact Or.inr hc

/-- `mainB` over an **abstract block list** `bl` (never evaluated): span `r` is `bl[r]`'s. -/
theorem mainB_list {β : Type} (bl : List β) (start : ℕ → ℕ) (accOf : ℕ → β → SpanAcc nP nO)
    (front : Front B Fs (start 0))
    (sp : ∀ r (h : r < bl.length), SpanSound B Fs (start r) (start (r + 1)) (accOf r bl[r]))
    (hlast : start bl.length = Q.len)
    (harm : ∀ pub s₀ d s, B.Init pub s₀ → Bnd B Fs Q.len pub d s → Q.Runs s₀ s →
      SoundSpec nP nO pub ∨ Blake2bCollision)
    {pub : PubIn nP nO (F P)} {d₀ d : Digest32 (F P)} (hf : front.Acc pub d₀)
    (ha : AccFold (fun r => match bl[r]? with | some b => accOf r b | none => fun _ _ _ => False)
      bl.length pub d₀ d) : SoundSpec nP nO pub ∨ Blake2bCollision := by
  refine mainB start _ bl.length front (fun r hr => ?_) hlast harm hf ha
  simp only [List.getElem?_eq_getElem hr]
  exact sp r hr

/-! ## 7. The flat chunk family -/

/-- **Where each span's chunks sit** in the flat family `ens`: chunk `0` is the front's, span `r`
is chunks `off r … off (r + 1) - 1`. Each span's acceptance follows from its chunks' statements. -/
structure FlatB {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (R : ℕ)
    (facc : PubIn nP nO (F P) → Digest32 (F P) → Prop) (acc : ℕ → SpanAcc nP nO) where
  off : ℕ → ℕ
  off0 : off 0 = 1
  mono : ∀ r, r < R → off r ≤ off (r + 1)
  offR : off R = N
  front : ∀ (h : 0 < N) balance pub d₀ d₁ heights,
    (ens ⟨0, h⟩).Statement balance ⟨pub, d₀, d₁⟩ heights → facc pub d₁
  span : ∀ r, r < R → ∀ balance pub (dg : ℕ → Digest32 (F P)) (hts : ℕ → List ℕ),
    (∀ j (h : j < N), off r ≤ j → j < off (r + 1) →
      (ens ⟨j, h⟩).Statement balance ⟨pub, dg j, dg (j + 1)⟩ (hts j)) →
    acc r pub (dg (off r)) (dg (off (r + 1)))

theorem FlatB.off_le {N : ℕ} {ens : Fin N → Ensemble (F P) (ChunkPub nP nO)} {R : ℕ}
    {facc : PubIn nP nO (F P) → Digest32 (F P) → Prop} {acc : ℕ → SpanAcc nP nO}
    (fl : FlatB ens R facc acc) : ∀ r, r ≤ R → fl.off r ≤ N
  | r, h => by
    have : ∀ n, r + n ≤ R → fl.off r ≤ fl.off (r + n) := by
      intro n
      induction n with
      | zero => intro _; exact le_rfl
      | succ n ih => intro hn; exact le_trans (ih (by omega)) (fl.mono (r + n) (by omega))
    have := this (R - r) (by omega)
    rwa [show r + (R - r) = R by omega, fl.offR] at this

/-- **A duty's chunks in the flat family** give its acceptance (the `span` field of `FlatB`). -/
theorem Duty.acc_of_flat {k k' : ℕ} (D : Duty B Fs k k') {N : ℕ}
    (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (o : ℕ) (hN : o + D.M ≤ N)
    (hens : ∀ (i : Fin D.M) (h : o + i.val < N), ens ⟨o + i.val, h⟩ = D.ens i)
    (balance : Balance (F P)) (pub : PubIn nP nO (F P)) (dg : ℕ → Digest32 (F P))
    (hts : ℕ → List ℕ)
    (hst : ∀ j (h : j < N), o ≤ j → j < o + D.M →
      (ens ⟨j, h⟩).Statement balance ⟨pub, dg j, dg (j + 1)⟩ (hts j)) :
    D.Acc pub (dg o) (dg (o + D.M)) := by
  refine ⟨fun i => dg (o + i), rfl, rfl, fun i => ⟨balance, hts (o + i.val), ?_⟩⟩
  have h := hst (o + i.val) (by have := i.isLt; omega) (by omega) (by have := i.isLt; omega)
  rw [hens i] at h
  exact h

/-- **The main statement, form B,** for the flat family: front, spans, `harm`. -/
theorem mainStatementB {N : ℕ} (ens : Fin N → Ensemble (F P) (ChunkPub nP nO)) (start : ℕ → ℕ)
    (acc : ℕ → SpanAcc nP nO) (R : ℕ) (front : Front B Fs (start 0))
    (fl : FlatB ens R front.Acc acc)
    (sp : ∀ r, r < R → SpanSound B Fs (start r) (start (r + 1)) (acc r)) (hlast : start R = Q.len)
    (harm : ∀ pub s₀ d s, B.Init pub s₀ → Bnd B Fs Q.len pub d s → Q.Runs s₀ s →
      SoundSpec nP nO pub ∨ Blake2bCollision) :
    MainStatementB nP nO ens := by
  intro balance pub digs heights hchain
  let dg : ℕ → Digest32 (F P) := fun j => if h : j < N + 1 then digs ⟨j, h⟩ else digs 0
  let hts : ℕ → List ℕ := fun j => if h : j < N then heights ⟨j, h⟩ else []
  have hst : ∀ j (hj : j < N),
      (ens ⟨j, hj⟩).Statement balance ⟨pub, dg j, dg (j + 1)⟩ (hts j) := by
    intro j hj
    have e1 : dg j = digs (Fin.castSucc ⟨j, hj⟩) := by
      simp only [dg, dif_pos (show j < N + 1 by omega)]; rfl
    have e2 : dg (j + 1) = digs (Fin.succ ⟨j, hj⟩) := by
      simp only [dg, dif_pos (show j + 1 < N + 1 by omega)]; rfl
    have e3 : hts j = heights ⟨j, hj⟩ := by simp only [hts, dif_pos hj]
    rw [e1, e2, e3]
    exact hchain ⟨j, hj⟩
  have hN : 0 < N := by have := fl.off_le 0 (Nat.zero_le _); rw [fl.off0] at this; omega
  have hf : front.Acc pub (dg 1) := fl.front hN balance pub (dg 0) (dg (0 + 1)) _ (hst 0 hN)
  have hfold : ∀ r, r ≤ R → AccFold acc r pub (dg 1) (dg (fl.off r)) := by
    intro r
    induction r with
    | zero => intro _; show dg 1 = dg (fl.off 0); rw [fl.off0]
    | succ r ih =>
      intro hr
      refine ⟨dg (fl.off r), ih (by omega), fl.span r (by omega) balance pub dg hts ?_⟩
      intro j h _ _
      exact hst j h
  exact mainB start acc R front sp hlast harm hf (hfold R le_rfl)

/-! ## 9. A list of duties: the join table, checked by Lean -/

/-- A duty with its span `k … k'`. -/
structure DutyAt (B : BFrame nP nO Q) (Fs : Facts Q) where
  k : ℕ
  k' : ℕ
  D : Duty B Fs k k'

/-- **Producers meet consumers:** the duties chain from block `k` to block `k''`, each one's entry
the previous one's exit. Equations of indices (symbolic in the link index), checked by Lean. -/
def Meets : ℕ → List (DutyAt B Fs) → ℕ → Prop
  | k, [], k'' => k = k''
  | k, d :: t, k'' => d.k = k ∧ Meets d.k' t k''

/-- The duties' acceptance, composed along the list. -/
def ListAcc : List (DutyAt B Fs) → SpanAcc nP nO
  | [] => fun _ d d' => d = d'
  | d :: t => AccComp d.D.Acc (ListAcc t)

/-- **A meeting list of duties is one sound span** (`Span.comp` along the list). -/
theorem Meets.sound : ∀ (l : List (DutyAt B Fs)) (k k'' : ℕ), Meets k l k'' →
    SpanSound B Fs k k'' (ListAcc l)
  | [], k, k'', h => by
    have h' : k = k'' := h
    subst h'; exact SpanSound.refl k
  | ⟨a, b, D⟩ :: t, k, k'', h => by
    obtain ⟨h1, h2⟩ := h
    obtain rfl : a = k := h1
    exact Span.comp D.sound (Meets.sound t b k'' h2)

/-- The front chunk's spec: a start state carried to `Bnd k₀` behind its exit digest. -/
def FrontSpec (B : BFrame nP nO Q) (Fs : Facts Q) (k₀ : ℕ) (c : ChunkPub nP nO (F P)) : Prop :=
  (∃ s₀ s₁, B.Init c.pub s₀ ∧ Bnd B Fs k₀ c.pub c.digOut s₁ ∧ Q.Segment 0 k₀ s₀ s₁) ∨ Blake2bCollision

/-- **The front chunk** with its ensemble. -/
structure FrontE (B : BFrame nP nO Q) (Fs : Facts Q) (k₀ : ℕ) where
  ens : Ensemble (F P) (ChunkPub nP nO)
  prod : ∀ balance : Balance (F P), ens.Soundness balance (fun _ _ => True) (FrontSpec B Fs k₀)

/-- A duty's chunks. -/
def chunksOf (d : DutyAt B Fs) : List (Ensemble (F P) (ChunkPub nP nO)) := List.ofFn d.D.ens

/-- **The flat chunk list** built from the front and the duties (symbolic; never evaluated). -/
def flatL {k₀ : ℕ} (fe : FrontE B Fs k₀) (l : List (DutyAt B Fs)) :
    List (Ensemble (F P) (ChunkPub nP nO)) :=
  fe.ens :: l.flatMap chunksOf

/-- The flat chunk family, `Fin`-indexed (what the export publishes). -/
def flatEns {k₀ : ℕ} (fe : FrontE B Fs k₀) (l : List (DutyAt B Fs)) :
    Fin (flatL fe l).length → Ensemble (F P) (ChunkPub nP nO) :=
  fun i => (flatL fe l)[i]

/-- The chunks of a list accept along one digest chain, from offset `o`. -/
def ChainL (es : List (Ensemble (F P) (ChunkPub nP nO))) (balance : Balance (F P))
    (pub : PubIn nP nO (F P)) (dg : ℕ → Digest32 (F P)) (hts : ℕ → List ℕ) (o : ℕ) : Prop :=
  ∀ j (h : j < es.length), es[j].Statement balance ⟨pub, dg (o + j), dg (o + j + 1)⟩ (hts (o + j))

section ChainL
variable {balance : Balance (F P)} {pub : PubIn nP nO (F P)} {dg : ℕ → Digest32 (F P)}
  {hts : ℕ → List ℕ}

theorem ChainL.cons {e : Ensemble (F P) (ChunkPub nP nO)} {es : List (Ensemble (F P) (ChunkPub nP nO))}
    {o : ℕ} (h : ChainL (e :: es) balance pub dg hts o) :
    e.Statement balance ⟨pub, dg o, dg (o + 1)⟩ (hts o) ∧ ChainL es balance pub dg hts (o + 1) := by
  refine ⟨h 0 (by simp), fun j hj => ?_⟩
  have := h (j + 1) (by simp; omega)
  rw [List.getElem_cons_succ, show o + (j + 1) = o + 1 + j by omega] at this
  exact this

theorem ChainL.append {a b : List (Ensemble (F P) (ChunkPub nP nO))} {o : ℕ}
    (h : ChainL (a ++ b) balance pub dg hts o) :
    ChainL a balance pub dg hts o ∧ ChainL b balance pub dg hts (o + a.length) := by
  constructor
  · intro j hj
    have := h j (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at this
  · intro j hj
    have := h (a.length + j) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rwa [← Nat.add_assoc] at this

/-- A duty's chunks accepting in the list give its acceptance. -/
theorem Duty.acc_of_chainL {k k' : ℕ} (D : Duty B Fs k k') {o : ℕ}
    (h : ChainL (List.ofFn D.ens) balance pub dg hts o) : D.Acc pub (dg o) (dg (o + D.M)) := by
  refine ⟨fun i => dg (o + i), rfl, rfl, fun i => ⟨balance, hts (o + i.val), ?_⟩⟩
  have := h i.val (by rw [List.length_ofFn]; exact i.isLt)
  rw [List.getElem_ofFn] at this
  exact this

theorem ListAcc.of_chainL : ∀ (l : List (DutyAt B Fs)) (o : ℕ),
    ChainL (l.flatMap chunksOf) balance pub dg hts o → ∃ d, ListAcc l pub (dg o) d
  | [], o, _ => ⟨dg o, rfl⟩
  | d :: t, o, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := ChainL.append h
    have hl : (chunksOf d).length = d.D.M := by simp [chunksOf]
    rw [hl] at h2
    obtain ⟨e, he⟩ := ListAcc.of_chainL t _ h2
    exact ⟨e, dg (o + d.D.M), d.D.acc_of_chainL h1, he⟩

end ChainL

/-- **The join theorem over a list of duties.** The front, a list of duties that meet from `k₀` to
`Q.len` (`Meets`, the join table checked by Lean), and the arm lemma give `MainStatementB` for the
flat family built from them. -/
theorem mainStatementB_ofList {k₀ : ℕ} (fe : FrontE B Fs k₀) (l : List (DutyAt B Fs))
    (hm : Meets k₀ l Q.len)
    (harm : ∀ pub s₀ d s, B.Init pub s₀ → Bnd B Fs Q.len pub d s → Q.Runs s₀ s →
      SoundSpec nP nO pub ∨ Blake2bCollision) :
    MainStatementB nP nO (flatEns fe l) := by
  intro balance pub digs heights hchain
  let N := (flatL fe l).length
  let dg : ℕ → Digest32 (F P) := fun j => if h : j < N + 1 then digs ⟨j, h⟩ else digs 0
  let hts : ℕ → List ℕ := fun j => if h : j < N then heights ⟨j, h⟩ else []
  have hc : ChainL (flatL fe l) balance pub dg hts 0 := by
    intro j hj
    have e1 : dg (0 + j) = digs (Fin.castSucc ⟨j, hj⟩) := by
      simp only [dg, Nat.zero_add, dif_pos (show j < N + 1 by omega)]; rfl
    have e2 : dg (0 + j + 1) = digs (Fin.succ ⟨j, hj⟩) := by
      simp only [dg, Nat.zero_add, dif_pos (show j + 1 < N + 1 by omega)]; rfl
    have e3 : hts (0 + j) = heights ⟨j, hj⟩ := by
      simp only [hts, Nat.zero_add]; exact dif_pos hj
    rw [e1, e2, e3]
    exact hchain ⟨j, hj⟩
  obtain ⟨hf, hrest⟩ := ChainL.cons hc
  obtain ⟨d, hd⟩ := ListAcc.of_chainL l _ hrest
  have hsp := Meets.sound l k₀ Q.len hm
  rcases fe.prod balance _ _ trivial hf with ⟨s₀, s₁, hI, hB, hseg⟩ | hcol
  · rcases hsp.2 pub _ d hd s₁ hB with ⟨s, hs, hseg'⟩ | hcol
    · exact (harm pub s₀ d s hI hs (Q.segment_trans (Nat.zero_le _) hsp.1 hseg hseg'))
    · exact Or.inr hcol
  · exact Or.inr hcol

/-! ## 10. From a `LaneDuty` (the draft's form) to a `Duty` -/

/-- The boundary frame of a `JoinFrame`: its concrete arm cut, `Keep`, `Init`. -/
def bOf (J : JoinFrame nP nO Q) : BFrame nP nO Q := ⟨Join.ArmCut J, J.Keep, J.Init⟩

theorem chunkFwd_mono {Bin Bin' Bout Bout' : DigPred nP nO Q} {p p' : ℕ}
    {c : ChunkPub nP nO (F P)} (hi : ∀ pub d s, Bin' pub d s → Bin pub d s)
    (ho : ∀ pub d s, Bout pub d s → Bout' pub d s) (h : ChunkFwd Bin Bout p p' c) :
    ChunkFwd Bin' Bout' p p' c := by
  intro s hs
  rcases h s (hi _ _ s hs) with ⟨s', h1, h2⟩ | hc
  · exact Or.inl ⟨s', ho _ _ s' h1, h2⟩
  · exact Or.inr hc

/-- `chunkFwd_mono` with collision exits on both sides (two openings of one digest agree, up to a
`Blake2bCollision`). -/
theorem chunkFwd_monoC {Bin Bin' Bout Bout' : DigPred nP nO Q} {p p' : ℕ}
    {c : ChunkPub nP nO (F P)} (hi : ∀ pub d s, Bin' pub d s → Bin pub d s ∨ Blake2bCollision)
    (ho : ∀ pub d s, Bout pub d s → Bout' pub d s ∨ Blake2bCollision)
    (h : ChunkFwd Bin Bout p p' c) : ChunkFwd Bin' Bout' p p' c := by
  intro s hs
  rcases hi _ _ s hs with hs' | hc
  · rcases h s hs' with ⟨s', h1, h2⟩ | hc
    · rcases ho _ _ s' h1 with h1' | hc
      · exact Or.inl ⟨s', h1', h2⟩
      · exact Or.inr hc
    · exact Or.inr hc
  · exact Or.inr hc

/-- **A `LaneDuty` is a `Duty`.** Its exit's `PosInv k'` becomes `Out`; the entry's `PosInv k`
must follow from the live facts (`hin`); the facts it makes come from its exit (`hmk`). -/
def Duty.ofLane (J : JoinFrame nP nO Q) (Fs : Facts Q) {k k' : ℕ} (LD : LaneDuty J k k')
    (hin : ∀ s, Fs.Inv k s → J.PosInv k s)
    (hmk : ∀ i s s', Fs.Inv k s → J.Keep s → Q.Segment k k' s s' → J.PosInv k' s' →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k' → k' ≤ (Fs.fact i).used → (Fs.fact i).P s') :
    Duty (bOf J) Fs k k' where
  M := LD.M
  hM := LD.hM
  Mid := LD.Mid
  Out := J.PosInv k'
  posAt := LD.posAt
  pos0 := LD.pos0
  posM := LD.posM
  mono := LD.mono
  ens := LD.ens
  fwd i balance := fun c hts ha hst => by
    refine chunkFwd_mono ?_ ?_ (LD.fwd i balance c hts ha hst)
    · intro pub d s hs
      by_cases h0 : i.val = 0
      · simp only [dcut, cutP, if_pos h0] at hs ⊢
        exact ⟨⟨hs.1, hin s hs.2.1⟩, hs.2.2⟩
      · have hM : i.val ≠ LD.M := Nat.ne_of_lt i.isLt
        simp only [dcut, cutP, if_neg h0, if_neg hM] at hs ⊢
        exact hs
    · intro pub d s hs
      have h0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hM : i.val + 1 = LD.M
      · simp only [dcut, cutP, if_neg h0, if_pos hM] at hs ⊢
        exact hs
      · simp only [dcut, cutP, if_neg h0, if_neg hM] at hs ⊢
        exact hs
  keeps s s' hI hK hseg := LD.keeps s s' (hin s hI) hK hseg
  makes := hmk

/-! ## 11. Lifting a lane's `Duty` through its lens -/

/-- **The wrapper chunk's spec** around a local chunk ensemble `e`: for every inner digest of its
entry (wrapped with handle `h`), an inner digest of its exit with the same handle, and `e` accepts
on the inner digests; or a collision. The wrapper circuit knows one opening of `c.digIn`; for a
hash-shaped `W` any other opening is a `Blake2bCollision` (contract §19.2, collision exits). -/
def WrapsStmt (W : Wrap) (e : Ensemble (F P) (ChunkPub nP nO)) (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ di h, W c.digIn di h → (∃ dO, W c.digOut dO h ∧
    ∃ balance heights, e.Statement balance ⟨c.pub, di, dO⟩ heights) ∨ Blake2bCollision

/-- **The lens law downwards:** a whole-run segment inside the lane's span is a local segment of
the lane's part (with `LensFixes`: the lane's block steps act through its lens only). -/
def LensDown {L : SeqSpec} (ℓ : Lens Q L) : Prop :=
  ∀ p p' s s', ℓ.lo ≤ p → p ≤ p' → p' ≤ ℓ.hi → Q.Segment p p' s s' →
    L.Segment (ℓ.lpos p) (ℓ.lpos p') (ℓ.get s) (ℓ.get s')

/-- **The arm layout of one lane, abstract** (what 4.4 fixes later): the lane's lens `ℓ`, the frame
handle `fh`, the wrapper's digest shape `W`; the whole positions of its cuts; the wrapper chunks
(`wrap i` around the local chunk `D.ens i`, sound for `WrapsStmt`); the whole entry record unwraps
to the local one (`hin`), the local exit arm cut wraps to the whole one (`hout`), each up to a
`Blake2bCollision` (two openings of one digest); `Keep` on the whole run (`keeps`). -/
structure LiftData (Bq : BFrame nP nO Q) (Fq : Facts Q) (k k' : ℕ) {L : SeqSpec} (ℓ : Lens Q L)
    {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl') where
  fh : ℓ.Fr → ByteArray
  W : Wrap
  wpos : ℕ → ℕ
  hwpos : ∀ i, i ≤ D.M → ℓ.lpos (wpos i) = D.posAt i
  wpos0 : wpos 0 = k
  wposM : wpos D.M = k'
  wmono : ∀ i j, i ≤ j → j ≤ D.M → wpos i ≤ wpos j
  hlo : ℓ.lo ≤ k
  hhi : k' ≤ ℓ.hi
  wrap : Fin D.M → Ensemble (F P) (ChunkPub nP nO)
  hwrap : ∀ (i : Fin D.M) (balance : Balance (F P)),
    (wrap i).Soundness balance (fun _ _ => True) (WrapsStmt W (D.ens i))
  hin : ∀ pub d s, Bnd Bq Fq k pub d s → liftB ℓ fh W (Bnd Bl Fl kl) pub d s ∨ Blake2bCollision
  hout : ∀ pub d s di, W d di (fh (ℓ.frame s)) → Bl.ArmCut kl' pub di (ℓ.get s) →
    Bq.ArmCut k' pub d s ∨ Blake2bCollision
  keeps : ∀ s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → Bq.Keep s'

/-- **`Duty.lift`:** a lane's local duty, lifted through its lens, is a duty on the whole run.
Chunks: the wrappers; cuts: `liftB` of the local ones (`chunkFwd_lift`); `Out` read through
`ℓ.get`; `makes` for the whole-run facts made in the span. -/
def Duty.lift {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} {L : SeqSpec} {ℓ : Lens Q L}
    {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl')
    (X : LiftData Bq Fq k k' ℓ D)
    (makes : ∀ i s s', Fq.Inv k s → Bq.Keep s → Q.Segment k k' s s' → D.Out (ℓ.get s') →
      k < (Fq.fact i).made → (Fq.fact i).made ≤ k' → k' ≤ (Fq.fact i).used → (Fq.fact i).P s') :
    Duty Bq Fq k k' where
  M := D.M
  hM := D.hM
  Mid j := liftB ℓ X.fh X.W (D.Mid j)
  Out s := D.Out (ℓ.get s)
  posAt := X.wpos
  pos0 := X.wpos0
  posM := X.wposM
  mono := X.wmono
  ens := X.wrap
  fwd i balance := fun c hts ha hst => by
    have hws := X.hwrap i balance c hts ha hst
    have hcop : CopiesHandle X.W (ChunkFwd (dcut Bl Fl kl kl' D.M D.Mid D.Out i.val)
        (dcut Bl Fl kl kl' D.M D.Mid D.Out (i.val + 1)) (ℓ.lpos (X.wpos i.val))
        (ℓ.lpos (X.wpos (i.val + 1)))) c := by
      intro di h hW
      rcases hws di h hW with ⟨dO, hW', bal, hts', hst'⟩ | hc
      · refine Or.inl ⟨dO, hW', ?_⟩
        rw [X.hwpos i.val (Nat.le_of_lt i.isLt), X.hwpos (i.val + 1) i.isLt]
        exact D.fwd i bal _ hts' trivial hst'
      · exact Or.inr hc
    have hk : k ≤ X.wpos i.val := by
      have := X.wmono 0 i.val (Nat.zero_le _) (Nat.le_of_lt i.isLt); rwa [X.wpos0] at this
    have hk' : X.wpos (i.val + 1) ≤ k' := by
      have := X.wmono (i.val + 1) D.M i.isLt le_rfl; rwa [X.wposM] at this
    have hl := chunkFwd_lift ℓ X.fh X.W _ _ (le_trans X.hlo hk)
      (X.wmono i.val (i.val + 1) (Nat.le_succ _) i.isLt) (le_trans hk' X.hhi) c hcop
    refine chunkFwd_monoC ?_ ?_ hl
    · intro pub d s hs
      by_cases h0 : i.val = 0
      · simp only [dcut, if_pos h0] at hs ⊢
        exact X.hin pub d s hs
      · have hM : i.val ≠ D.M := Nat.ne_of_lt i.isLt
        simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact Or.inl hs
    · intro pub d s hs
      have h0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
      by_cases hM : i.val + 1 = D.M
      · simp only [dcut, if_neg h0, if_pos hM] at hs ⊢
        obtain ⟨di, hW, hA, hO⟩ := hs
        rcases X.hout pub d s di hW hA with hA' | hc
        · exact Or.inl ⟨hA', hO⟩
        · exact Or.inr hc
      · simp only [dcut, if_neg h0, if_neg hM] at hs ⊢
        exact Or.inl hs
  keeps := X.keeps
  makes := makes

/-- The lifted duty's chunk `i` is the wrapper around the local chunk `i`. -/
theorem Duty.lift_ens {Bq : BFrame nP nO Q} {Fq : Facts Q} {k k' : ℕ} {L : SeqSpec}
    {ℓ : Lens Q L} {Bl : BFrame nP nO L} {Fl : Facts L} {kl kl' : ℕ} (D : Duty Bl Fl kl kl')
    (X : LiftData Bq Fq k k' ℓ D) (makes) (i : Fin D.M) : (D.lift X makes).ens i = X.wrap i := rfl

/-! ## 8. The K3 → K6 handover as one `Fact` -/

/-- **A lens fixes its frame** on whole-run segments inside its span (the converse half of the
lens law: the lane's block steps touch only its part). -/
def LensFixes {L : SeqSpec} (ℓ : Lens Q L) : Prop :=
  ∀ p p' s s', ℓ.lo ≤ p → p ≤ p' → p' ≤ ℓ.hi → Q.Segment p p' s s' → ℓ.frame s' = ℓ.frame s

/-- The record read by `recOf` is untouched by every block step in `made … used`. -/
def RecFixed {R : Type} (recOf : Q.σ → R) (made used : ℕ) : Prop :=
  ∀ k s s', made ≤ k → k < used → Q.Segment k (k + 1) s s' → recOf s' = recOf s

/-- **The frame from the lenses in between:** every block step in `made … used` lies in some
lane's span whose lens fixes its frame, and the record is read from that frame. -/
theorem recFixed_of_lenses {R : Type} (recOf : Q.σ → R) (made used : ℕ)
    (cover : ∀ k, made ≤ k → k < used → ∃ (L : SeqSpec) (ℓ : Lens Q L) (g : ℓ.Fr → R),
      LensFixes ℓ ∧ ℓ.lo ≤ k ∧ k + 1 ≤ ℓ.hi ∧ ∀ s, recOf s = g (ℓ.frame s)) :
    RecFixed recOf made used := by
  intro k s s' hm hu hseg
  obtain ⟨L, ℓ, g, hfix, hlo, hhi, hg⟩ := cover k hm hu
  rw [hg s', hg s, hfix k (k + 1) s s' hlo (by omega) hhi hseg]

/-- A fact on a record that is untouched between `made` and `used`. -/
def Fact.ofRec {R : Type} (recOf : Q.σ → R) (Pr : R → Prop) (made used : ℕ)
    (fx : RecFixed recOf made used) : Fact Q where
  made := made
  used := used
  P s := Pr (recOf s)
  frame k s s' hm hu hp hseg := by
    show Pr (recOf s'); rw [fx k s s' hm hu hseg]; exact hp

end FlashVerify.Contract.JoinB

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.JoinB (BFrame Fact Facts Bnd RecFixed)

variable {nP nO : ℕ} {Q : SeqSpec} {B : BFrame nP nO Q} {Fs : Facts Q}
variable {L3 L6 : SeqSpec} {R : Type}

/-- **The handover as one `Fact`:** made at K3-lay's exit `made`, used at K6's entry `k₆`, the
record untouched in between (`fx`, from `recFixed_of_lenses`). -/
def Handover.factAt (h : Handover Q L3 L6 R) (made : ℕ) (fx : RecFixed h.recOf made h.k₆) :
    Fact Q :=
  JoinB.Fact.ofRec h.recOf h.FromK3Lay6 made h.k₆ fx

/-- The draft's `Handover` itself (K3's span ends at `k₆`): `made = used = k₆`, frame vacuous. -/
def Handover.fact (h : Handover Q L3 L6 R) : Fact Q :=
  h.factAt h.k₆ (fun _ _ _ hm hu _ => absurd hu (Nat.not_lt.mpr hm))

/-- **K6 reads it from the boundary record:** `Bnd k₆` gives K6's `PosInv k₆`, so `RecOpen6.lay`
is dropped. -/
theorem Handover.posInv_of_bnd (h : Handover Q L3 L6 R) {made : ℕ} {fx : RecFixed h.recOf made h.k₆}
    (hm : made ≤ h.k₆) {i : Fs.ι} (hi : Fs.fact i = h.factAt made fx) {pub : PubIn nP nO (F P)}
    {d : Digest32 (F P)} {s : Q.σ} (hb : Bnd B Fs h.k₆ pub d s) : h.PosInv h.k₆ s := by
  intro _
  have := hb.2.1 i (by rw [hi]; exact hm) (by rw [hi]; exact le_rfl)
  rw [hi] at this
  exact this

/-- **K3's exit makes it:** a whole-run state in the frame-lifted K3 exit cut (`exitB`, K3-lay's
owed conjunct) has the fact; this is the `Out` conjunct of K3's duty, so its `makes` is immediate. -/
theorem Handover.made_of_liftB (h : Handover Q L3 L6 R) {Entry3 : L3.σ → Prop}
    (ho : K3LayOwes h Entry3) (fh : h.ℓ3.Fr → ByteArray) (W : Wrap) (Bout : DigPred nP nO L3)
    {made : ℕ} {fx : RecFixed h.recOf made h.k₆} {pub : PubIn nP nO (F P)} {d : Digest32 (F P)}
    {s : Q.σ} (hs : liftB h.ℓ3 fh W (ho.exitB Bout) pub d s) : (h.factAt made fx).P s :=
  h.posInv_of_liftB ho fh W Bout hs rfl

/-- **A duty's `makes` for the handover fact**, from its exit conjunct `Out` (K3's duty takes
`Out s := FromK3Lay6 (recOf s)`). -/
theorem Handover.makes_of_out (h : Handover Q L3 L6 R) {made : ℕ} {fx : RecFixed h.recOf made h.k₆}
    {Out : Q.σ → Prop} (hO : ∀ s, Out s → h.FromK3Lay6 (h.recOf s)) {s : Q.σ} (ho : Out s) :
    (h.factAt made fx).P s :=
  hO s ho

end FlashVerify.Contract.Join
