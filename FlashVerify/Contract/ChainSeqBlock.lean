import FlashVerify.Contract.ChainSeqDuty
import FlashVerify.Contract.LaneDutyK3

/-!
# Shared blocks of `L_c`: the placed-lane bundle, `blockDutyL`, and the `Done` combinators

Additive companion of `ChainSeqDuty.lean`, owed by 4.4 from its round-3 `L_c` rulings
(`docs/lane-notes/chain-seq-for-lanes.md`, "L_c rulings, round 3"). Nothing in `ChainSeq.lean` or
`ChainSeqDuty.lean` is changed; `blockDuty`, `blockDuty_fwd_of_local`, `blockDutyLc₁`, `WholeStep`,
`fwd_end`, `fwd_whole`, `WholeStepW`, `fwd_endW`, `fwd_wholeW` stand as published.

1. **A lane placed in a shared block** (ruling 3). A lane whose chunks cover a slice of block `k`'s
   local run `Lloc` works through a local lens `ℓ : Lens Lloc L3` at offset `j₀` (`Placed ℓ j₀`:
   lens bounds and `ℓ.lpos (j₀ + p) = p`). `Placed.up` turns "my slice stepped" into a
   `Lloc.Segment` over the WHOLE local state; `Placed.down` (with `LensDown ℓ`) is the converse;
   `Placed.owes_local` takes a fact the slice's whole run proves to the lane's end cut. At the
   `MidFrame` level, `RelSplit` says the block's `Rel` is `R x (ℓ.get t) ∧ HF x (ℓ.frame t)` (the
   slice reading and the frame pin), and `fwd_mid_slice` is `fwd_mid` with the lane's chunk stated
   on its slice only. The frame law belongs to the block's `Lloc` and ships with the owner's
   `MidFrame`; one `MidFrame` (one `Frame`) per block.
2. **`blockDutyL`** (ruling 2, assembly): entry chunk `Bnd k → cut (js 0)`, `N` mid chunks
   `cut (js i) → cut (js (i+1))`, end chunk `cut (js N) → ArmCut (k+1) ∧ Out`; positions
   `k, …, k, k+1`; general `Facts` with `makes` as a hypothesis. `blockDutyPlaced` is the form for a
   placed lane (`js i = j₀ + cuts.pos i`), the generalisation of Lookup's `blockDutyN`.
3. **`Done` combinators** (ruling 4): a contributing lane proves `OwesAt j owes` (local terms only);
   the owner conjoins `Done t s' := DoneCore t s' ∧ Carry t s'` (`carryRec recOf loc` for the
   `Fact.ofRec` family). `wholeStep_carry` / `wholeStepW_carry` lift the owner's whole-step lemma,
   `fwd_end_carry` / `fwd_endW_carry` give the end chunk's `ChunkFwd` with `Out` derived from
   `owes` and `Carry`, `fwd_end_owes` / `fwd_endW_owes` hand `owes` to the end chunk at its entry,
   and `makes_ofList` / `makes_ofRec` discharge `Duty.makes`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Contract.ChainSeq

open FlashVerify.Contract
open Air.Flat
open FlashVerify.Contract.Join (DigPred ChunkFwd Lens)
open FlashVerify.Contract.JoinB (BFrame Fact Facts Bnd dcut Duty LensDown RecFixed)

variable {nP nO : ℕ} {L Lloc L3 : SeqSpec}

/-! ## 1. A lane placed in a shared block -/

/-- **A lane placed at local offset `j₀`** of the block's local run `Lloc`, through the local lens
`ℓ : Lens Lloc L3`: its span `j₀ … j₀ + L3.len` lies inside the lens bounds and local position
`j₀ + p` is the lane's position `p`. (Lookup's `Placed`, stated on the lens.) -/
structure Placed (ℓ : Lens Lloc L3) (j₀ : ℕ) : Prop where
  hlo : ℓ.lo ≤ j₀
  hhi : j₀ + L3.len ≤ ℓ.hi
  hlpos : ∀ p, p ≤ L3.len → ℓ.lpos (j₀ + p) = p

/-- **Slice to segment, upwards**: the lane's slice stepping `p … p'` is a segment of the whole
block-local state `j₀ + p … j₀ + p'` (the lens law at the placed positions). -/
theorem Placed.up {ℓ : Lens Lloc L3} {j₀ : ℕ} (hP : Placed ℓ j₀) {p p' : ℕ} (hp : p ≤ p')
    (hp' : p' ≤ L3.len) {t : Lloc.σ} {t3 : L3.σ} (h : L3.Segment p p' (ℓ.get t) t3) :
    Lloc.Segment (j₀ + p) (j₀ + p') t (ℓ.put t t3) := by
  refine ℓ.law _ _ t t3 (le_trans hP.hlo (Nat.le_add_right _ _)) (by omega)
    (le_trans (by omega) hP.hhi) ?_
  rw [hP.hlpos _ (le_trans hp hp'), hP.hlpos _ hp']
  exact h

/-- **Segment to slice, downwards** (`LensDown`): a block-local segment inside the lane's span is a
segment of its slice. -/
theorem Placed.down {ℓ : Lens Lloc L3} {j₀ : ℕ} (hP : Placed ℓ j₀) (hdown : LensDown ℓ)
    {p p' : ℕ} (hp : p ≤ p') (hp' : p' ≤ L3.len) {t t' : Lloc.σ}
    (h : Lloc.Segment (j₀ + p) (j₀ + p') t t') : L3.Segment p p' (ℓ.get t) (ℓ.get t') := by
  have hl := hdown (j₀ + p) (j₀ + p') t t' (le_trans hP.hlo (Nat.le_add_right _ _)) (by omega)
    (le_trans (by omega) hP.hhi) h
  rwa [hP.hlpos _ (le_trans hp hp'), hP.hlpos _ hp'] at hl

/-- **A slice fact at the lane's end cut**: if every whole run of the slice ends in `P3`, every
block-local run `0 … j₀ + L3.len` ends with `P3` on its slice (Lookup's `owes_at_end`, local part). -/
theorem Placed.owes_local {ℓ : Lens Lloc L3} {j₀ : ℕ} (hP : Placed ℓ j₀) (hdown : LensDown ℓ)
    {P3 : L3.σ → Prop} (owes3 : ∀ t3 t3', L3.Segment 0 L3.len t3 t3' → P3 t3') :
    ∀ t₀ t, Lloc.Segment 0 (j₀ + L3.len) t₀ t → P3 (ℓ.get t) := by
  intro t₀ t h
  obtain ⟨ta, _, h2⟩ := JoinB.segment_split (Nat.zero_le j₀) (Nat.le_add_right j₀ L3.len) h
  have h3 : Lloc.Segment (j₀ + 0) (j₀ + L3.len) ta t := by rw [Nat.add_zero]; exact h2
  exact owes3 _ _ (hP.down hdown (p := 0) (p' := L3.len) (Nat.zero_le _) le_rfl h3)

namespace MidFrame

variable (M : MidFrame nP nO L Lloc)

/-- **The block's `Rel` read through a lane's lens**: `Rel x t` is the lane's reading `R` of the
slice `ℓ.get t` and the pin `HF` of everything outside it, `ℓ.frame t` (ruling 3's
`Rel x t := R x (ℓ.get t) ∧ HF x t`). -/
def RelSplit (ℓ : Lens Lloc L3) (R : M.X → L3.σ → Prop) (HF : M.X → ℓ.Fr → Prop) : Prop :=
  ∀ x t, M.Rel x t ↔ R x (ℓ.get t) ∧ HF x (ℓ.frame t)

/-- Putting a new slice keeps the pin: `R x' t3` and `HF x' (ℓ.frame t)` give `Rel x' (ℓ.put t t3)`. -/
theorem rel_put {ℓ : Lens Lloc L3} {R : M.X → L3.σ → Prop} {HF : M.X → ℓ.Fr → Prop}
    (hR : M.RelSplit ℓ R HF) {x' : M.X} {t : Lloc.σ} {t3 : L3.σ} {j j' : ℕ} (hr : R x' t3)
    (hf : HF x' (ℓ.frame t)) (hs3 : L3.Segment j j' (ℓ.get t) t3) : M.Rel x' (ℓ.put t t3) :=
  (hR x' _).2 ⟨by rw [ℓ.get_put _ _ _ _ hs3]; exact hr, by rw [ℓ.frame_put]; exact hf⟩

/-- **A placed lane's mid chunk** (zero steps of `L`): if the chunk carries every record behind `d`
(framing `s`, reading slice `ℓ.get t`, pinning `ℓ.frame t`) to a record behind `d'` framing the same
`s`, reading a slice `t3'` with `L3.Segment p p' (ℓ.get t) t3'` and pinning the same frame (or `E`),
then the mid cut `j₀ + p` goes to the mid cut `j₀ + p'`. -/
theorem fwd_mid_slice {ℓ : Lens Lloc L3} {j₀ : ℕ} (hP : Placed ℓ j₀) {R : M.X → L3.σ → Prop}
    {HF : M.X → ℓ.Fr → Prop} (hR : M.RelSplit ℓ R HF) {E : Prop} {p p' : ℕ} (hp : p ≤ p')
    (hp' : p' ≤ L3.len) (k : ℕ) {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → R x (ℓ.get t) → HF x (ℓ.frame t) →
      (∃ x' t3', M.W pub d' x' ∧ M.Frame x' s ∧ R x' t3' ∧ HF x' (ℓ.frame t) ∧
        L3.Segment p p' (ℓ.get t) t3') ∨ E) :
    ∀ s, M.cut (j₀ + p) pub d s → (∃ s', M.cut (j₀ + p') pub d' s' ∧ L.Segment k k s s') ∨ E := by
  refine M.fwd_mid (by omega) k ?_
  intro x t s hW hF hRel
  obtain ⟨hr, hf⟩ := (hR x t).1 hRel
  rcases hloc x t s hW hF hr hf with ⟨x', t3', hW', hF', hr', hf', hseg⟩ | hE
  · exact Or.inl ⟨x', ℓ.put t t3', hW', hF', M.rel_put hR hr' hf' hseg, hP.up hp hp' hseg⟩
  · exact Or.inr hE

/-! ## 3a. What a contributing lane owes, in local terms -/

/-- **`owes` holds at local cut `j`**: every local run from the block's local start to `j` ends in
`owes`. Stated in local terms only (never mentions the post-block state). -/
def OwesAt (j : ℕ) (owes : Lloc.σ → Prop) : Prop :=
  ∀ s t, Lloc.Segment 0 j (M.init s) t → owes t

/-- A purely local promise (any local start) is an `OwesAt` (e.g. `Placed.owes_local`). -/
theorem owesAt_of_local {j : ℕ} {owes : Lloc.σ → Prop}
    (h : ∀ t₀ t, Lloc.Segment 0 j t₀ t → owes t) : M.OwesAt j owes :=
  fun s t hseg => h (M.init s) t hseg

/-- Carrying an owed fact along the local run `j … j'` (e.g. the owner's steps leave the slice). -/
theorem owesAt_trans {j j' : ℕ} (hj : j ≤ j') {owes owes' : Lloc.σ → Prop} (h : M.OwesAt j owes)
    (hstep : ∀ t t', Lloc.Segment j j' t t' → owes t → owes' t') : M.OwesAt j' owes' := by
  intro s t' hseg
  obtain ⟨t, h1, h2⟩ := JoinB.segment_split (Nat.zero_le j) hj hseg
  exact hstep t t' h2 (h s t h1)

/-- Two owed facts at the same cut. -/
theorem owesAt_and {j : ℕ} {o₁ o₂ : Lloc.σ → Prop} (h₁ : M.OwesAt j o₁) (h₂ : M.OwesAt j o₂) :
    M.OwesAt j (fun t => o₁ t ∧ o₂ t) :=
  fun s t hseg => ⟨h₁ s t hseg, h₂ s t hseg⟩

/-- **The mid cut with the owed fact**: at `cut j`, the local state also satisfies `owes`. -/
theorem cut_owes {j : ℕ} {owes : Lloc.σ → Prop} (ho : M.OwesAt j owes)
    {pub : PubIn nP nO (F P)} {d : Digest32 (F P)} {s : L.σ} (hs : M.cut j pub d s) :
    ∃ x t, M.W pub d x ∧ M.Frame x s ∧ M.Rel x t ∧ Lloc.Segment 0 j (M.init s) t ∧ owes t := by
  obtain ⟨x, t, hW, hF, hR, hseg⟩ := hs
  exact ⟨x, t, hW, hF, hR, hseg, ho s t hseg⟩

/-! ## 3b. The owner's `Done`: `DoneCore ∧ Carry` -/

/-- `WholeStep` is antitone in `Done`. -/
theorem wholeStep_mono {k : ℕ} {D D' : Lloc.σ → L.σ → Prop} (h : ∀ t s', D' t s' → D t s')
    (hW : M.WholeStep k D) : M.WholeStep k D' :=
  fun s t s' hseg hD => hW s t s' hseg (h t s' hD)

/-- `WholeStepW` is antitone in `Done`. -/
theorem wholeStepW_mono {k : ℕ} {D D' : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (h : ∀ s t w s', D' s t w s' → D s t w s') (hW : M.WholeStepW k D) : M.WholeStepW k D' :=
  fun s t w s' hseg hD => hW s t w s' hseg (h s t w s' hD)

/-- **The owner's whole-step lemma with the carry conjoined**: `WholeStep` for `DoneCore` gives it
for `Done t s' := DoneCore t s' ∧ Carry t s'`. -/
theorem wholeStep_carry {k : ℕ} {DoneCore Carry : Lloc.σ → L.σ → Prop}
    (hW : M.WholeStep k DoneCore) : M.WholeStep k (fun t s' => DoneCore t s' ∧ Carry t s') :=
  M.wholeStep_mono (fun _ _ h => h.1) hW

/-- **W form**: `Done s t w s' := DoneCore s t w s' ∧ Carry s t w s'`. -/
theorem wholeStepW_carry {k : ℕ} {DoneCore Carry : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (hW : M.WholeStepW k DoneCore) :
    M.WholeStepW k (fun s t w s' => DoneCore s t w s' ∧ Carry s t w s') :=
  M.wholeStepW_mono (fun _ _ _ _ h => h.1) hW

/-- **The end chunk with the owed fact at its entry** (`fwd_end` whose `hloc` also gets `owes t`,
the contributing lane's `OwesAt j owes`; Lookup's `end_fwd`). -/
theorem fwd_end_owes {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len) {Done : Lloc.σ → L.σ → Prop}
    (hW : M.WholeStep k Done) {owes : Lloc.σ → Prop} (ho : M.OwesAt j owes)
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)} {Bout : DigPred nP nO L}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t → owes t →
      (∃ t' s', Lloc.Segment j Lloc.len t t' ∧ Done t' s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s hs
  obtain ⟨x, t, hWx, hF, hR, hseg, ho'⟩ := M.cut_owes ho hs
  rcases hloc x t s hWx hF hR ho' with ⟨t', s', hseg', hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' s' (Lloc.segment_trans (Nat.zero_le j) hj hseg hseg') hD⟩
  · exact Or.inr hE

/-- **W form** of `fwd_end_owes`. -/
theorem fwd_endW_owes {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len)
    {Done : L.σ → Lloc.σ → L.ω k → L.σ → Prop} (hW : M.WholeStepW k Done)
    {owes : Lloc.σ → Prop} (ho : M.OwesAt j owes)
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)} {Bout : DigPred nP nO L}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t → owes t →
      (∃ t' w s', Lloc.Segment j Lloc.len t t' ∧ Done s t' w s' ∧ Bout pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', Bout pub d' s' ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s hs
  obtain ⟨x, t, hWx, hF, hR, hseg, ho'⟩ := M.cut_owes ho hs
  rcases hloc x t s hWx hF hR ho' with ⟨t', w, s', hseg', hD, hB⟩ | hE
  · exact Or.inl ⟨s', hB, hW s t' w s' (Lloc.segment_trans (Nat.zero_le j) hj hseg hseg') hD⟩
  · exact Or.inr hE

/-- **The owner's end chunk, with the carry** (ruling 4): `Done := DoneCore ∧ Carry`; the chunk's
local run ends in `t'` with `DoneCore t' s'`, `Carry t' s'` and the arm exit `Arm`; the contributing
lanes' `owes` holds at the local end (`OwesAt Lloc.len owes`); `hout` reads `Out s'` off `owes t'`
and `Carry t' s'`. Result: the end chunk's exit `Arm ∧ Out` and `L.Segment k (k+1)`. -/
theorem fwd_end_carry {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len)
    {DoneCore Carry : Lloc.σ → L.σ → Prop}
    (hW : M.WholeStep k (fun t s' => DoneCore t s' ∧ Carry t s'))
    {owes : Lloc.σ → Prop} (ho : M.OwesAt Lloc.len owes)
    {Out : L.σ → Prop} (hout : ∀ t s', owes t → Carry t s' → Out s')
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)} {Arm : DigPred nP nO L}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t →
      (∃ t' s', Lloc.Segment j Lloc.len t t' ∧ DoneCore t' s' ∧ Carry t' s' ∧ Arm pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', (Arm pub d' s' ∧ Out s') ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s ⟨x, t, hWx, hF, hR, hseg⟩
  rcases hloc x t s hWx hF hR with ⟨t', s', hseg', hD, hC, hA⟩ | hE
  · have hfull := Lloc.segment_trans (Nat.zero_le j) hj hseg hseg'
    exact Or.inl ⟨s', ⟨hA, hout t' s' (ho s t' hfull) hC⟩, hW s t' s' hfull ⟨hD, hC⟩⟩
  · exact Or.inr hE

/-- **W form** of `fwd_end_carry`: `DoneCore` and `Carry` also see the start state and witness. -/
theorem fwd_endW_carry {E : Prop} {j k : ℕ} (hj : j ≤ Lloc.len)
    {DoneCore Carry : L.σ → Lloc.σ → L.ω k → L.σ → Prop}
    (hW : M.WholeStepW k (fun s t w s' => DoneCore s t w s' ∧ Carry s t w s'))
    {owes : Lloc.σ → Prop} (ho : M.OwesAt Lloc.len owes)
    {Out : L.σ → Prop} (hout : ∀ s t w s', owes t → Carry s t w s' → Out s')
    {pub : PubIn nP nO (F P)} {d d' : Digest32 (F P)} {Arm : DigPred nP nO L}
    (hloc : ∀ x t s, M.W pub d x → M.Frame x s → M.Rel x t →
      (∃ t' w s', Lloc.Segment j Lloc.len t t' ∧ DoneCore s t' w s' ∧ Carry s t' w s' ∧
        Arm pub d' s') ∨ E) :
    ∀ s, M.cut j pub d s → (∃ s', (Arm pub d' s' ∧ Out s') ∧ L.Segment k (k + 1) s s') ∨ E := by
  intro s ⟨x, t, hWx, hF, hR, hseg⟩
  rcases hloc x t s hWx hF hR with ⟨t', w, s', hseg', hD, hC, hA⟩ | hE
  · have hfull := Lloc.segment_trans (Nat.zero_le j) hj hseg hseg'
    exact Or.inl ⟨s', ⟨hA, hout s t' w s' (ho s t' hfull) hC⟩, hW s t' w s' hfull ⟨hD, hC⟩⟩
  · exact Or.inr hE

end MidFrame

/-- **The record-carry equation** of the `Fact.ofRec recOf Pr (k+1) used` family: the chain record
after the block, `recOf s'`, is the local record `loc t` read out of the local end state. -/
def carryRec {Rc : Type} (recOf : L.σ → Rc) (loc : Lloc.σ → Rc) : Lloc.σ → L.σ → Prop :=
  fun t s' => recOf s' = loc t

/-- `Out` from the owed fact and the carry: `Pr (loc t)` and `carryRec recOf loc t s'` give
`Pr (recOf s')` (the `hout` of `fwd_end_carry` for one `Fact.ofRec`). -/
theorem carryRec_out {Rc : Type} {recOf : L.σ → Rc} {loc : Lloc.σ → Rc} {Pr : Rc → Prop}
    {t : Lloc.σ} {s' : L.σ} (hp : Pr (loc t)) (hc : carryRec recOf loc t s') : Pr (recOf s') := by
  rw [show recOf s' = loc t from hc]; exact hp

/-- **`Duty.makes` for a listed fact family**: if `Out s'` gives every listed fact, `makes` holds. -/
theorem makes_ofList {B : BFrame nP nO L} {k k' : ℕ} (l : List (Fact L)) (Out : L.σ → Prop)
    (h : ∀ f ∈ l, ∀ s', Out s' → f.P s') :
    ∀ i s s', (Facts.ofList l).Inv k s → B.Keep s → L.Segment k k' s s' → Out s' →
      k < ((Facts.ofList l).fact i).made → ((Facts.ofList l).fact i).made ≤ k' →
      k' ≤ ((Facts.ofList l).fact i).used → ((Facts.ofList l).fact i).P s' := by
  rintro ⟨f, hf⟩ _ s' _ _ _ hO _ _ _
  exact h f hf s' hO

/-- **`Duty.makes` for one `Fact.ofRec`** made at the block's end, with `Out := Pr ∘ recOf`. -/
theorem makes_ofRec {B : BFrame nP nO L} {k k' : ℕ} {Rc : Type} (recOf : L.σ → Rc)
    (Pr : Rc → Prop) (made used : ℕ) (fx : RecFixed recOf made used) :
    ∀ i s s', (Facts.ofList [Fact.ofRec recOf Pr made used fx]).Inv k s → B.Keep s →
      L.Segment k k' s s' → Pr (recOf s') →
      k < ((Facts.ofList [Fact.ofRec recOf Pr made used fx]).fact i).made →
      ((Facts.ofList [Fact.ofRec recOf Pr made used fx]).fact i).made ≤ k' →
      k' ≤ ((Facts.ofList [Fact.ofRec recOf Pr made used fx]).fact i).used →
      ((Facts.ofList [Fact.ofRec recOf Pr made used fx]).fact i).P s' :=
  makes_ofList (B := B) _ (fun s => Pr (recOf s)) (by
    intro f hf s' hO
    rw [List.mem_singleton] at hf
    subst hf
    exact hO)

/-! ## 2. The block duty with a list of mid segments -/

/-- Positions of `N + 2` chunks: all at `k` (zero steps) except the end chunk's exit `k + 1`. -/
def posL (N k i : ℕ) : ℕ := if i < N + 2 then k else k + 1

theorem posL_lt (N k i : ℕ) (h : i < N + 2) : posL N k i = k := if_pos h

theorem posL_ge (N k i : ℕ) (h : ¬ i < N + 2) : posL N k i = k + 1 := if_neg h

/-- Mid cut `j` (`1 ≤ j ≤ N + 1`) is the block's mid cut at local position `js (j - 1)`. -/
def midL (mf : MidFrame nP nO L Lloc) (js : ℕ → ℕ) (j : ℕ) : DigPred nP nO L :=
  mf.cut (js (j - 1))

/-- The chunks: entry `e₀`, the mid chunks `em 0 … em (N-1)`, the end chunk `e₁`. -/
def ensL {N : ℕ} (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (em : Fin N → Ensemble (F P) (ChunkPub nP nO)) :
    Fin (N + 2) → Ensemble (F P) (ChunkPub nP nO)
  | ⟨0, _⟩ => e₀
  | ⟨m + 1, _⟩ => if hm : m < N then em ⟨m, hm⟩ else e₁

/-- `ensL`'s chunk `m + 1` (`m < N`) is the mid chunk `em m`. -/
theorem ensL_mid {N : ℕ} (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (em : Fin N → Ensemble (F P) (ChunkPub nP nO)) (m : ℕ) (hm : m < N) :
    ensL e₀ e₁ em ⟨m + 1, by omega⟩ = em ⟨m, hm⟩ := by
  show (if hm' : m < N then em ⟨m, hm'⟩ else e₁) = em ⟨m, hm⟩
  rw [dif_pos hm]

theorem dcutL_zero (B : BFrame nP nO L) (Fs : Facts L) (k k' M : ℕ) (Mid : ℕ → DigPred nP nO L)
    (Out : L.σ → Prop) : dcut B Fs k k' M Mid Out 0 = Bnd B Fs k := by
  unfold dcut; exact if_pos rfl

theorem dcutL_inner (B : BFrame nP nO L) (Fs : Facts L) (k k' M : ℕ) (Mid : ℕ → DigPred nP nO L)
    (Out : L.σ → Prop) (j : ℕ) (h0 : j ≠ 0) (hM : j ≠ M) : dcut B Fs k k' M Mid Out j = Mid j := by
  unfold dcut; rw [if_neg h0, if_neg hM]

theorem dcutL_last (B : BFrame nP nO L) (Fs : Facts L) (k k' M : ℕ) (Mid : ℕ → DigPred nP nO L)
    (Out : L.σ → Prop) (j : ℕ) (h0 : j ≠ 0) (hM : j = M) :
    dcut B Fs k k' M Mid Out j = fun pub d s => B.ArmCut k' pub d s ∧ Out s := by
  unfold dcut; rw [if_neg h0, if_pos hM]

/-- **The block duty with `N` mid segments** (`blockDuty` generalised; round-3 ruling 2): entry
chunk `Bnd k → mf.cut (js 0)`, mid chunk `i` from `mf.cut (js i)` to `mf.cut (js (i+1))` (zero steps
of `L`; from any lane in the block, through `fwd_mid` / `fwd_mid_slice`), end chunk
`mf.cut (js N) → ArmCut (k+1) ∧ Out`; general facts, `keeps` and `makes` as hypotheses. One
`MidFrame` `mf` for the whole block (ruling 3). -/
def blockDutyL (B : BFrame nP nO L) (Fs : Facts L) (mf : MidFrame nP nO L Lloc) (k : ℕ) {N : ℕ}
    (js : ℕ → ℕ) (Out : L.σ → Prop) (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO))
    (em : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (mf.cut (js 0)) k k))
    (hm : ∀ (i : Fin N) balance, (em i).Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut (js i.val)) (mf.cut (js (i.val + 1))) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut (js N)) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k (k + 1)))
    (hkeep : ∀ s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → Out s' →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) where
  M := N + 2
  hM := by omega
  Mid := midL mf js
  Out := Out
  posAt := posL N k
  pos0 := posL_lt N k 0 (by omega)
  posM := posL_ge N k (N + 2) (by omega)
  mono := by
    intro i j hij hj
    unfold posL
    split_ifs <;> omega
  ens := ensL e₀ e₁ em
  fwd := by
    rintro ⟨i, hi⟩ balance
    match i, hi with
    | 0, hi =>
      show e₀.Soundness balance (fun _ _ => True)
        (ChunkFwd (dcut B Fs k (k + 1) (N + 2) (midL mf js) Out 0)
          (dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (0 + 1)) (posL N k 0)
          (posL N k (0 + 1)))
      have hd1 : dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (0 + 1) = mf.cut (js 0) := by
        rw [dcutL_inner B Fs k (k + 1) (N + 2) (midL mf js) Out (0 + 1) (by omega) (by omega)]
        unfold midL; rw [Nat.add_sub_cancel]
      rw [dcutL_zero, hd1, posL_lt N k 0 (by omega), posL_lt N k (0 + 1) (by omega)]
      exact h₀ balance
    | m + 1, hi =>
      show (if hm' : m < N then em ⟨m, hm'⟩ else e₁).Soundness balance (fun _ _ => True)
        (ChunkFwd (dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1))
          (dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1 + 1)) (posL N k (m + 1))
          (posL N k (m + 1 + 1)))
      have hda : dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1) = mf.cut (js m) := by
        rw [dcutL_inner B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1) (by omega) (by omega)]
        unfold midL; rw [Nat.add_sub_cancel]
      have hpa : posL N k (m + 1) = k := posL_lt N k (m + 1) (by omega)
      by_cases hmN : m < N
      · have hdb : dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1 + 1) =
            mf.cut (js (m + 1)) := by
          rw [dcutL_inner B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1 + 1) (by omega)
            (by omega)]
          unfold midL; rw [Nat.add_sub_cancel]
        have hpb : posL N k (m + 1 + 1) = k := posL_lt N k (m + 1 + 1) (by omega)
        rw [dif_pos hmN, hda, hdb, hpa, hpb]
        exact hm ⟨m, hmN⟩ balance
      · have hmeq : m = N := by omega
        have hda' : dcut B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1) = mf.cut (js N) := by
          rw [hda, hmeq]
        rw [dif_neg hmN, hda', dcutL_last B Fs k (k + 1) (N + 2) (midL mf js) Out (m + 1 + 1)
          (by omega) (by omega), hpa, posL_ge N k (m + 1 + 1) (by omega)]
        exact h₁ balance
  keeps := hkeep
  makes := hmakes

/-- **The block duty of a lane placed at `j₀`** with its `N` chunks at the local cuts
`j₀ + cuts.pos i` (Lookup's `blockDutyN`, generic in how the mid chunks are proved; prove `hm` by
`fwd_mid_slice` and `placed_cuts_le`): entry `Bnd k → mf.cut j₀`, end `mf.cut (j₀ + L3.len) → …`. -/
def blockDutyPlaced (B : BFrame nP nO L) (Fs : Facts L) (mf : MidFrame nP nO L Lloc) (k : ℕ)
    {N : ℕ} (cuts : Cuts L3 N) (j₀ : ℕ) (Out : L.σ → Prop)
    (e₀ e₁ : Ensemble (F P) (ChunkPub nP nO)) (em : Fin N → Ensemble (F P) (ChunkPub nP nO))
    (h₀ : ∀ balance, e₀.Soundness balance (fun _ _ => True)
      (ChunkFwd (Bnd B Fs k) (mf.cut j₀) k k))
    (hm : ∀ (i : Fin N) balance, (em i).Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut (j₀ + cuts.pos i.val)) (mf.cut (j₀ + cuts.pos (i.val + 1))) k k))
    (h₁ : ∀ balance, e₁.Soundness balance (fun _ _ => True)
      (ChunkFwd (mf.cut (j₀ + L3.len)) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k
        (k + 1)))
    (hkeep : ∀ s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → B.Keep s')
    (hmakes : ∀ i s s', Fs.Inv k s → B.Keep s → L.Segment k (k + 1) s s' → Out s' →
      k < (Fs.fact i).made → (Fs.fact i).made ≤ k + 1 → k + 1 ≤ (Fs.fact i).used →
      (Fs.fact i).P s') :
    Duty B Fs k (k + 1) :=
  blockDutyL B Fs mf k (fun i => j₀ + cuts.pos i) Out e₀ e₁ em
    (by
      intro balance
      have h : j₀ + cuts.pos 0 = j₀ := by rw [cuts.zero, Nat.add_zero]
      show e₀.Soundness balance (fun _ _ => True)
        (ChunkFwd (Bnd B Fs k) (mf.cut (j₀ + cuts.pos 0)) k k)
      rw [h]; exact h₀ balance)
    hm
    (by
      intro balance
      show e₁.Soundness balance (fun _ _ => True)
        (ChunkFwd (mf.cut (j₀ + cuts.pos N)) (fun pub d s => B.ArmCut (k + 1) pub d s ∧ Out s) k
          (k + 1))
      rw [cuts.last]; exact h₁ balance)
    hkeep hmakes

/-- The bounds `fwd_mid_slice` needs for mid chunk `i` of a placed lane. -/
theorem placed_cuts_le {N : ℕ} (cuts : Cuts L3 N) (i : Fin N) :
    cuts.pos i.val ≤ cuts.pos (i.val + 1) ∧ cuts.pos (i.val + 1) ≤ L3.len := by
  refine ⟨cuts.mono i.val i.isLt, ?_⟩
  have := Join.Cuts.mono' cuts N (i.val + 1) i.isLt le_rfl
  rwa [cuts.last] at this

end FlashVerify.Contract.ChainSeq
