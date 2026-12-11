import FlashVerify.Contract.RunFacts
import FlashVerify.Contract.QFrame
import FlashVerify.Front.QChains

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The run's `Keep` over `Q` from the chains' local ones (ruling 260, 264; Composition (4), 15 Nov 2026): step 5 of `RunFacts`

Plan: `docs/lane-notes/composition-facts-keep-plan.md` (§3 item 5, §5 steps 4-5), on `composition/notes`. Ruling 260:
the concrete `Keep` over `Q` is Composition's (it supersedes `FrontQ.lean:20-23` for `Keep`; `Init` and `D.front`
stay with Front run stack). Ruling 264 Q3: `failed = none` does NOT go into `Keep`.

* **`keepOf KT KL KB`**: in a chain's phase, that chain's local `Keep` of its state; outside every phase, nothing.
* **`QFrameData.ofLocal D`**: `D` with `Keep := keepOf` of its own local frames' `Keep`s (no change to `QFrameData`).
* `Slot.armStep_eq_some`: a successful arm step is a local step of the chain from the slot's value.
* **`keepOf_key_step` / `keepOf_link_step` / `keepOf_proof_step`**: a run step at a block position of chain `c`
  keeps `keepOf`, given chain `c`'s local keeper there. The other chains on the same arm are out of phase after the
  step by Front run stack's `SlotsDisjoint` (`Front/QChains.lean`, proved at the concrete chains by `slotsDisjoint`);
  the other arms are untouched.
* **`keeps_key_block` / `keeps_link_block` / `keeps_proof_block`**: the same in exactly the shape of
  `QBlock.Duty.oneChunk`'s `keeps` field over `(ofLocal D).qB` and `runFacts`, with the chain's local keeper stated
  over its own position family `Pc` (as `ArmCut.hkeep₁` is over `facts₁`).

* **`makes_key_block` / `makes_link_block` / `makes_proof_block`**: `Duty.oneChunk`'s `makes` as `MakesFor` over
  `runFacts`: no phase span is made at a block's exit (`phaseSpanAt_made`), the other chains' lifted families are
  vacuous at `k + 1` (`liftR_off_*`), the stepping chain's is its local maker (which may read a local exit `OutL`);
  the set-once family `G` is the caller's (`hG`).
* **`inv_runFacts_one`**: `runFacts` at the front's exit `1` is key chain 1 in phase, its family at index `0`, and `G`
  at `1` (what `FrontQ.frontSpec_of_step`'s `hinv` owes).
* **`keeps_id`, `makes_lE`, `makes_fin`**: the two identity positions (§5 step 6, generic part): the state is
  unchanged, and what is made at `lb` / `total` held at `lE` / `fin` (`liftR_lb_of_lE`, `liftR_total_of_fin`).

**Layer.** The run-sequence layer: nothing about cells. **First callers:** Head's K6 `Duty.oneChunk` (keeps, makes)
and the block duties of the other chain lanes; `Duty.idStep` at `lE` and `fin`. Until one cites this file, PROVED,
NOT WIRED. **Not here:** the keepers and makers of the six real boundary steps (each reads what its concrete step
writes; with the boundary circuits, ruling 224), `inv_total`, EntryShapeBounds (ruling 289, statement from Prox).
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract

namespace Slot

variable {A T R : Type} (sl : Slot A T R)

/-- **A successful arm step is a local step**: the arm was in the phase, the chain stepped from the slot's value
to `t'`, and the new arm holds `t'` in the phase. -/
theorem armStep_eq_some {stp : ℕ → T → BlockWit → Option T} {i : ℕ} {a a' : A} {w : BlockWit}
    (h : sl.armStep stp i a w = some a') :
    sl.InPhase a ∧ ∃ t', stp i (sl.val a) w = some t' ∧ sl.val a' = t' ∧ sl.InPhase a' := by
  unfold Slot.armStep at h
  cases hg : sl.get? a with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨t, r⟩ := p
    rw [hg] at h
    simp only at h
    cases hs : stp i t w with
    | none => rw [hs] at h; cases h
    | some t' =>
      rw [hs] at h
      cases h
      have hv : sl.val a = t := by
        unfold Slot.val
        rw [hg]
        rfl
      refine ⟨?_, t', ?_, sl.val_mk t' r, sl.inPhase_mk t' r⟩
      · unfold Slot.InPhase
        rw [hg]
        rfl
      · rw [hv]
        exact hs

end Slot

noncomputable section Keep

variable {nP nO : ℕ} {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- Key chain `c`'s lens reads the slot's value. -/
theorem lensKey_get (c : Ch) (s : RunSt) :
    (lensKey (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s = (St.C.slT c).val s.armT := by
  cases c <;> rfl

/-- Proof chain `c`'s lens reads the slot's value. -/
theorem lensProof_get (c : Ch) (s : RunSt) :
    (lensProof (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s = (St.C.slB c).val s.armB := by
  cases c <;> rfl

/-- **The run's `Keep` from the chains' local ones** (plan §3 item 5): in a chain's phase, that chain's local
`Keep` of its state. Outside every phase it says nothing, so it holds at the start state vacuously. -/
def keepOf (KT : (c : Ch) → (St.C.LT c).σ → Prop) (KL : St.C.LL.σ → Prop)
    (KB : (c : Ch) → (St.C.LB c).σ → Prop) (s : RunSt) : Prop :=
  (∀ c, (St.C.slT c).InPhase s.armT → KT c ((St.C.slT c).val s.armT)) ∧
    (St.C.slL.InPhase s.armL → KL (St.C.slL.val s.armL)) ∧
    (∀ c, (St.C.slB c).InPhase s.armB → KB c ((St.C.slB c).val s.armB))

/-- **`D` with the run `Keep` built from its own local frames** (ruling 260: Composition sets `Keep`; the other
fields, `Init` and `front` among them, are `D`'s). -/
def QFrameData.ofLocal (D : QFrameData nP nO y BW inhB St) : QFrameData nP nO y BW inhB St :=
  { D with Keep := keepOf (St := St) (fun c => (D.BT c).Keep) D.BL.Keep (fun c => (D.BB c).Keep) }

theorem QFrameData.ofLocal_keep (D : QFrameData nP nO y BW inhB St) :
    (QFrameData.ofLocal D).Keep = keepOf (St := St) (fun c => (D.BT c).Keep) D.BL.Keep (fun c => (D.BB c).Keep) :=
  rfl

/-- **A run step at a key block position keeps `keepOf`**, given key chain `c`'s local keeper from the state's
own value. Key chains `c' ≠ c` are out of phase after the step (`SlotsDisjoint`); the link and proof arms are
untouched. -/
theorem keepOf_key_step (hD : SlotsDisjoint St.C) {KT : (c : Ch) → (St.C.LT c).σ → Prop}
    {KL : St.C.LL.σ → Prop} {KB : (c : Ch) → (St.C.LB c).σ → Prop} {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .key c i) {s s' : RunSt} (hseg : (Q y BW inhB St).Segment k (k + 1) s s')
    (hkeep : keepOf KT KL KB s)
    (hK : KT c ((St.C.slT c).val s.armT) →
      ∀ t', (St.C.LT c).Segment i (i + 1) ((St.C.slT c).val s.armT) t' → KT c t') :
    keepOf KT KL KB s' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change ((St.C.slT c).armStep (St.C.stpT c) i s.armT w.1).map s.putT = some s' at hw
  cases ha : (St.C.slT c).armStep (St.C.stpT c) i s.armT w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    cases hw
    obtain ⟨hph, t', hst, hval, hph'⟩ := (St.C.slT c).armStep_eq_some ha
    have hst' : (St.C.LT c).step i ((St.C.slT c).val s.armT) (cast (St.C.ωT c i).symm w.1) = some t' := hst
    obtain ⟨hT, hL, hB⟩ := hkeep
    refine ⟨fun c' hc' => ?_, hL, hB⟩
    rcases Classical.em (c' = c) with hcc | hcc
    · subst hcc
      show KT _ ((St.C.slT _).val a')
      rw [hval]
      exact hK (hT _ hph) t' (ChainSeq.segment_of_stepQ _ hst')
    · exact absurd hc' (hD.1 c c' (Ne.symm hcc) a' hph')

/-- **A run step at a link block position keeps `keepOf`**, given the link chain's local keeper. The link chain is
alone on `armL`; the key and proof arms are untouched. -/
theorem keepOf_link_step {KT : (c : Ch) → (St.C.LT c).σ → Prop}
    {KL : St.C.LL.σ → Prop} {KB : (c : Ch) → (St.C.LB c).σ → Prop} {k i : ℕ}
    (hk : y.posAt k = .link i) {s s' : RunSt} (hseg : (Q y BW inhB St).Segment k (k + 1) s s')
    (hkeep : keepOf KT KL KB s)
    (hK : KL (St.C.slL.val s.armL) →
      ∀ t', St.C.LL.Segment i (i + 1) (St.C.slL.val s.armL) t' → KL t') :
    keepOf KT KL KB s' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change (St.C.slL.armStep St.C.stpL i s.armL w.1).map s.putL = some s' at hw
  cases ha : St.C.slL.armStep St.C.stpL i s.armL w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    cases hw
    obtain ⟨hph, t', hst, hval, -⟩ := St.C.slL.armStep_eq_some ha
    have hst' : St.C.LL.step i (St.C.slL.val s.armL) (cast (St.C.ωL i).symm w.1) = some t' := hst
    obtain ⟨hT, hL, hB⟩ := hkeep
    refine ⟨hT, fun _ => ?_, hB⟩
    show KL (St.C.slL.val a')
    rw [hval]
    exact hK (hL hph) t' (ChainSeq.segment_of_stepQ _ hst')

/-- **A run step at a proof block position keeps `keepOf`**, given proof chain `c`'s local keeper. Proof chains
`c' ≠ c` are out of phase after the step (`SlotsDisjoint`); the key and link arms are untouched. -/
theorem keepOf_proof_step (hD : SlotsDisjoint St.C) {KT : (c : Ch) → (St.C.LT c).σ → Prop}
    {KL : St.C.LL.σ → Prop} {KB : (c : Ch) → (St.C.LB c).σ → Prop} {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .proof c i) {s s' : RunSt} (hseg : (Q y BW inhB St).Segment k (k + 1) s s')
    (hkeep : keepOf KT KL KB s)
    (hK : KB c ((St.C.slB c).val s.armB) →
      ∀ t', (St.C.LB c).Segment i (i + 1) ((St.C.slB c).val s.armB) t' → KB c t') :
    keepOf KT KL KB s' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change ((St.C.slB c).armStep (St.C.stpB c) i s.armB w.1).map s.putB = some s' at hw
  cases ha : (St.C.slB c).armStep (St.C.stpB c) i s.armB w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    cases hw
    obtain ⟨hph, t', hst, hval, hph'⟩ := (St.C.slB c).armStep_eq_some ha
    have hst' : (St.C.LB c).step i ((St.C.slB c).val s.armB) (cast (St.C.ωB c i).symm w.1) = some t' := hst
    obtain ⟨hT, hL, hB⟩ := hkeep
    refine ⟨hT, hL, fun c' hc' => ?_⟩
    rcases Classical.em (c' = c) with hcc | hcc
    · subst hcc
      show KB _ ((St.C.slB _).val a')
      rw [hval]
      exact hK (hB _ hph) t' (ChainSeq.segment_of_stepQ _ hst')
    · exact absurd hc' (hD.2 c c' (Ne.symm hcc) a' hph')

/-- **`keeps` of a key block duty** (`QBlock.Duty.oneChunk`'s field, over `(ofLocal D).qB` and `runFacts`), from
key chain `c`'s local keeper at local index `i` over its own position family. -/
theorem keeps_key_block (hD : SlotsDisjoint St.C) (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .key c i)
    (hK : ∀ t t', Pc.RT c i t → (D.BT c).Keep t → (St.C.LT c).Segment i (i + 1) t t' → (D.BT c).Keep t') :
    ∀ s s', (runFacts hI Pc G).Inv k s → (QFrameData.ofLocal D).Keep s →
      (Q y BW inhB St).Segment k (k + 1) s s' → (QFrameData.ofLocal D).Keep s' := by
  intro s s' hInv hkeep hseg
  rw [QFrameData.ofLocal_keep] at hkeep ⊢
  have hR := chainFacts_key Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  rw [lensKey_get] at hR
  exact keepOf_key_step hD hk hseg hkeep (fun hKt t' hs => hK _ t' hR hKt hs)

/-- **`keeps` of a link block duty**, from the link chain's local keeper at local index `i`. -/
theorem keeps_link_block (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ}
    (hk : y.posAt k = .link i)
    (hK : ∀ t t', Pc.RL i t → D.BL.Keep t → St.C.LL.Segment i (i + 1) t t' → D.BL.Keep t') :
    ∀ s s', (runFacts hI Pc G).Inv k s → (QFrameData.ofLocal D).Keep s →
      (Q y BW inhB St).Segment k (k + 1) s s' → (QFrameData.ofLocal D).Keep s' := by
  intro s s' hInv hkeep hseg
  rw [QFrameData.ofLocal_keep] at hkeep ⊢
  have hR := chainFacts_link Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  exact keepOf_link_step hk hseg hkeep (fun hKt t' hs => hK _ t' hR hKt hs)

/-- **`keeps` of a proof block duty**, from proof chain `c`'s local keeper at local index `i`. -/
theorem keeps_proof_block (hD : SlotsDisjoint St.C) (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .proof c i)
    (hK : ∀ t t', Pc.RB c i t → (D.BB c).Keep t → (St.C.LB c).Segment i (i + 1) t t' → (D.BB c).Keep t') :
    ∀ s s', (runFacts hI Pc G).Inv k s → (QFrameData.ofLocal D).Keep s →
      (Q y BW inhB St).Segment k (k + 1) s s' → (QFrameData.ofLocal D).Keep s' := by
  intro s s' hInv hkeep hseg
  rw [QFrameData.ofLocal_keep] at hkeep ⊢
  have hR := chainFacts_proof Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  rw [lensProof_get] at hR
  exact keepOf_proof_step hD hk hseg hkeep (fun hKt t' hs => hK _ t' hR hKt hs)

/-! ## The block makers (§5 step 5): what a block duty makes at `k + 1`

No phase span is made at a block's exit (each span is made just after a boundary, `phaseSpanAt_made`); of
`chainFacts`, only the stepping chain's own clause is live at `k + 1` (the others' guards fail, `liftR_off_*`), and
it is that chain's local maker; the set-once family `G` stays the caller's (`hG`). -/

/-- Boundary positions: no chain's block. -/
def IsBnd : Pos → Prop
  | .key _ _ => False
  | .link _ => False
  | .proof _ _ => False
  | _ => True

/-- **Every phase span is made just after a boundary position.** -/
theorem phaseSpanAt_made (hI : SpanIds y BW inhB St) (j : SpanIx) :
    ∃ b, (phaseSpanAt hI j).made = b + 1 ∧ IsBnd (y.posAt b) := by
  cases j with
  | key c =>
    cases c
    · exact ⟨0, rfl, by rw [Layout.posAt_front]; exact True.intro⟩
    · exact ⟨y.tc12, rfl, by rw [Layout.posAt_tc12]; exact True.intro⟩
    · exact ⟨y.tc23, rfl, by rw [Layout.posAt_tc23]; exact True.intro⟩
  | link => exact ⟨y.tl, rfl, by rw [Layout.posAt_tl]; exact True.intro⟩
  | proof c =>
    cases c
    · exact ⟨y.lb, rfl, by rw [Layout.posAt_lb]; exact True.intro⟩
    · exact ⟨y.c12, rfl, by rw [Layout.posAt_c12]; exact True.intro⟩
    · exact ⟨y.c23, rfl, by rw [Layout.posAt_c23]; exact True.intro⟩

/-- **A block duty makes no phase span** (its exit `k + 1` is no span's `made`). -/
theorem makesFor_phaseSpans_block (hI : SpanIds y BW inhB St)
    {B : FlashVerify.Contract.JoinB.BFrame nP nO (Q y BW inhB St)}
    {E : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)} {Out : RunSt → Prop} {k : ℕ}
    (hk : ¬ IsBnd (y.posAt k)) :
    FlashVerify.Contract.JoinB.MakesFor B E (phaseSpans hI) k (k + 1) Out := by
  intro j s s' _ _ _ _ h1 h2 _
  obtain ⟨b, hb, hB⟩ := phaseSpanAt_made hI j
  have h1' : k < (phaseSpanAt hI j).made := h1
  have h2' : (phaseSpanAt hI j).made ≤ k + 1 := h2
  have hbk : b = k := by omega
  subst hbk
  exact absurd hB hk

/-- A run step at a key block position: the new arm, the local step, the new value. -/
theorem key_step_parts {k i : ℕ} {c : Ch} (hk : y.posAt k = .key c i) {s s' : RunSt}
    (hseg : (Q y BW inhB St).Segment k (k + 1) s s') :
    ∃ a' t', s' = s.putT a' ∧ (St.C.slT c).InPhase s.armT ∧
      (St.C.LT c).Segment i (i + 1) ((St.C.slT c).val s.armT) t' ∧ (St.C.slT c).val a' = t' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change ((St.C.slT c).armStep (St.C.stpT c) i s.armT w.1).map s.putT = some s' at hw
  cases ha : (St.C.slT c).armStep (St.C.stpT c) i s.armT w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    obtain ⟨hph, t', hst, hval, -⟩ := (St.C.slT c).armStep_eq_some ha
    have hst' : (St.C.LT c).step i ((St.C.slT c).val s.armT) (cast (St.C.ωT c i).symm w.1) = some t' := hst
    exact ⟨a', t', (Option.some.inj hw).symm, hph, ChainSeq.segment_of_stepQ _ hst', hval⟩

/-- A run step at a link block position: the new arm, the local step, the new value. -/
theorem link_step_parts {k i : ℕ} (hk : y.posAt k = .link i) {s s' : RunSt}
    (hseg : (Q y BW inhB St).Segment k (k + 1) s s') :
    ∃ a' t', s' = s.putL a' ∧ St.C.slL.InPhase s.armL ∧
      St.C.LL.Segment i (i + 1) (St.C.slL.val s.armL) t' ∧ St.C.slL.val a' = t' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change (St.C.slL.armStep St.C.stpL i s.armL w.1).map s.putL = some s' at hw
  cases ha : St.C.slL.armStep St.C.stpL i s.armL w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    obtain ⟨hph, t', hst, hval, -⟩ := St.C.slL.armStep_eq_some ha
    have hst' : St.C.LL.step i (St.C.slL.val s.armL) (cast (St.C.ωL i).symm w.1) = some t' := hst
    exact ⟨a', t', (Option.some.inj hw).symm, hph, ChainSeq.segment_of_stepQ _ hst', hval⟩

/-- A run step at a proof block position: the new arm, the local step, the new value. -/
theorem proof_step_parts {k i : ℕ} {c : Ch} (hk : y.posAt k = .proof c i) {s s' : RunSt}
    (hseg : (Q y BW inhB St).Segment k (k + 1) s s') :
    ∃ a' t', s' = s.putB a' ∧ (St.C.slB c).InPhase s.armB ∧
      (St.C.LB c).Segment i (i + 1) ((St.C.slB c).val s.armB) t' ∧ (St.C.slB c).val a' = t' := by
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [Q_step_of_pos hk s w] at hw
  change ((St.C.slB c).armStep (St.C.stpB c) i s.armB w.1).map s.putB = some s' at hw
  cases ha : (St.C.slB c).armStep (St.C.stpB c) i s.armB w.1 with
  | none => rw [ha] at hw; cases hw
  | some a' =>
    rw [ha] at hw
    obtain ⟨hph, t', hst, hval, -⟩ := (St.C.slB c).armStep_eq_some ha
    have hst' : (St.C.LB c).step i ((St.C.slB c).val s.armB) (cast (St.C.ωB c i).symm w.1) = some t' := hst
    exact ⟨a', t', (Option.some.inj hw).symm, hph, ChainSeq.segment_of_stepQ _ hst', hval⟩

/-- **Off the stepping key chain, the lifted families are vacuous at `k + 1`** (their spans miss it). -/
theorem liftR_off_key (Pc : ChainPos St.C) {k i : ℕ} {c : Ch} (hk : y.posAt k = .key c i) (j : SpanIx)
    (hne : j ≠ SpanIx.key c) (s : RunSt) : liftR y inhB Pc j (k + 1) s := by
  obtain ⟨h1, h2, -⟩ := Layout.posAt_key_span hk
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  cases j with
  | key c' =>
    intro g1 g2
    exfalso
    cases c <;> cases c' <;> first
      | exact absurd rfl hne
      | (simp only [Layout.keyLo, Layout.keyHi] at h1 h2 g1 g2; omega)
  | link =>
    intro g1 g2
    exfalso
    cases c <;> (simp only [Layout.keyLo, Layout.keyHi] at h1 h2; omega)
  | proof c' =>
    intro g1 g2
    exfalso
    cases c <;> cases c' <;>
      (simp only [Layout.keyLo, Layout.keyHi, Layout.proofLo, Layout.proofEnd] at h1 h2 g1 g2; omega)

/-- **Off the link chain, the lifted families are vacuous at `k + 1`** for a link block position `k`. -/
theorem liftR_off_link (Pc : ChainPos St.C) {k i : ℕ} (hk : y.posAt k = .link i) (j : SpanIx)
    (hne : j ≠ SpanIx.link) (s : RunSt) : liftR y inhB Pc j (k + 1) s := by
  obtain ⟨h1, h2, -⟩ := Layout.posAt_link_span hk
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  cases j with
  | key c' =>
    intro g1 g2
    exfalso
    cases c' <;> (simp only [Layout.keyLo, Layout.keyHi] at g1 g2; omega)
  | link => exact absurd rfl hne
  | proof c' =>
    intro g1 g2
    exfalso
    cases c' <;> (simp only [Layout.proofLo, Layout.proofEnd] at g1 g2; omega)

/-- **Off the stepping proof chain, the lifted families are vacuous at `k + 1`.** -/
theorem liftR_off_proof (Pc : ChainPos St.C) {k i : ℕ} {c : Ch} (hk : y.posAt k = .proof c i) (j : SpanIx)
    (hne : j ≠ SpanIx.proof c) (s : RunSt) : liftR y inhB Pc j (k + 1) s := by
  obtain ⟨h1, h2, -⟩ := Layout.posAt_proof_span hk
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  cases j with
  | key c' =>
    intro g1 g2
    exfalso
    cases c <;> cases c' <;>
      (simp only [Layout.keyLo, Layout.keyHi, Layout.proofLo, Layout.proofHi] at h1 h2 g1 g2; omega)
  | link =>
    intro g1 g2
    exfalso
    cases c <;> (simp only [Layout.proofLo, Layout.proofHi] at h1 h2; omega)
  | proof c' =>
    intro g1 g2
    exfalso
    cases c <;> cases c' <;> first
      | exact absurd rfl hne
      | (simp only [Layout.proofLo, Layout.proofHi, Layout.proofEnd] at h1 h2 g1 g2; omega)

/-- **`makes` of a key block duty** (`QBlock.Duty.oneChunk`'s field, as `MakesFor` over `(ofLocal D).qB` and
`runFacts`): from key chain `c`'s local maker at local index `i` (which may read a local exit `OutL`, as
`ArmCut.hmakes₁` reads `failed = none`; ruling 264 Q3 keeps that out of `Keep`), and the caller's maker for `G`. -/
theorem makes_key_block (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .key c i) {Out : RunSt → Prop} {OutL : (St.C.LT c).σ → Prop}
    (hOut : ∀ s', Out s' → OutL ((St.C.slT c).val s'.armT))
    (hM : ∀ t t', Pc.RT c i t → (D.BT c).Keep t → (St.C.LT c).Segment i (i + 1) t t' → OutL t' →
      Pc.RT c (i + 1) t')
    (hG : FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) G k (k + 1) Out) :
    FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) (runFacts hI Pc G) k (k + 1)
      Out := by
  refine FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr
    ⟨makesFor_phaseSpans_block hI (by rw [hk]; exact fun h => h),
      FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr ⟨?_, hG⟩⟩
  refine FlashVerify.Contract.JoinB.makesFor_pos_iff.mpr ?_
  intro s s' hInv hkeep hseg hO _ j
  have hkeep' : keepOf (St := St) (fun c => (D.BT c).Keep) D.BL.Keep (fun c => (D.BB c).Keep) s := hkeep
  have hR := chainFacts_key Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  rw [lensKey_get] at hR
  obtain ⟨a', t', rfl, hph, hsegL, hval⟩ := key_step_parts hk hseg
  obtain ⟨h1, h2, hi⟩ := Layout.posAt_key_span hk
  rcases Classical.em (j = SpanIx.key c) with rfl | hne
  · intro _ _
    have he := y.keyHi_eq c
    have e : min (k + 1 - y.keyLo c) (y.keyCount c) = i + 1 := by
      rw [Nat.min_eq_left (by omega)]
      omega
    rw [e, lensKey_get]
    show Pc.RT c (i + 1) ((St.C.slT c).val a')
    have ho := hOut _ hO
    change OutL ((St.C.slT c).val a') at ho
    rw [hval] at ho ⊢
    exact hM _ t' hR (hkeep'.1 c hph) hsegL ho
  · exact liftR_off_key Pc hk j hne _

/-- **`makes` of a link block duty**, from the link chain's local maker at local index `i`. -/
theorem makes_link_block (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ}
    (hk : y.posAt k = .link i) {Out : RunSt → Prop} {OutL : St.C.LL.σ → Prop}
    (hOut : ∀ s', Out s' → OutL (St.C.slL.val s'.armL))
    (hM : ∀ t t', Pc.RL i t → D.BL.Keep t → St.C.LL.Segment i (i + 1) t t' → OutL t' → Pc.RL (i + 1) t')
    (hG : FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) G k (k + 1) Out) :
    FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) (runFacts hI Pc G) k (k + 1)
      Out := by
  refine FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr
    ⟨makesFor_phaseSpans_block hI (by rw [hk]; exact fun h => h),
      FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr ⟨?_, hG⟩⟩
  refine FlashVerify.Contract.JoinB.makesFor_pos_iff.mpr ?_
  intro s s' hInv hkeep hseg hO _ j
  have hkeep' : keepOf (St := St) (fun c => (D.BT c).Keep) D.BL.Keep (fun c => (D.BB c).Keep) s := hkeep
  have hR := chainFacts_link Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  obtain ⟨a', t', rfl, hph, hsegL, hval⟩ := link_step_parts hk hseg
  obtain ⟨h1, h2, hi⟩ := Layout.posAt_link_span hk
  rcases Classical.em (j = SpanIx.link) with rfl | hne
  · intro _ _
    have hl : y.lE = y.tl + 1 + y.l := rfl
    have e : min (k + 1 - (y.tl + 1)) y.l = i + 1 := by
      rw [Nat.min_eq_left (by omega)]
      omega
    rw [e]
    show Pc.RL (i + 1) (St.C.slL.val a')
    have ho := hOut _ hO
    change OutL (St.C.slL.val a') at ho
    rw [hval] at ho ⊢
    exact hM _ t' hR (hkeep'.2.1 hph) hsegL ho
  · exact liftR_off_link Pc hk j hne _

/-- **`makes` of a proof block duty**, from proof chain `c`'s local maker at local index `i`. -/
theorem makes_proof_block (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St) {k i : ℕ} {c : Ch}
    (hk : y.posAt k = .proof c i) {Out : RunSt → Prop} {OutL : (St.C.LB c).σ → Prop}
    (hOut : ∀ s', Out s' → OutL ((St.C.slB c).val s'.armB))
    (hM : ∀ t t', Pc.RB c i t → (D.BB c).Keep t → (St.C.LB c).Segment i (i + 1) t t' → OutL t' →
      Pc.RB c (i + 1) t')
    (hG : FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) G k (k + 1) Out) :
    FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) (runFacts hI Pc G) k (k + 1)
      Out := by
  refine FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr
    ⟨makesFor_phaseSpans_block hI (by rw [hk]; exact fun h => h),
      FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr ⟨?_, hG⟩⟩
  refine FlashVerify.Contract.JoinB.makesFor_pos_iff.mpr ?_
  intro s s' hInv hkeep hseg hO _ j
  have hkeep' : keepOf (St := St) (fun c => (D.BT c).Keep) D.BL.Keep (fun c => (D.BB c).Keep) s := hkeep
  have hR := chainFacts_proof Pc hk (chainFacts_of_runFacts hI Pc G hInv)
  rw [lensProof_get] at hR
  obtain ⟨a', t', rfl, hph, hsegL, hval⟩ := proof_step_parts hk hseg
  obtain ⟨h1, h2, hi⟩ := Layout.posAt_proof_span hk
  rcases Classical.em (j = SpanIx.proof c) with rfl | hne
  · intro _ _
    have he := y.proofHi_eq c
    have e : min (k + 1 - y.proofLo c) (y.proofCount c) = i + 1 := by
      rw [Nat.min_eq_left (by omega)]
      omega
    rw [e, lensProof_get]
    show Pc.RB c (i + 1) ((St.C.slB c).val a')
    have ho := hOut _ hO
    change OutL ((St.C.slB c).val a') at ho
    rw [hval] at ho ⊢
    exact hM _ t' hR (hkeep'.2.2 c hph) hsegL ho
  · exact liftR_off_proof Pc hk j hne _

/-! ## The two identity positions `lE`, `fin` (§5 step 6, the generic part)

The step leaves the state alone (`SpanIds`), so `keeps` is free, and what is made at `lE + 1 = lb` (resp.
`fin + 1 = total`) is what held at `lE` (resp. `fin`): no phase span is made there, and the clamp keeps the link
chain (resp. proof chain 3) at its last index. -/

/-- **A duty makes no phase span** when no span is made at its exit. -/
theorem makesFor_phaseSpans_none (hI : SpanIds y BW inhB St)
    {B : FlashVerify.Contract.JoinB.BFrame nP nO (Q y BW inhB St)}
    {E : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)} {Out : RunSt → Prop} {k : ℕ}
    (hk : ∀ j, (phaseSpanAt hI j).made ≠ k + 1) :
    FlashVerify.Contract.JoinB.MakesFor B E (phaseSpans hI) k (k + 1) Out := by
  intro j s s' _ _ _ _ h1 h2 _
  have h1' : k < (phaseSpanAt hI j).made := h1
  have h2' : (phaseSpanAt hI j).made ≤ k + 1 := h2
  exact absurd (by omega) (hk j)

/-- No phase span is made at `lb` or at `total` (each span's `made` is a chain's first block position). -/
theorem phaseSpanAt_made_ne (hI : SpanIds y BW inhB St) (j : SpanIx) :
    (phaseSpanAt hI j).made ≠ y.lE + 1 ∧ (phaseSpanAt hI j).made ≠ y.fin + 1 := by
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  cases j with
  | key c =>
    cases c
    · show 1 ≠ y.lE + 1 ∧ 1 ≠ y.fin + 1
      constructor <;> omega
    · show y.tc12 + 1 ≠ y.lE + 1 ∧ y.tc12 + 1 ≠ y.fin + 1
      constructor <;> omega
    · show y.tc23 + 1 ≠ y.lE + 1 ∧ y.tc23 + 1 ≠ y.fin + 1
      constructor <;> omega
  | link =>
    show y.tl + 1 ≠ y.lE + 1 ∧ y.tl + 1 ≠ y.fin + 1
    constructor <;> omega
  | proof c =>
    cases c
    · show y.lb + 1 ≠ y.lE + 1 ∧ y.lb + 1 ≠ y.fin + 1
      constructor <;> omega
    · show y.c12 + 1 ≠ y.lE + 1 ∧ y.c12 + 1 ≠ y.fin + 1
      constructor <;> omega
    · show y.c23 + 1 ≠ y.lE + 1 ∧ y.c23 + 1 ≠ y.fin + 1
      constructor <;> omega

/-- **The lifted families at `lb` are those at `lE`**: the link chain's is clamped at `l` at both; the others
are vacuous at `lb`. -/
theorem liftR_lb_of_lE (Pc : ChainPos St.C) (j : SpanIx) (s : RunSt) (h : liftR y inhB Pc j y.lE s) :
    liftR y inhB Pc j y.lb s := by
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  have hl : y.lE = y.tl + 1 + y.l := rfl
  cases j with
  | key c =>
    intro g1 g2
    exfalso
    cases c <;> (simp only [Layout.keyLo, Layout.keyHi] at g1 g2; omega)
  | link =>
    intro g1 g2
    have hR := h (by omega) (by omega)
    rw [Nat.min_eq_right (by omega)] at hR
    rw [Nat.min_eq_right (by omega)]
    exact hR
  | proof c =>
    intro g1 g2
    exfalso
    cases c <;> (simp only [Layout.proofLo, Layout.proofEnd] at g1 g2; omega)

/-- **The lifted families at `total` are those at `fin`**: proof chain 3's is clamped at `b₃` at both; the others
are vacuous at `fin + 1`. -/
theorem liftR_total_of_fin (Pc : ChainPos St.C) (j : SpanIx) (s : RunSt) (h : liftR y inhB Pc j y.fin s) :
    liftR y inhB Pc j (y.fin + 1) s := by
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  have hf : y.fin = y.c23 + 1 + y.b₃ := rfl
  cases j with
  | key c =>
    intro g1 g2
    exfalso
    cases c <;> (simp only [Layout.keyLo, Layout.keyHi] at g1 g2; omega)
  | link =>
    intro g1 g2
    exfalso
    omega
  | proof c =>
    cases c
    · intro g1 g2
      exfalso
      simp only [Layout.proofLo, Layout.proofEnd] at g1 g2
      omega
    · intro g1 g2
      exfalso
      simp only [Layout.proofLo, Layout.proofEnd] at g1 g2
      omega
    · intro g1 g2
      have hR := h (by simp only [Layout.proofLo] at g1 ⊢; omega) (by simp only [Layout.proofEnd]; omega)
      simp only [Layout.proofLo, Layout.proofCount] at hR ⊢
      rw [Nat.min_eq_right (by omega)] at hR
      rw [Nat.min_eq_right (by omega)]
      exact hR

/-- **`keeps` at an identity position**: the state is unchanged. -/
theorem keeps_id {B : FlashVerify.Contract.JoinB.BFrame nP nO (Q y BW inhB St)}
    {E : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)} {k : ℕ}
    (hid : ∀ (s s' : RunSt) (w : QWit BW k), (Q y BW inhB St).step k s w = some s' → s' = s) :
    ∀ s s', E.Inv k s → B.Keep s → (Q y BW inhB St).Segment k (k + 1) s s' → B.Keep s' := by
  intro s s' _ hK hseg
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [hid s s' w hw]
  exact hK

/-- **`makes` of the `lE` identity duty**: what is made at `lb` held at `lE` (the caller's maker for `G`). -/
theorem makes_lE (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St)
    {Out : RunSt → Prop}
    (hG : FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) G y.lE (y.lE + 1) Out) :
    FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) (runFacts hI Pc G)
      y.lE (y.lE + 1) Out := by
  refine FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr
    ⟨makesFor_phaseSpans_none hI (fun j => (phaseSpanAt_made_ne hI j).1),
      FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr ⟨?_, hG⟩⟩
  refine FlashVerify.Contract.JoinB.makesFor_pos_iff.mpr ?_
  intro s s' hInv _ hseg _ _ j
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [hI.lE s s' w hw]
  exact liftR_lb_of_lE Pc j s ((inv_chainFacts Pc).mp (chainFacts_of_runFacts hI Pc G hInv) j)

/-- **`makes` of the `fin` identity duty**: what is made at `total` held at `fin` (the caller's maker for `G`). -/
theorem makes_fin (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (D : QFrameData nP nO y BW inhB St)
    {Out : RunSt → Prop}
    (hG : FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) G y.fin (y.fin + 1)
      Out) :
    FlashVerify.Contract.JoinB.MakesFor (QFrameData.ofLocal D).qB (runFacts hI Pc G) (runFacts hI Pc G)
      y.fin (y.fin + 1) Out := by
  refine FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr
    ⟨makesFor_phaseSpans_none hI (fun j => (phaseSpanAt_made_ne hI j).2),
      FlashVerify.Contract.JoinB.makesFor_sum_iff.mpr ⟨?_, hG⟩⟩
  refine FlashVerify.Contract.JoinB.makesFor_pos_iff.mpr ?_
  intro s s' hInv _ hseg _ _ j
  obtain ⟨w, hw⟩ := step_of_segment_one hseg
  rw [hI.fin s s' w hw]
  exact liftR_total_of_fin Pc j s ((inv_chainFacts Pc).mp (chainFacts_of_runFacts hI Pc G hInv) j)

/-! ## The run family at the front's exit `k₀ = 1` (`FrontQ.frontSpec_of_step`'s `hinv`) -/

/-- **`runFacts` at `1`**: key chain 1 in its phase, its family at local index `0`, and `G` at `1`. This is what the
front duty owes (`FrontQ.frontSpec_of_step`'s `hinv`). -/
theorem inv_runFacts_one (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) (s : RunSt) :
    (runFacts hI Pc G).Inv 1 s ↔
      (St.C.slT .one).InPhase s.armT ∧ Pc.RT .one 0 ((St.C.slT .one).val s.armT) ∧ G.Inv 1 s := by
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  have hmin : min (1 - y.keyLo .one) (y.keyCount .one) = 0 := by
    show min (1 - 1) y.t₁ = 0
    rw [Nat.sub_self, Nat.zero_min]
  rw [inv_runFacts]
  constructor
  · rintro ⟨hS, hC, hG⟩
    refine ⟨hS (SpanIx.key .one) le_rfl (show 1 ≤ y.tc12 by omega), ?_, hG⟩
    have hR := hC (SpanIx.key .one) le_rfl (show 1 ≤ y.keyHi .one by show 1 ≤ y.tc12; omega)
    rw [hmin, lensKey_get] at hR
    exact hR
  · rintro ⟨hph, hR, hG⟩
    refine ⟨fun j h1 h2 => ?_, fun j => ?_, hG⟩
    · cases j with
      | key c =>
        cases c
        · exact hph
        · exfalso
          have h1' : y.tc12 + 1 ≤ 1 := h1
          omega
        · exfalso
          have h1' : y.tc23 + 1 ≤ 1 := h1
          omega
      | link =>
        exfalso
        have h1' : y.tl + 1 ≤ 1 := h1
        omega
      | proof c =>
        exfalso
        cases c
        · have h1' : y.lb + 1 ≤ 1 := h1
          omega
        · have h1' : y.c12 + 1 ≤ 1 := h1
          omega
        · have h1' : y.c23 + 1 ≤ 1 := h1
          omega
    · cases j with
      | key c =>
        cases c
        · intro _ _
          rw [hmin, lensKey_get]
          exact hR
        · intro g1 _
          exfalso
          simp only [Layout.keyLo] at g1
          omega
        · intro g1 _
          exfalso
          simp only [Layout.keyLo] at g1
          omega
      | link =>
        intro g1 _
        exfalso
        omega
      | proof c =>
        intro g1 _
        exfalso
        cases c <;> (simp only [Layout.proofLo] at g1; omega)

end Keep

end FlashVerify.Front.RunSt
