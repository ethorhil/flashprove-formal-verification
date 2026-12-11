import FlashVerify.Contract.Q
import FlashVerify.Front.BndSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The run's phase spans over `Q` (ruling 260, 264; Composition (3), 15 Nov 2026): step 1 of `RunFacts`

Plan: `docs/lane-notes/composition-facts-keep-plan.md` on `composition/notes` (§3 item 2, §5 step 1), ruled by Lead 6
(264: phase-SPAN intervals REPLACE `phaseFacts`). **Why:** `PhaseAt` is `True` at a boundary position
(`Q.lean`, `PhaseAt`), `cutQ` has no phase conjunct and `QLens.get` is total, yet the boundary steps refuse unless the
arm is in the old chain's phase (`BndSteps.stepC12`, `stepFin`). So `Bnd k` at a boundary gave the boundary duty
nothing to run its step on. A phase SPAN is made at the chain's first block position and used up to and including its
END position `hi` (the boundary that ends it), so `Facts.Inv hi` carries the phase there.

* `Slot.armStep_inPhase`: a successful arm step lands in the phase (it writes `build`).
* `step_of_segment_one`: a one-step segment is one step.
* **`phaseSpanOf`**: the span `[lo, hi]` of a chain given through `blockLens`'s data (`hdisp`, the tie of `Q.step` to
  the slot at the chain's block positions). Its `P` is exactly `blockLens … .Ph`.
* `phaseSpanOfId`: the same span carried one more position, across a step that is the identity
  (hypothesis `hid`; the link chain's `lE` and proof chain 3's `fin`, which `BndSteps.stepLE` / `stepFin` are, are
  not known to a generic `St.bnd`).
* The seven instances `phaseSpanKey`, `phaseSpanLink`, `phaseSpanProof` (same `hdisp` proofs as `lensKey` …).

**Step 2 (Composition (4)):** `Layout.posAt_spec` (`posAt` read backwards) and `posAt_key_span` / `posAt_link_span` /
`posAt_proof_span`; `SpanIx`, the named hypothesis `SpanIds` (the identity steps at `lE` and `fin`) with its concrete
discharge `spanIds_qSteps`; the family **`phaseSpans`**; **`phaseAt_of_inv`** and `phaseAt_of_inv_sum`.

**Steps 3-4 (Composition (4)):** `ChainPos` (the chains' local position families, data; `ChainPos.trivial` is the
NAMED placeholder), `liftR` (guard + clamp, plan F3), **`chainFacts`** with `chainFacts_key` / `_link` / `_proof` (block
positions) and `_keyEnd` / `_linkEnd` / `_proofEnd` (END positions, what boundary duties read), and the run family
**`runFacts hI Pc G := phaseSpans ⊕ chainFacts ⊕ G`** with `inv_runFacts`, `phaseAt_of_runFacts`.

**Not here (§5 steps 5-7, owed by the Composition seat):** `keepOf` / `QFrameData.ofLocal` (with Front run stack's
`Front.RunSt.SlotsDisjoint`, `Front/QChains.lean`, on main), the run-level `makes`/`keeps` lemmas, `inv_total`.

**First caller (rulings 216/218/220):** the run `Facts` family (§5 step 4) and through it the six boundary duties'
instances (`Contract/QBoundary.lean`, `QFrameData.<k>Duty`). Until then, PROVED, NOT WIRED.
-/

namespace FlashVerify.Front.RunSt

open FlashVerify.Contract

namespace Slot

variable {A T R : Type} (sl : Slot A T R)

/-- **A successful arm step lands in the phase.** -/
theorem armStep_inPhase {stp : ℕ → T → BlockWit → Option T} {i : ℕ} {a a' : A} {w : BlockWit}
    (h : sl.armStep stp i a w = some a') : sl.InPhase a' := by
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
      exact sl.inPhase_mk t' r

end Slot

/-- **A one-step segment is one step.** -/
theorem step_of_segment_one {Q : SeqSpec} {k : ℕ} {s s' : Q.σ} (h : Q.Segment k (k + 1) s s') :
    ∃ w, Q.step k s w = some s' := by
  obtain ⟨ws, h⟩ := h
  rw [show k + 1 - k = 1 by omega] at h
  refine ⟨ws k, ?_⟩
  change (Q.step k s (ws k)).bind (Q.runFrom ws (k + 1) 0) = some s' at h
  cases hs : Q.step k s (ws k) with
  | none => rw [hs] at h; cases h
  | some u => rw [hs] at h; exact h

noncomputable section Spans

variable {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}
variable {A FrA R : Type} {L : SeqSpec}

/-- **The phase span of one chain**, `[lo, hi]`: in the chain's phase from its first block position to its END
position `hi` (the boundary that ends it) inclusive. The frame is `hdisp` and `armStep_inPhase`. -/
def phaseSpanOf (al : ArmLens A FrA) (sl : Slot A L.σ R) (hω : ∀ j, L.ω j = BlockWit) (off lo hi : ℕ)
    (hdisp : ∀ (k : ℕ) (s : RunSt) (w : QWit BW k), lo ≤ k → k < hi →
      (Q y BW inhB St).step k s w =
        (sl.armStep (fun i t v => L.step i t (cast (hω i).symm v)) (k - off) (al.getA s) w.1).map
          (al.putA s)) :
    FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) where
  made := lo
  used := hi
  P s := sl.InPhase (al.getA s)
  frame k s s' hlo hhi _ hseg := by
    obtain ⟨w, hw⟩ := step_of_segment_one hseg
    rw [hdisp k s w hlo hhi] at hw
    cases ha : sl.armStep (fun i t v => L.step i t (cast (hω i).symm v)) (k - off) (al.getA s) w.1 with
    | none => rw [ha] at hw; cases hw
    | some a' =>
      rw [ha] at hw
      cases hw
      rw [al.getA_putA]
      exact sl.armStep_inPhase ha

/-- **A span carried across one identity step**: if the step at `hi` leaves the state alone, the span reaches
`hi + 1` (the link chain's `lE`, proof chain 3's `fin`). -/
def phaseSpanOfId (f : FlashVerify.Contract.JoinB.Fact (Q y BW inhB St))
    (hid : ∀ (s s' : RunSt) (w : QWit BW f.used), (Q y BW inhB St).step f.used s w = some s' → s' = s) :
    FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) where
  made := f.made
  used := f.used + 1
  P := f.P
  frame k s s' hlo hhi hp hseg := by
    rcases Nat.lt_or_ge k f.used with hk | hk
    · exact f.frame k s s' hlo hk hp hseg
    · have hk' : k = f.used := by omega
      subst hk'
      obtain ⟨w, hw⟩ := step_of_segment_one hseg
      rw [hid s s' w hw]
      exact hp

/-- **Key chain `c`'s phase span** (the same `hdisp` as `lensKey`). -/
def phaseSpanKey (c : Ch) : FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) :=
  match c with
  | .one =>
    phaseSpanOf armLensT (St.C.slT .one) (St.C.ωT .one) 1 1 y.tc12
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_one (by omega) hhi) s w]; rfl)
  | .two =>
    phaseSpanOf armLensT (St.C.slT .two) (St.C.ωT .two) (y.tc12 + 1) (y.tc12 + 1) y.tc23
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_two (by omega) hhi) s w]; rfl)
  | .three =>
    phaseSpanOf armLensT (St.C.slT .three) (St.C.ωT .three) (y.tc23 + 1) (y.tc23 + 1) y.tl
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_key_three (by omega) hhi) s w]; rfl)

/-- **The link chain's phase span** to `lE` (the same `hdisp` as `lensLink`); `phaseSpanOfId` carries it to `lb`. -/
def phaseSpanLink : FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) :=
  phaseSpanOf armLensL St.C.slL St.C.ωL (y.tl + 1) (y.tl + 1) y.lE
    (fun k s w hlo hhi => by
      rw [Q_step_of_pos (Layout.posAt_link (by omega) hhi) s w]; rfl)

/-- **Proof chain `c`'s phase span** (the same `hdisp` as `lensProof`); for chain 3, `phaseSpanOfId` carries it
to `total`. -/
def phaseSpanProof (c : Ch) : FlashVerify.Contract.JoinB.Fact (Q y BW inhB St) :=
  match c with
  | .one =>
    phaseSpanOf armLensB (St.C.slB .one) (St.C.ωB .one) (y.lb + 1) (y.lb + 1) y.c12
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_one (by omega) hhi) s w]; rfl)
  | .two =>
    phaseSpanOf armLensB (St.C.slB .two) (St.C.ωB .two) (y.c12 + 1) (y.c12 + 1) y.c23
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_two (by omega) hhi) s w]; rfl)
  | .three =>
    phaseSpanOf armLensB (St.C.slB .three) (St.C.ωB .three) (y.c23 + 1) (y.c23 + 1) y.fin
      (fun k s w hlo hhi => by
        rw [Q_step_of_pos (Layout.posAt_proof_three (by omega) hhi) s w]; rfl)

/-- **The span's predicate is the lens's phase** (proof chain 1; the others are the same by `rfl`). -/
theorem phaseSpanProof_one_P (s : RunSt) :
    (phaseSpanProof (y := y) (BW := BW) (inhB := inhB) (St := St) .one).P s ↔
      (lensProof (y := y) (BW := BW) (inhB := inhB) (St := St) .one).Ph s :=
  Iff.rfl

/-- **At its END position the span is live** (made ≤ hi ≤ used): `Facts.Inv` at the boundary `c12` gives proof
chain 1's phase, what `stepC12` reads. -/
theorem phaseSpanProof_one_live (hle : y.lb + 1 ≤ y.c12) :
    (phaseSpanProof (y := y) (BW := BW) (inhB := inhB) (St := St) .one).made ≤ y.c12 ∧
      y.c12 ≤ (phaseSpanProof (y := y) (BW := BW) (inhB := inhB) (St := St) .one).used :=
  ⟨hle, le_rfl⟩

end Spans

/-! ## Step 2 (ruling 264): `posAt` read backwards, the span family, `phaseAt_of_inv`

Composition (4), 15 Nov 2026. `phaseSpans` is the seven spans as one `Facts` family; `phaseAt_of_inv` gives
`Q.PhaseAt` from its `Inv`, so `QBlock.ph_of_phaseAt_proof` keeps working once `phaseSpans` replaces `phaseFacts`
in the run family (§5 step 4). The two identity steps (`lE`, `fin`) are a named hypothesis `SpanIds`, discharged at
the concrete `Bnd.qSteps` by `spanIds_qSteps`. -/

namespace Layout

variable (y : Layout)

/-- First block position of key chain `c`. -/
def keyLo : Ch → ℕ
  | .one => 1
  | .two => y.tc12 + 1
  | .three => y.tc23 + 1

/-- END position of key chain `c` (the boundary that ends it). -/
def keyHi : Ch → ℕ
  | .one => y.tc12
  | .two => y.tc23
  | .three => y.tl

/-- First block position of proof chain `c`. -/
def proofLo : Ch → ℕ
  | .one => y.lb + 1
  | .two => y.c12 + 1
  | .three => y.c23 + 1

/-- END position of proof chain `c` (the boundary that ends it). -/
def proofHi : Ch → ℕ
  | .one => y.c12
  | .two => y.c23
  | .three => y.fin

/-- **What `posAt k` says about `k`**: a block position lies in its chain's block range, at the local index
`k - lo`. Boundary positions say nothing. -/
def PosSpan (k : ℕ) : Pos → Prop
  | .key c i => y.keyLo c ≤ k ∧ k < y.keyHi c ∧ i = k - y.keyLo c
  | .link i => y.tl + 1 ≤ k ∧ k < y.lE ∧ i = k - (y.tl + 1)
  | .proof c i => y.proofLo c ≤ k ∧ k < y.proofHi c ∧ i = k - y.proofLo c
  | _ => True

variable {y}

/-- Past `fin`, `posAt` reports `fin` (unreachable: `Q.len = total = fin + 1`). -/
theorem posAt_gt_fin {k : ℕ} (h : y.fin < k) : y.posAt k = .fin := by
  have ho := y.boundary_order
  unfold posAt
  rw [if_neg (show ¬ (k = 0) by omega),
    if_neg (show ¬ (k < y.tc12) by omega),
    if_neg (show ¬ (k = y.tc12) by omega),
    if_neg (show ¬ (k < y.tc23) by omega),
    if_neg (show ¬ (k = y.tc23) by omega),
    if_neg (show ¬ (k < y.tl) by omega),
    if_neg (show ¬ (k = y.tl) by omega),
    if_neg (show ¬ (k < y.lE) by omega),
    if_neg (show ¬ (k = y.lE) by omega),
    if_neg (show ¬ (k = y.lb) by omega),
    if_neg (show ¬ (k < y.c12) by omega),
    if_neg (show ¬ (k = y.c12) by omega),
    if_neg (show ¬ (k < y.c23) by omega),
    if_neg (show ¬ (k = y.c23) by omega),
    if_neg (show ¬ (k < y.fin) by omega)]

/-- **`posAt` read backwards**, at every `k`. -/
theorem posAt_spec (k : ℕ) : y.PosSpan k (y.posAt k) := by
  have ho := y.boundary_order
  have hlb : y.lb = y.lE + 1 := rfl
  have hk : k = 0 ∨ (0 < k ∧ k < y.tc12) ∨ k = y.tc12 ∨ (y.tc12 < k ∧ k < y.tc23) ∨ k = y.tc23 ∨
      (y.tc23 < k ∧ k < y.tl) ∨ k = y.tl ∨ (y.tl < k ∧ k < y.lE) ∨ k = y.lE ∨ k = y.lb ∨
      (y.lb < k ∧ k < y.c12) ∨ k = y.c12 ∨ (y.c12 < k ∧ k < y.c23) ∨ k = y.c23 ∨
      (y.c23 < k ∧ k < y.fin) ∨ k = y.fin ∨ y.fin < k := by
    omega
  rcases hk with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl |
      ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | h1
  · rw [posAt_front]; exact True.intro
  · rw [posAt_key_one h1 h2]
    simp only [PosSpan, keyLo, keyHi, and_true]
    omega
  · rw [posAt_tc12]; exact True.intro
  · rw [posAt_key_two h1 h2]
    simp only [PosSpan, keyLo, keyHi, and_true]
    omega
  · rw [posAt_tc23]; exact True.intro
  · rw [posAt_key_three h1 h2]
    simp only [PosSpan, keyLo, keyHi, and_true]
    omega
  · rw [posAt_tl]; exact True.intro
  · rw [posAt_link h1 h2]
    simp only [PosSpan, and_true]
    omega
  · rw [posAt_lE]; exact True.intro
  · rw [posAt_lb]; exact True.intro
  · rw [posAt_proof_one h1 h2]
    simp only [PosSpan, proofLo, proofHi, and_true]
    omega
  · rw [posAt_c12]; exact True.intro
  · rw [posAt_proof_two h1 h2]
    simp only [PosSpan, proofLo, proofHi, and_true]
    omega
  · rw [posAt_c23]; exact True.intro
  · rw [posAt_proof_three h1 h2]
    simp only [PosSpan, proofLo, proofHi, and_true]
    omega
  · rw [posAt_fin]; exact True.intro
  · rw [posAt_gt_fin h1]; exact True.intro

/-- A key block position lies in key chain `c`'s range. -/
theorem posAt_key_span {k i : ℕ} {c : Ch} (h : y.posAt k = .key c i) :
    y.keyLo c ≤ k ∧ k < y.keyHi c ∧ i = k - y.keyLo c := by
  have hs := posAt_spec (y := y) k
  rw [h] at hs
  exact hs

/-- A link block position lies in the link chain's range. -/
theorem posAt_link_span {k i : ℕ} (h : y.posAt k = .link i) :
    y.tl + 1 ≤ k ∧ k < y.lE ∧ i = k - (y.tl + 1) := by
  have hs := posAt_spec (y := y) k
  rw [h] at hs
  exact hs

/-- A proof block position lies in proof chain `c`'s range. -/
theorem posAt_proof_span {k i : ℕ} {c : Ch} (h : y.posAt k = .proof c i) :
    y.proofLo c ≤ k ∧ k < y.proofHi c ∧ i = k - y.proofLo c := by
  have hs := posAt_spec (y := y) k
  rw [h] at hs
  exact hs

end Layout

/-- The seven chains, as the index of the span family. -/
inductive SpanIx
  | key (c : Ch)
  | link
  | proof (c : Ch)

/-- **The two identity steps** (a named hypothesis): `Q`'s step at `lE` and at `fin` leaves the state alone when
it succeeds. Not known to a generic `St.bnd`; `spanIds_qSteps` discharges it at the concrete `Bnd.qSteps`. -/
structure SpanIds (y : Layout) (BW : ℕ → Type) (inhB : ∀ k, Nonempty (BW k)) (St : QSteps BW) : Prop where
  lE : ∀ (s s' : RunSt) (w : QWit BW y.lE), (Q y BW inhB St).step y.lE s w = some s' → s' = s
  fin : ∀ (s s' : RunSt) (w : QWit BW y.fin), (Q y BW inhB St).step y.fin s w = some s' → s' = s

noncomputable section SpanFamily

variable {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- **The span of each chain**; the link chain's reaches `lb` and proof chain 3's reaches `total`, carried across
the identity steps at `lE` and `fin`. -/
def phaseSpanAt (hI : SpanIds y BW inhB St) : SpanIx → FlashVerify.Contract.JoinB.Fact (Q y BW inhB St)
  | .key c => phaseSpanKey c
  | .link => phaseSpanOfId (phaseSpanLink (y := y) (BW := BW) (inhB := inhB) (St := St))
      (fun s s' w h => hI.lE s s' w h)
  | .proof .one => phaseSpanProof .one
  | .proof .two => phaseSpanProof .two
  | .proof .three => phaseSpanOfId (phaseSpanProof (y := y) (BW := BW) (inhB := inhB) (St := St) .three)
      (fun s s' w h => hI.fin s s' w h)

/-- **The run's phase spans as one family** (ruling 264: this REPLACES `phaseFacts` in the run family). -/
def phaseSpans (hI : SpanIds y BW inhB St) : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St) :=
  ⟨SpanIx, phaseSpanAt hI⟩

/-- **`phaseAt_of_inv`**: the span family's invariant gives `Q.PhaseAt` at every position, so
`QBlock.ph_of_phaseAt_proof` keeps working after `phaseFacts` is dropped. -/
theorem phaseAt_of_inv (hI : SpanIds y BW inhB St) {k : ℕ} {s : RunSt} (h : (phaseSpans hI).Inv k s) :
    PhaseAt y St.C k s := by
  have hs := Layout.posAt_spec (y := y) k
  unfold PhaseAt
  generalize y.posAt k = p at hs ⊢
  cases p
  case key c _ =>
    obtain ⟨h1, h2, -⟩ := hs
    cases c
    · exact h (SpanIx.key .one) h1 h2.le
    · exact h (SpanIx.key .two) h1 h2.le
    · exact h (SpanIx.key .three) h1 h2.le
  case link _ =>
    obtain ⟨h1, h2, -⟩ := hs
    exact h SpanIx.link h1 (show k ≤ y.lE + 1 by omega)
  case proof c _ =>
    obtain ⟨h1, h2, -⟩ := hs
    cases c
    · exact h (SpanIx.proof .one) h1 h2.le
    · exact h (SpanIx.proof .two) h1 h2.le
    · exact h (SpanIx.proof .three) h1 (Nat.le_succ_of_le h2.le)
  all_goals exact True.intro

/-- The same for any family with the spans as its left summand (the run family of §5 step 4). -/
theorem phaseAt_of_inv_sum (hI : SpanIds y BW inhB St) {G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)}
    {k : ℕ} {s : RunSt} (h : ((phaseSpans hI).sum G).Inv k s) : PhaseAt y St.C k s :=
  phaseAt_of_inv hI (FlashVerify.Contract.JoinB.Facts.inv_sum.mp h).1

/-- **At the concrete steps the two identities hold**: `stepLE` is `some s`, and `stepFin` returns its input when
it succeeds (`Bnd.stepFin_eq_some`). -/
theorem spanIds_qSteps {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type}
    {inhB : ∀ _ : ℕ, Nonempty (Bnd.BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)} (y : Layout) (C : QChains)
    (PT : Bnd.ArmTPub WF WS₁ WJ WS₂ WTl) (PL : Bnd.ArmLbPub WLb) (PB : Bnd.ArmBPub W₁ W₂ WJB) :
    SpanIds y (fun _ => Bnd.BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) inhB (Bnd.qSteps y C PT PL PB) := by
  refine ⟨fun s s' w h => ?_, fun s s' w h => ?_⟩
  · rw [Q_step_lE] at h
    change Bnd.bndAt y PT PL PB y.lE s w.2 = some s' at h
    rw [Bnd.bndAt_lE] at h
    unfold Bnd.stepLE at h
    exact (Option.some.inj h).symm
  · rw [Q_step_fin] at h
    change Bnd.bndAt y PT PL PB y.fin s w.2 = some s' at h
    rw [Bnd.bndAt_fin] at h
    obtain ⟨_, _, _, hs⟩ := (Bnd.stepFin_eq_some s s').mp h
    exact hs

end SpanFamily

/-! ## Steps 3-4 (ruling 264): the chains' position facts lifted to the run, and the run family

Composition (4), 15 Nov 2026. Each chain's LOCAL position family (`ChainPos`) is lifted with a range guard and a
clamp (plan F3): at run position `j` inside `[lo, end]` it reads `R (min (j - lo) n)` of the lens's state; outside
it is vacuous, so a duty outside the chain owes nothing about a junk state. `end` is the span's `used` (`lb` for the
link chain, `total` for proof chain 3); the clamp `n` (the block count) keeps the index at the chain's last one
there. `runFacts` is the run family: `phaseSpans ⊕ chainFacts ⊕ G`, with `G` the run-level set-once facts. -/

namespace Layout

variable (y : Layout)

/-- The last run position of proof chain `c`'s span (`total` for chain 3, through the identity at `fin`). -/
def proofEnd : Ch → ℕ
  | .one => y.c12
  | .two => y.c23
  | .three => y.fin + 1

/-- A key chain's END position is its first block position plus its block count. -/
theorem keyHi_eq (c : Ch) : y.keyHi c = y.keyLo c + y.keyCount c := by
  cases c <;> simp only [keyHi, keyLo, keyCount, tc12, tc23, tl] <;> omega

/-- A proof chain's END position is its first block position plus its block count. -/
theorem proofHi_eq (c : Ch) : y.proofHi c = y.proofLo c + y.proofCount c := by
  cases c <;> simp only [proofHi, proofLo, proofCount, c12, c23, fin] <;> omega

end Layout

/-- **The chains' LOCAL position families** (data, no proofs): `R j t` is what the chain's state `t` satisfies at
its local index `j` (proof chain 1 on main: `posR₁ (roundsBefore bs) j ∘ fst`, `ArmCut.facts₁`). -/
structure ChainPos (C : QChains) where
  RT : (c : Ch) → ℕ → (C.LT c).σ → Prop
  RL : ℕ → C.LL.σ → Prop
  RB : (c : Ch) → ℕ → (C.LB c).σ → Prop

/-- **PLACEHOLDER, named as such**: every chain family `True`. A chain gets its real family when its law lands;
on main only proof chain 1 has one (`ArmCut.facts₁`, stated at `Lk K lab ch`, not yet at `St.C.LB .one`). -/
def ChainPos.trivial (C : QChains) : ChainPos C :=
  ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ _ => True⟩

noncomputable section ChainFamily

variable {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- **One chain's family read at run position `j`**: guarded by the chain's span, clamped at its block count. -/
def liftR (yl : Layout) (ih : ∀ k, Nonempty (BW k)) (Pc : ChainPos St.C) : SpanIx → ℕ → RunSt → Prop
  | .key c, j, s => yl.keyLo c ≤ j → j ≤ yl.keyHi c →
      Pc.RT c (min (j - yl.keyLo c) (yl.keyCount c)) ((lensKey (y := yl) (BW := BW) (inhB := ih) (St := St) c).get s)
  | .link, j, s => yl.tl + 1 ≤ j → j ≤ yl.lb →
      Pc.RL (min (j - (yl.tl + 1)) yl.l) ((lensLink (y := yl) (BW := BW) (inhB := ih) (St := St)).get s)
  | .proof c, j, s => yl.proofLo c ≤ j → j ≤ yl.proofEnd c →
      Pc.RB c (min (j - yl.proofLo c) (yl.proofCount c))
        ((lensProof (y := yl) (BW := BW) (inhB := ih) (St := St) c).get s)

/-- **The chains' facts on the run**: one position family, the seven guarded, clamped chain families. -/
def chainFacts (Pc : ChainPos St.C) : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St) :=
  FlashVerify.Contract.JoinB.Facts.pos (fun j s => ∀ i, liftR y inhB Pc i j s)

theorem inv_chainFacts (Pc : ChainPos St.C) {k : ℕ} {s : RunSt} :
    (chainFacts (y := y) (inhB := inhB) Pc).Inv k s ↔ ∀ i, liftR y inhB Pc i k s :=
  FlashVerify.Contract.JoinB.Facts.inv_pos

/-- At a key block position the lifted family is the chain's own family at the local index. -/
theorem chainFacts_key (Pc : ChainPos St.C) {k i : ℕ} {c : Ch} (hk : y.posAt k = .key c i) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv k s) :
    Pc.RT c i ((lensKey (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s) := by
  obtain ⟨h1, h2, rfl⟩ := Layout.posAt_key_span hk
  have hR := (inv_chainFacts Pc).mp h (.key c) h1 h2.le
  have he := y.keyHi_eq c
  rw [Nat.min_eq_left (by omega)] at hR
  exact hR

/-- At a link block position the lifted family is the link chain's own family at the local index. -/
theorem chainFacts_link (Pc : ChainPos St.C) {k i : ℕ} (hk : y.posAt k = .link i) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv k s) :
    Pc.RL i ((lensLink (y := y) (BW := BW) (inhB := inhB) (St := St)).get s) := by
  obtain ⟨h1, h2, rfl⟩ := Layout.posAt_link_span hk
  have hl : y.lE = y.tl + 1 + y.l := rfl
  have hR := (inv_chainFacts Pc).mp h .link h1 (by have := y.boundary_order; omega)
  rw [Nat.min_eq_left (by omega)] at hR
  exact hR

/-- At a proof block position the lifted family is the chain's own family at the local index. -/
theorem chainFacts_proof (Pc : ChainPos St.C) {k i : ℕ} {c : Ch} (hk : y.posAt k = .proof c i) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv k s) :
    Pc.RB c i ((lensProof (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s) := by
  obtain ⟨h1, h2, rfl⟩ := Layout.posAt_proof_span hk
  have he := y.proofHi_eq c
  have hend : k ≤ y.proofEnd c := by cases c <;> simp only [Layout.proofEnd, Layout.proofHi] at h2 ⊢ <;> omega
  have hR := (inv_chainFacts Pc).mp h (.proof c) h1 hend
  rw [Nat.min_eq_left (by omega)] at hR
  exact hR

/-- At a key chain's END position (the boundary that ends it) the lifted family is the chain's family at its last
index, the block count: what the boundary duty reads. -/
theorem chainFacts_keyEnd (Pc : ChainPos St.C) (c : Ch) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv (y.keyHi c) s) :
    Pc.RT c (y.keyCount c) ((lensKey (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s) := by
  have he := y.keyHi_eq c
  have hR := (inv_chainFacts Pc).mp h (.key c) (by omega) le_rfl
  rw [show y.keyHi c - y.keyLo c = y.keyCount c by omega, Nat.min_self] at hR
  exact hR

/-- At the link chain's END positions `lE` and `lb` the lifted family is its family at its last index `l`. -/
theorem chainFacts_linkEnd (Pc : ChainPos St.C) {k : ℕ} (hk : k = y.lE ∨ k = y.lb) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv k s) :
    Pc.RL y.l ((lensLink (y := y) (BW := BW) (inhB := inhB) (St := St)).get s) := by
  have hl : y.lE = y.tl + 1 + y.l := rfl
  have hb : y.lb = y.lE + 1 := rfl
  have hR := (inv_chainFacts Pc).mp h .link (by omega) (by omega)
  rw [Nat.min_eq_right (by omega)] at hR
  exact hR

/-- At a proof chain's END position the lifted family is the chain's family at its last index. -/
theorem chainFacts_proofEnd (Pc : ChainPos St.C) (c : Ch) {s : RunSt}
    (h : (chainFacts (y := y) (inhB := inhB) Pc).Inv (y.proofHi c) s) :
    Pc.RB c (y.proofCount c) ((lensProof (y := y) (BW := BW) (inhB := inhB) (St := St) c).get s) := by
  have he := y.proofHi_eq c
  have hend : y.proofHi c ≤ y.proofEnd c := by
    cases c <;> simp only [Layout.proofEnd, Layout.proofHi] <;> omega
  have hR := (inv_chainFacts Pc).mp h (.proof c) (by omega) hend
  rw [show y.proofHi c - y.proofLo c = y.proofCount c by omega, Nat.min_self] at hR
  exact hR

/-- **The run's facts family** (plan §3 item 4): the phase spans, the chains' lifted families, and a run-level
set-once family `G` (for `harm`; ruling 264 Q4 named none yet, so a caller passes `Facts.ofList []` until one
does). The free parameters are all pub-free predicates on the state (plan §4). -/
def runFacts (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St) :=
  (phaseSpans hI).sum ((chainFacts Pc).sum G)

theorem inv_runFacts (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) {k : ℕ} {s : RunSt} :
    (runFacts hI Pc G).Inv k s ↔ (phaseSpans hI).Inv k s ∧ (∀ i, liftR y inhB Pc i k s) ∧ G.Inv k s :=
  FlashVerify.Contract.JoinB.Facts.inv_sum.trans
    (and_congr Iff.rfl (FlashVerify.Contract.JoinB.Facts.inv_sum.trans (and_congr (inv_chainFacts Pc) Iff.rfl)))

/-- **The run family gives `Q.PhaseAt`** at every position (so `QBlock.ph_of_phaseAt_proof` applies). -/
theorem phaseAt_of_runFacts (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) {k : ℕ} {s : RunSt}
    (h : (runFacts hI Pc G).Inv k s) : PhaseAt y St.C k s :=
  phaseAt_of_inv_sum hI h

/-- The run family's chain part. -/
theorem chainFacts_of_runFacts (hI : SpanIds y BW inhB St) (Pc : ChainPos St.C)
    (G : FlashVerify.Contract.JoinB.Facts (Q y BW inhB St)) {k : ℕ} {s : RunSt}
    (h : (runFacts hI Pc G).Inv k s) : (chainFacts (y := y) (inhB := inhB) Pc).Inv k s :=
  (inv_chainFacts Pc).mpr ((inv_runFacts hI Pc G).mp h).2.1

end ChainFamily

end FlashVerify.Front.RunSt
