import FlashVerify.Front.BndSteps
import FlashVerify.Front.NonArm
import FlashVerify.Front.Live
import FlashVerify.Contract.MainBCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The arm lemma at `Q`: the run-only goal, run splitting, the front frame, the front gates

Lookup (4), Lead 6 ruling 257, items 1-4 of `docs/lane-notes/arm-lemma-plan.md` (on `lane/lookup`).

**FIRST CALLER (ruling 216).** `MainBCore.ArmLemmaOr` (`Contract/MainBCore.lean:73`), which is `harm` of
`JoinB.mainStatementB_ofList` (`Contract/LaneBnd.lean:469-472`), through `armLemmaOr_of_run` below. That is
a stronger lemma BEHIND the frozen leaf (ruling 257): neither `ArmLemmaOr` nor `harm` is changed. Nothing in
this file instantiates `ArmLemmaOr` at a concrete `Q` yet: that needs the concrete `qChains`, `InitRun`, the
assembler and the three arms (plan items 5-7).

## Contents

1. `ArmRunGoal`, `armLemmaOr_of_run` (drop `Bnd`), `soundSpec_of_gates` (the twelve `FastSteps` gates,
   `E.WF d` and `PubOk pub` give `SoundSpec`, by `Contract.accept_of_steps`).
2. `segment_one`; `QCut` and `runs_split`: a run of `Q` at `Bnd.qSteps` cut at the nine boundaries; the
   DOWN lens: `Down`, `segment_down` (a `Q` segment inside a chain span is a local chain segment), and
   `Down` for the seven block lenses (`lensKey_down`, `lensLink_down`, `lensProof_down`).
3. The front frame: every step of `Q` at `qSteps` keeps the whole front record (`front_runs`).
4. The front gates from the boundary refusals (`refusals_of_run`, `front_gates`, `gates_of_run`):
   `buildOk`, `encOk`, `idOk`, and `seed0`/`seedJ` once the three strings are laid.

Everything is generic in `C : QChains`, the layout `y` and the records `PT`/`PL`/`PB`.

## Remaining hypotheses, with class and owner

* `E : Ledger.Encoder`, `E.WF d` (in `soundSpec_of_gates`): **(a), NOT REFUSED.** The arm and boundary
  steps do not refuse every non-`WF` witness (rising leaves, chain number `≤ 2`, seed words below `P`,
  unopened roots, `slotSalt`/`bindRoot`, `LeafOk`/`FrontOK` are not refused by any visible step). Owner:
  UNOWNED, needs a ruling; a refusal would go in a shared file (REGATE).
* `pubOk : PubOk pub`, `commitment`/`prompt`/`output` (front record = `pub`'s): **(b), `Init` conjuncts**,
  named exactly as the fields of Front run stack's `InitRun` (owner Front run stack).
* `FrontIdIO PT`, `BuildIO PL auxOf`, `Seed0IO PT`, `SeedJIO PT`: **instantiation obligations** on the
  configuration records (R4.9 / R4.3 plus upstream definitions); `Seed0IO`/`SeedJIO` are stated in
  semantic form (through `stepsAt`), not as the unfolded `seedE`. Owner: whoever instantiates `PT`/`PL`
  (Front run stack / Lookup, not assigned).
* `auxOf : WLb → List Token`: **instantiation obligation** (which part of `lb`'s witness is `aux`).
* The assembler ties in `gates_of_run` (`d.aux = auxOf rL`, `d.cm`/`d.rcd`/`d.e.cm`/`d.e.rcd` = the
  front record's): **assembler obligation, plan item 6** (owner Lookup / arm-ties, not built).
* The other seven gates (`laidT/L/B`, `num`, `armT/L/B`): not here (plan items 6-7).
-/

namespace FlashVerify.Lane.Lookup.ArmLemmaQ

open FlashVerify.Contract
open Air.Flat
open VerifierAndGoals (storedPublicFiles)
open VerifiableInference (Commitment Token)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD (FastSteps)
open FlashProve (FormBytes DecodedProof decodeD)

/-! ## 1. The run-only goal and the gates -/

section Goal

variable {nP nO : ℕ} {Q : SeqSpec}

/-- **The run-only arm goal**: from every `Init` start, every whole run gives `SoundSpec` or a collision.
No `Bnd`: `Fs` and `Keep` are free at `qB`, and `Fs.Inv Q.len` misses the facts read at `fin`. -/
def ArmRunGoal (B : JoinB.BFrame nP nO Q) : Prop :=
  ∀ pub s₀ s, B.Init pub s₀ → Q.Runs s₀ s → SoundSpec nP nO pub ∨ Blake2bCollision

/-- **The frozen arm lemma from the run-only goal** (drop the `Bnd` premise). -/
theorem armLemmaOr_of_run {B : JoinB.BFrame nP nO Q} (Fs : JoinB.Facts Q) (h : ArmRunGoal B) :
    MainBCore.ArmLemmaOr B Fs :=
  fun pub s₀ _ s hI _ hR => h pub s₀ s hI hR

/-- **`SoundSpec` from the twelve gates.** At a decoded proof `d` that the encoder's `WF` accepts, the
twelve results of `stepsAt` at `pub`'s commitment, prompt and output all `true`, and `PubOk pub`: the
encoded proof is accepted by `execVerifier` at the stored files (`accept_of_steps`, with the four
public-file facts closed by `Front.scopeStored`, `liveStored`, `cStoredSize`, `sevenStoredSize`). -/
theorem soundSpec_of_gates (E : Ledger.Encoder) {pub : PubIn nP nO (F P)} {d : DecodedProof}
    {s : FastSteps} (pubOk : PubOk pub) (hwf : E.WF d)
    (hs : stepsAt (commitmentOf pub) (tokensOf pub.prompt) (tokensOf pub.output) d = some s)
    (hbuild : s.buildOk = true) (henc : s.encOk = true) (hid : s.idOk = true)
    (hlT : s.laidT = true) (hlL : s.laidL = true) (hlB : s.laidB = true) (hnum : s.num = true)
    (hs0 : s.seed0 = true) (hsJ : s.seedJ = true) (haT : s.armT = true) (haL : s.armL = true)
    (haB : s.armB = true) : SoundSpec nP nO pub :=
  ⟨pubOk, E.encode d,
    accept_of_steps Front.scopeStored Front.liveStored Front.cStoredSize Front.sevenStoredSize
      (E.decode_encode d hwf) hs
      (by simp [FastSteps.yes, hbuild, henc, hid, hlT, hlL, hlB, hnum, hs0, hsJ, haT, haL, haB])⟩

end Goal

/-! ## 2a. One-step segments and the down lens -/

section Down

open FlashVerify.Contract.JoinB (QLens)

/-- **A one-step segment is one step.** -/
theorem segment_one {Q : SeqSpec} {k : ℕ} {x x' : Q.σ} :
    Q.Segment k (k + 1) x x' ↔ ∃ w : Q.ω k, Q.step k x w = some x' := by
  constructor
  · rintro ⟨ws, h⟩
    rw [Nat.add_sub_cancel_left] at h
    refine ⟨ws k, ?_⟩
    have h' : (Q.step k x (ws k)).bind (Q.runFrom ws (k + 1) 0) = some x' := h
    cases hq : Q.step k x (ws k) with
    | none => rw [hq] at h'; cases h'
    | some u => rw [hq] at h'; exact h'
  · rintro ⟨w, hw⟩
    refine ⟨fun j => if h : j = k then h ▸ w else Classical.choice (Q.inh j), ?_⟩
    rw [Nat.add_sub_cancel_left]
    show (Q.step k x (if h : k = k then h ▸ w else Classical.choice (Q.inh k))).bind _ = some x'
    rw [dif_pos rfl]
    show (Q.step k x w).bind _ = some x'
    rw [hw]
    rfl

/-- **The down property of a lens**: inside the chain's span, every step of the whole run that goes
through is in the chain's phase and is a step of the chain, through the lens. (`QLens` itself states
only the lift direction, at witnesses of the form `wit ws`.) -/
def Down {Q L : SeqSpec} (ℓ : QLens Q L) : Prop :=
  ∀ (k : ℕ) (s : Q.σ) (w : Q.ω k) (s' : Q.σ), ℓ.lo ≤ k → k < ℓ.hi → Q.step k s w = some s' →
    ℓ.Ph s ∧ ∃ (v : L.ω (ℓ.lpos k)) (t : L.σ), L.step (ℓ.lpos k) (ℓ.get s) v = some t ∧ s' = ℓ.put s t

theorem runFrom_down {Q L : SeqSpec} (ℓ : QLens Q L) (hD : Down ℓ) (ws : ∀ j, Q.ω j) :
    ∀ (n p : ℕ) (s s' : Q.σ), ℓ.lo ≤ p → p + n ≤ ℓ.hi → ℓ.Ph s → Q.runFrom ws p n s = some s' →
      ∃ t, L.Segment (ℓ.lpos p) (ℓ.lpos p + n) (ℓ.get s) t ∧ s' = ℓ.put s t
  | 0, p, s, s', _, _, hPh, h => by
    have h' : some s = some s' := h
    cases h'
    exact ⟨ℓ.get s, L.segment_refl _ _, (ℓ.put_get s hPh).symm⟩
  | n + 1, p, s, s', hlo, hhi, _, h => by
    have h' : (Q.step p s (ws p)).bind (Q.runFrom ws (p + 1) n) = some s' := h
    cases hq : Q.step p s (ws p) with
    | none => rw [hq] at h'; cases h'
    | some u =>
      rw [hq] at h'
      obtain ⟨-, v, t₁, hv, rfl⟩ := hD p s (ws p) u hlo (by omega) hq
      obtain ⟨t, ht, rfl⟩ := runFrom_down ℓ hD ws n (p + 1) (ℓ.put s t₁) s' (by omega) (by omega)
        (ℓ.ph_put s t₁) h'
      refine ⟨t, ?_, ℓ.put_put s t₁ t⟩
      rw [ℓ.lpos_succ p hlo (by omega), ℓ.get_put] at ht
      have h1 : L.Segment (ℓ.lpos p) (ℓ.lpos p + 1) (ℓ.get s) t₁ := segment_one.mpr ⟨v, hv⟩
      have h2 := L.segment_trans (by omega) (by omega) h1 ht
      rwa [show ℓ.lpos p + 1 + n = ℓ.lpos p + (n + 1) by omega] at h2

/-- **THE DOWN LENS LEMMA.** A segment of the whole run inside a chain's span, entered in the chain's
phase (or of at least one step, which forces the phase), is the chain's own segment through the lens. -/
theorem segment_down {Q L : SeqSpec} (ℓ : QLens Q L) (hD : Down ℓ) {p p' : ℕ} {s s' : Q.σ}
    (hlo : ℓ.lo ≤ p) (hp : p ≤ p') (hhi : p' ≤ ℓ.hi) (hPh : ℓ.Ph s ∨ p < p')
    (h : Q.Segment p p' s s') :
    ∃ t, L.Segment (ℓ.lpos p) (ℓ.lpos p') (ℓ.get s) t ∧ s' = ℓ.put s t ∧ ℓ.Ph s := by
  obtain ⟨ws, h⟩ := h
  have hPh' : ℓ.Ph s := by
    rcases hPh with hPh | hlt
    · exact hPh
    · obtain ⟨n, hn⟩ : ∃ n, p' - p = n + 1 := ⟨p' - p - 1, by omega⟩
      rw [hn] at h
      have h' : (Q.step p s (ws p)).bind (Q.runFrom ws (p + 1) n) = some s' := h
      cases hq : Q.step p s (ws p) with
      | none => rw [hq] at h'; cases h'
      | some u => exact (hD p s (ws p) u hlo (by omega) hq).1
  obtain ⟨t, ht, rfl⟩ := runFrom_down ℓ hD ws (p' - p) p s s' hlo (by omega) hPh' h
  refine ⟨t, ?_, rfl, hPh'⟩
  rwa [← QLens.lpos_add ℓ (p' - p) p hlo (by omega), show p + (p' - p) = p' by omega] at ht

end Down

section Lenses

open FlashVerify.Front.RunSt

variable {y : Layout} {BW : ℕ → Type} {inhB : ∀ k, Nonempty (BW k)} {St : QSteps BW}

/-- `Down` for every `blockLens`: the slot refuses outside the phase, and inside it the step is the
chain's step on the slot's value, written back with the slot's rest. -/
theorem blockLens_down {A FrA R : Type} {L : SeqSpec} (al : ArmLens A FrA) (sl : Slot A L.σ R)
    (hω : ∀ j, L.ω j = BlockWit) (off lo hi : ℕ) (hoff : off ≤ lo)
    (hdisp : ∀ (k : ℕ) (s : RunSt) (w : QWit BW k), lo ≤ k → k < hi →
      (Q y BW inhB St).step k s w =
        (sl.armStep (fun i t v => L.step i t (cast (hω i).symm v)) (k - off) (al.getA s) w.1).map
          (al.putA s)) :
    Down (blockLens (y := y) (BW := BW) (inhB := inhB) (St := St) al sl hω off lo hi hoff hdisp) := by
  intro k s w s' hlo hhi h
  have h2 := (hdisp k s w hlo hhi).symm.trans h
  unfold Slot.armStep at h2
  rcases hg : sl.get? (al.getA s) with _ | ⟨t, r⟩
  · simp only [hg] at h2; simp at h2
  · simp only [hg] at h2
    rcases hst : L.step (k - off) t (cast (hω (k - off)).symm w.1) with _ | t'
    · simp only [hst] at h2; simp at h2
    · simp only [hst, Option.map_some] at h2
      have hv : sl.val (al.getA s) = t := by simp [Slot.val, hg]
      have hr : sl.rest (al.getA s) = r := by simp [Slot.rest, hg]
      refine ⟨?_, cast (hω (k - off)).symm w.1, t', ?_, ?_⟩
      · show sl.InPhase (al.getA s)
        simp [Slot.InPhase, hg]
      · show L.step (k - off) (sl.val (al.getA s)) _ = some t'
        rw [hv]; exact hst
      · show s' = al.putA s (sl.build t' (sl.rest (al.getA s)))
        rw [hr]
        exact (Option.some.inj h2).symm

theorem lensKey_down (c : Ch) :
    Down (lensKey (y := y) (BW := BW) (inhB := inhB) (St := St) c) := by
  cases c <;> (dsimp only [lensKey, lensProof]; exact blockLens_down _ _ _ _ _ _ _ _)

theorem lensLink_down : Down (lensLink (y := y) (BW := BW) (inhB := inhB) (St := St)) :=
  blockLens_down _ _ _ _ _ _ _ _

theorem lensProof_down (c : Ch) :
    Down (lensProof (y := y) (BW := BW) (inhB := inhB) (St := St) c) := by
  cases c <;> (dsimp only [lensKey, lensProof]; exact blockLens_down _ _ _ _ _ _ _ _)

/-! ## 3. The front frame, generic part: block steps write only their arm -/

/-- **A step of `Q` keeps the front record** wherever the boundary steps do: block steps write only
`armT`/`armL`/`armB` (`Q.lean`'s `stepAt`, through `putT`/`putL`/`putB`). -/
theorem stepAt_front (St : QSteps BW)
    (hb : ∀ (k : ℕ) (s : RunSt) (w : BW k) (s' : RunSt), St.bnd k s w = some s' → s'.front = s.front)
    (p : Pos) (k : ℕ) (s : RunSt) (w : QWit BW k) (s' : RunSt) (h : stepAt St p k s w = some s') :
    s'.front = s.front := by
  cases p <;> simp only [stepAt] at h <;>
    first
      | exact hb _ _ _ _ h
      | (obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl)

end Lenses

/-! ## 2b, 3, 4. At `Bnd.qSteps` -/

section QSteps

open FlashVerify.Front.RunSt
open FlashVerify.Front.RunSt.Bnd

variable {WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB : Type} {y : Layout} {C : QChains}
  {PT : ArmTPub WF WS₁ WJ WS₂ WTl} {PL : ArmLbPub WLb} {PB : ArmBPub W₁ W₂ WJB}
  {inhB : ∀ _ : ℕ, Nonempty (BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB)}

local notation "QQ" => Q y (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) inhB (qSteps y C PT PL PB)

/-- Destructure a step's `_eq_some` characterisation and close `s'.front = s.front`. -/
local macro "keeps" : tactic =>
  `(tactic| (casesm* (∃ _, _), (_ ∧ _); subst_vars; rfl))

theorem stepFront_keeps {w : FrontW WF} {s s' : RunSt} (h : stepFront PT w s = some s') :
    s'.front = s.front := by
  replace h := (stepFront_eq_some _ _ _ _).mp h; keeps
theorem stepTc12_keeps {w : C12W WS₁ WJ} {s s' : RunSt} (h : stepTc12 PT w s = some s') :
    s'.front = s.front := by
  replace h := (stepTc12_eq_some _ _ _ _).mp h; keeps
theorem stepTc23_keeps {w : C23W WS₂} {s s' : RunSt} (h : stepTc23 PT w s = some s') :
    s'.front = s.front := by
  replace h := (stepTc23_eq_some _ _ _ _).mp h; keeps
theorem stepTl_keeps {w : WTl} {s s' : RunSt} (h : stepTl PT w s = some s') :
    s'.front = s.front := by
  replace h := (stepTl_eq_some _ _ _ _).mp h; keeps
theorem stepLb_keeps {w : LbW WLb} {s s' : RunSt} (h : stepLb PL w s = some s') :
    s'.front = s.front := by
  replace h := (stepLb_eq_some _ _ _ _).mp h; keeps
theorem stepC12_keeps {w : C12W W₁ WJB} {s s' : RunSt} (h : stepC12 PB w s = some s') :
    s'.front = s.front := by
  replace h := (stepC12_eq_some _ _ _ _).mp h; keeps
theorem stepC23_keeps {w : C23W W₂} {s s' : RunSt} (h : stepC23 PB w s = some s') :
    s'.front = s.front := by
  replace h := (stepC23_eq_some _ _ _ _).mp h; keeps
theorem stepFin_keeps {s s' : RunSt} (h : stepFin s = some s') : s'.front = s.front := by
  replace h := (stepFin_eq_some _ _).mp h; keeps

/-- **Every boundary step keeps the front record** (each writes through `putT`/`putL`/`putB`, or is
an identity). -/
theorem bndAt_keeps {k : ℕ} {s s' : RunSt} {w : BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB}
    (h : bndAt y PT PL PB k s w = some s') : s'.front = s.front := by
  unfold bndAt at h
  split at h
  · exact stepFront_keeps h
  · exact stepTc12_keeps h
  · exact stepTc23_keeps h
  · exact stepTl_keeps h
  · have h' : some s = some s' := h
    cases h'; rfl
  · exact stepLb_keeps h
  · exact stepC12_keeps h
  · exact stepC23_keeps h
  · exact stepFin_keeps h
  · cases h

/-- **The front frame, one step of `Q` at `qSteps`.** -/
theorem front_step {k : ℕ} {s s' : RunSt}
    {w : QWit (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) k}
    (h : (QQ).step k s w = some s') : s'.front = s.front :=
  stepAt_front _ (fun _ _ _ _ hb => bndAt_keeps hb) _ _ _ _ _ h

theorem front_runFrom (ws : ∀ j, (QQ).ω j) :
    ∀ (n k : ℕ) (s s' : RunSt), (QQ).runFrom ws k n s = some s' → s'.front = s.front
  | 0, _, s, s', h => by
    have h' : some s = some s' := h
    cases h'; rfl
  | n + 1, k, s, s', h => by
    have h' : ((QQ).step k s (ws k)).bind ((QQ).runFrom ws (k + 1) n) = some s' := h
    cases hq : (QQ).step k s (ws k) with
    | none => rw [hq] at h'; cases h'
    | some u =>
      rw [hq] at h'
      rw [front_runFrom ws n (k + 1) u s' h', front_step hq]

/-- **The front frame on a segment.** -/
theorem front_segment {k k' : ℕ} {s s' : RunSt} (h : (QQ).Segment k k' s s') : s'.front = s.front := by
  obtain ⟨ws, h⟩ := h
  exact front_runFrom ws _ _ _ _ h

/-- **The front frame on a whole run**: the run never changes the front record (commitment, prompt,
output, the key pair and the leaf pair). -/
theorem front_runs {s₀ s : RunSt} (h : (QQ).Runs s₀ s) : s.front = s₀.front :=
  front_segment (k := 0) (k' := y.total) h

/-! ## 2b. Run splitting at the nine boundaries -/

/-- A one-step segment at a boundary position is that boundary's step. -/
theorem bnd_step {k : ℕ} {p : Pos} (hp : y.posAt k = p)
    (hb : ∀ (s : RunSt) (w : QWit (fun _ => BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB) k),
      stepAt (qSteps y C PT PL PB) p k s w = (qSteps y C PT PL PB).bnd k s w.2)
    {x x' : RunSt} (h : (QQ).Segment k (k + 1) x x') :
    ∃ w : BndW WF WS₁ WJ WS₂ WTl WLb W₁ W₂ WJB, bndAt y PT PL PB k x w = some x' := by
  obtain ⟨w, hw⟩ := segment_one.mp h
  exact ⟨w.2, by rw [Q_step_bnd hp hb] at hw; exact hw⟩

/-- **A run of `Q` at `qSteps`, cut at the nine boundaries.** `x₁ … x₁₄` are the states after `front`,
at the end of key chain 1, after `tc12`, …, at the end of proof chain 3. `lE` is the identity, so the
link chain's end state `x₈` is also `lb`'s input. -/
structure QCut (s₀ s : RunSt) where
  x₁ : RunSt
  x₂ : RunSt
  x₃ : RunSt
  x₄ : RunSt
  x₅ : RunSt
  x₆ : RunSt
  x₇ : RunSt
  x₈ : RunSt
  x₉ : RunSt
  x₁₀ : RunSt
  x₁₁ : RunSt
  x₁₂ : RunSt
  x₁₃ : RunSt
  x₁₄ : RunSt
  front : ∃ w, stepFront PT w s₀ = some x₁
  key₁ : (QQ).Segment 1 y.tc12 x₁ x₂
  tc12 : ∃ w, stepTc12 PT w x₂ = some x₃
  key₂ : (QQ).Segment (y.tc12 + 1) y.tc23 x₃ x₄
  tc23 : ∃ w, stepTc23 PT w x₄ = some x₅
  key₃ : (QQ).Segment (y.tc23 + 1) y.tl x₅ x₆
  tl : ∃ w, stepTl PT w x₆ = some x₇
  link : (QQ).Segment (y.tl + 1) y.lE x₇ x₈
  lb : ∃ w, stepLb PL w x₈ = some x₉
  prf₁ : (QQ).Segment (y.lb + 1) y.c12 x₉ x₁₀
  c12 : ∃ w, stepC12 PB w x₁₀ = some x₁₁
  prf₂ : (QQ).Segment (y.c12 + 1) y.c23 x₁₁ x₁₂
  c23 : ∃ w, stepC23 PB w x₁₂ = some x₁₃
  prf₃ : (QQ).Segment (y.c23 + 1) y.fin x₁₃ x₁₄
  fin : stepFin x₁₄ = some s

/-- Unfold the layout's boundary indices. -/
local macro "lay" : tactic =>
  `(tactic| (simp only [Layout.total, Layout.fin, Layout.c23, Layout.c12, Layout.lb, Layout.lE,
    Layout.tl, Layout.tc23, Layout.tc12]; omega))

/-- **Run splitting at `qSteps`.** -/
theorem runs_split {s₀ s : RunSt} (h : (QQ).Runs s₀ s) :
    Nonempty (QCut (y := y) (C := C) (PT := PT) (PL := PL) (PB := PB) (inhB := inhB) s₀ s) := by
  have hR : (QQ).Segment 0 y.total s₀ s := h
  obtain ⟨x₁, g0, h⟩ := JoinB.segment_split (k₂ := 1) (by omega) (by lay) hR
  obtain ⟨x₂, gk1, h⟩ := JoinB.segment_split (k₂ := y.tc12) (by lay) (by lay) h
  obtain ⟨x₃, g12, h⟩ := JoinB.segment_split (k₂ := y.tc12 + 1) (by lay) (by lay) h
  obtain ⟨x₄, gk2, h⟩ := JoinB.segment_split (k₂ := y.tc23) (by lay) (by lay) h
  obtain ⟨x₅, g23, h⟩ := JoinB.segment_split (k₂ := y.tc23 + 1) (by lay) (by lay) h
  obtain ⟨x₆, gk3, h⟩ := JoinB.segment_split (k₂ := y.tl) (by lay) (by lay) h
  obtain ⟨x₇, gtl, h⟩ := JoinB.segment_split (k₂ := y.tl + 1) (by lay) (by lay) h
  obtain ⟨x₈, gl, h⟩ := JoinB.segment_split (k₂ := y.lE) (by lay) (by lay) h
  obtain ⟨x₈', glE, h⟩ := JoinB.segment_split (k₂ := y.lb) (by lay) (by lay) h
  obtain ⟨x₉, glb, h⟩ := JoinB.segment_split (k₂ := y.lb + 1) (by lay) (by lay) h
  obtain ⟨x₁₀, gp1, h⟩ := JoinB.segment_split (k₂ := y.c12) (by lay) (by lay) h
  obtain ⟨x₁₁, gc12, h⟩ := JoinB.segment_split (k₂ := y.c12 + 1) (by lay) (by lay) h
  obtain ⟨x₁₂, gp2, h⟩ := JoinB.segment_split (k₂ := y.c23) (by lay) (by lay) h
  obtain ⟨x₁₃, gc23, h⟩ := JoinB.segment_split (k₂ := y.c23 + 1) (by lay) (by lay) h
  obtain ⟨x₁₄, gp3, gfin⟩ := JoinB.segment_split (k₂ := y.fin) (by lay) (by lay) h
  obtain ⟨w0, hw0⟩ := bnd_step (k := 0) Layout.posAt_front (fun _ _ => rfl) g0
  rw [bndAt_front] at hw0
  obtain ⟨w12, hw12⟩ := bnd_step Layout.posAt_tc12 (fun _ _ => rfl) g12
  rw [bndAt_tc12] at hw12
  obtain ⟨w23, hw23⟩ := bnd_step Layout.posAt_tc23 (fun _ _ => rfl) g23
  rw [bndAt_tc23] at hw23
  obtain ⟨wtl, hwtl⟩ := bnd_step Layout.posAt_tl (fun _ _ => rfl) gtl
  rw [bndAt_tl] at hwtl
  obtain ⟨wlE, hwlE⟩ := bnd_step (k := y.lE) Layout.posAt_lE (fun _ _ => rfl) glE
  rw [bndAt_lE] at hwlE
  have hx8 : x₈ = x₈' := Option.some.inj hwlE
  subst hx8
  obtain ⟨wlb, hwlb⟩ := bnd_step Layout.posAt_lb (fun _ _ => rfl) glb
  rw [bndAt_lb] at hwlb
  obtain ⟨wc12, hwc12⟩ := bnd_step Layout.posAt_c12 (fun _ _ => rfl) gc12
  rw [bndAt_c12] at hwc12
  obtain ⟨wc23, hwc23⟩ := bnd_step Layout.posAt_c23 (fun _ _ => rfl) gc23
  rw [bndAt_c23] at hwc23
  obtain ⟨wfin, hwfin⟩ := bnd_step (k := y.fin) Layout.posAt_fin (fun _ _ => rfl) gfin
  rw [bndAt_fin] at hwfin
  exact ⟨⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀, x₁₁, x₁₂, x₁₃, x₁₄, ⟨_, hw0⟩, gk1, ⟨_, hw12⟩,
    gk2, ⟨_, hw23⟩, gk3, ⟨_, hwtl⟩, gl, ⟨_, hwlb⟩, gp1, ⟨_, hwc12⟩, gp2, ⟨_, hwc23⟩, gp3, hwfin⟩⟩

/-! ## 4. The front gates from the boundary refusals -/

/-- **The boundary refusals the front gates rest on**, read off a whole run at the start's front
record: `front`'s `frontOk`, `tl`'s `seedJOk`, and `lb`'s instance with `okStart`. -/
theorem refusals_of_run {s₀ s : RunSt} (h : (QQ).Runs s₀ s) :
    (∃ r, PT.frontOk s₀.front r = true) ∧ PT.seedJOk s₀.front = true ∧
      ∃ r x, PL.instOf s₀.front r = some x ∧ PL.okStart x = true := by
  obtain ⟨c⟩ := runs_split (y := y) (C := C) (PT := PT) (PL := PL) (PB := PB) (inhB := inhB) h
  obtain ⟨wF, hF⟩ := c.front
  obtain ⟨wT, hT⟩ := c.tl
  obtain ⟨wL, hL⟩ := c.lb
  -- the front record at `tl` and at `lb` is the start's
  have f6 : c.x₆.front = s₀.front := by
    obtain ⟨_, h12⟩ := c.tc12
    obtain ⟨_, h23⟩ := c.tc23
    rw [front_segment c.key₃, stepTc23_keeps h23, front_segment c.key₂, stepTc12_keeps h12,
      front_segment c.key₁, stepFront_keeps hF]
  have f8 : c.x₈.front = s₀.front := by
    rw [front_segment c.link, stepTl_keeps hT, f6]
  obtain ⟨_, _, _, _, hok, -⟩ := (stepFront_eq_some _ _ _ _).mp hF
  obtain ⟨_, _, _, _, _, _, _, _, _, hseed, -⟩ := (stepTl_eq_some _ _ _ _).mp hT
  obtain ⟨_, _, _, x, _, _, _, _, _, _, _, hinst, hst, -⟩ := (stepLb_eq_some _ _ _ _).mp hL
  rw [f6] at hseed
  rw [f8] at hinst
  exact ⟨⟨_, hok⟩, hseed, _, x, hinst, hst⟩

/-- **IO equation for `PT.frontOk`, its `idOk` part** (instantiation obligation on the configuration
record): passing `frontOk` means the front record's key pair has a code, and the code hashes to the
front record's commitment. -/
def FrontIdIO (PT : ArmTPub WF WS₁ WJ WS₂ WTl) : Prop :=
  ∀ (f : FrontRec) (r : WF), PT.frontOk f r = true →
    ∃ code, PV.EncId.encF (_root_.Run.bytesToDig cStored) f.cm f.rcd = some code ∧
      VerifiableInference.OnPublicFiles.hashOf _root_.Fmt.oracle code = f.commitment

/-- **IO equation for `PL.instOf`** (instantiation obligation): where `lb` makes the instance, the
builder takes the front record's prompt and output with the witness's further tokens `auxOf r`. -/
def BuildIO (PL : ArmLbPub WLb) (auxOf : WLb → List Token) : Prop :=
  ∀ (f : FrontRec) (r : WLb) (x : _root_.ProofFile.Inst), PL.instOf f r = some x →
    (VerifiableInference.OnPublicFiles.Flat.buildReq (f.prompt, f.output) (auxOf r)).isSome = true

/-- **IO equation for `PT.frontOk`, its `seed0` part, in semantic form** (instantiation obligation):
passing `frontOk` means `seed0` holds, once laid, for every decoded proof with the front record's key
pair (`seed0` reads only `cm` and `rcd.1`, `Front.Gates.fastStepsT_laid`). -/
def Seed0IO (PT : ArmTPub WF WS₁ WJ WS₂ WTl) : Prop :=
  ∀ (f : FrontRec) (r : WF), PT.frontOk f r = true →
    ∀ (d : DecodedProof) (st : FastSteps), d.cm = f.cm → d.rcd = f.rcd →
      stepsAt f.commitment f.prompt f.output d = some st →
      st.laidT = true → st.laidL = true → st.laidB = true → st.seed0 = true

/-- **IO equation for `PT.seedJOk`, in semantic form** (instantiation obligation): passing `seedJOk`
means `seedJ` holds, once laid, for every decoded proof whose leaf file has the front record's leaf
pair (`seedJ` reads only `e.cm` and `e.rcd.1`). -/
def SeedJIO (PT : ArmTPub WF WS₁ WJ WS₂ WTl) : Prop :=
  ∀ f : FrontRec, PT.seedJOk f = true →
    ∀ (d : DecodedProof) (st : FastSteps), d.e.cm = f.leafCm → d.e.rcd = f.leafRcd →
      stepsAt f.commitment f.prompt f.output d = some st →
      st.laidT = true → st.laidL = true → st.laidB = true → st.seedJ = true

/-- **`buildOk`, `encOk`, `idOk` from `frontOk` and `lb`'s instance** (`Front.front_of`). -/
theorem front_gates {auxOf : WLb → List Token} {f : FrontRec} {d : DecodedProof} {st : FastSteps}
    {rF : WF} {rL : WLb} {x : _root_.ProofFile.Inst}
    (hio : FrontIdIO PT) (hbio : BuildIO PL auxOf) (hF : PT.frontOk f rF = true)
    (hL : PL.instOf f rL = some x) (haux : d.aux = auxOf rL) (hcm : d.cm = f.cm)
    (hrcd : d.rcd = f.rcd) (hs : stepsAt f.commitment f.prompt f.output d = some st) :
    st.buildOk = true ∧ st.encOk = true ∧ st.idOk = true := by
  obtain ⟨hb, he, hi⟩ := Front.front_of PV.Ride.letsThe storedPublicFiles _root_.Fmt.oracle hs
  have hb' : st.buildOk = true := by rw [hb, haux]; exact hbio f rL x hL
  obtain ⟨code, hc, hh⟩ := hio f rF hF
  have hc' : PV.EncId.encF (_root_.Run.bytesToDig (cOf storedPublicFiles _root_.Fmt.oracle)) d.cm d.rcd
      = some code := by rw [hcm, hrcd]; exact hc
  refine ⟨hb', ?_, ?_⟩
  · rw [he hb', hc']; rfl
  · rw [hi code hc' hb', hh]; simp

/-- **The front gates of a whole run.** Under the `Init` conjuncts `commitment`/`prompt`/`output`
(named as `InitRun`'s fields) and the IO equations, a run of `Q` at `qSteps` gives a witness part `rL`
of `lb` such that every decoded proof tied to the run's front record (and to `rL` for `aux`) has
`buildOk`, `encOk`, `idOk` at `pub`, and `seed0`, `seedJ` once laid. -/
theorem gates_of_run {nP nO : ℕ} {auxOf : WLb → List Token} {pub : PubIn nP nO (F P)}
    {s₀ s : RunSt}
    (commitment : s₀.front.commitment = commitmentOf pub)
    (prompt : s₀.front.prompt = tokensOf pub.prompt)
    (output : s₀.front.output = tokensOf pub.output)
    (hio : FrontIdIO PT) (hbio : BuildIO PL auxOf) (hs0 : Seed0IO PT) (hsJ : SeedJIO PT)
    (h : (QQ).Runs s₀ s) :
    ∃ rL : WLb, ∀ (d : DecodedProof) (st : FastSteps), d.aux = auxOf rL → d.cm = s₀.front.cm →
      d.rcd = s₀.front.rcd → d.e.cm = s₀.front.leafCm → d.e.rcd = s₀.front.leafRcd →
      stepsAt (commitmentOf pub) (tokensOf pub.prompt) (tokensOf pub.output) d = some st →
      st.buildOk = true ∧ st.encOk = true ∧ st.idOk = true ∧
        (st.laidT = true → st.laidL = true → st.laidB = true → st.seed0 = true ∧ st.seedJ = true) := by
  obtain ⟨⟨rF, hF⟩, hJ, rL, x, hL, -⟩ :=
    refusals_of_run (y := y) (C := C) (PT := PT) (PL := PL) (PB := PB) (inhB := inhB) h
  refine ⟨rL, fun d st haux hcm hrcd hecm herc hs => ?_⟩
  rw [← commitment, ← prompt, ← output] at hs
  obtain ⟨h1, h2, h3⟩ := front_gates hio hbio hF hL haux hcm hrcd hs
  exact ⟨h1, h2, h3, fun hT hLd hB =>
    ⟨hs0 _ _ hF d st hcm hrcd hs hT hLd hB, hsJ _ hJ d st hecm herc hs hT hLd hB⟩⟩

end QSteps

end FlashVerify.Lane.Lookup.ArmLemmaQ
