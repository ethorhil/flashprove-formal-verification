import FlashVerify.Serial.ClaimTie

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# How a chain-1 step carries `ClaimTie`: three generic laws (Lead 7 ruling 312; Composition (4), 15 Nov 2026)

Design note: `docs/lane-notes/composition-claimiface-laws.md`. `ClaimTie I pl w h s` (`ClaimTie.lean`) reads the
state `s` only through `I.pendingDoor`, `I.ahead` and `I.OtherOk`; `ClaimIface` has no law for how a block step moves
them. These three laws are generic in `I`, stated once for every lane:

* **L1 `ClaimFrame I pl s s'`**: the step keeps the three fields; **`claimTie_frame`** carries `ClaimTie` with the SAME
  witness and hist. (Batch's close[2] `hpend`/`hahead`/`hother` are its three conjuncts at `shut`.)
* **L2 `ClaimView I view`** (an INSTANCE law, owner Batch, ruling 312): the three fields read `s` only through `view`;
  **`frame_of_view`** turns L1 for a step into `view s' = view s`.
* **L3 `ClaimStep I pl w h s w' h' s' δ`**: a claim-writing step, where both sides of `ClaimTie`'s equation grow by the same
  `δ` (`ops.V` has no cancellation, so never a difference); **`claimTie_step`**. Each lane owes its own L3 per step
  that changes `view` (ruling 312).

**Layer.** The value-law (spec) layer: nothing about cells. **First citer** (lands with it, rulings 273/312): Batch's
close[2] exit (`K9ShutExit`) or Head's K11 `cut₁` match; until then PROVED, NOT WIRED.
-/

namespace FlashVerify.Serial.ValueLaw

open FlashVerify.Serial
open VerifiableInference.Desc.First (S)

section Frame

variable {Pl : Type} {NL : Nat} {StageH : Type} {ops : ValOps}
variable (I : ClaimIface Pl NL StageH ops) (pl : Pl)

/-- **L1: the step keeps the claim fields** (`pendingDoor` and `ahead` equal, `OtherOk` carried). -/
def ClaimFrame (s s' : S) : Prop :=
  (∀ (d : I.DeclC) (p : I.Pend), I.pendingDoor pl d p s' = I.pendingDoor pl d p s) ∧
    (∀ (d : I.DeclC) (h : Hist NL StageH), I.ahead pl d s' h = I.ahead pl d s h) ∧
    (∀ d : I.DeclC, I.OtherOk d s → I.OtherOk d s')

/-- **`ClaimTie` across a step that keeps the claim fields**: same witness, same hist. -/
theorem claimTie_frame {w : CutW I} {h : Hist NL StageH} {s s' : S} (ht : ClaimTie I pl w h s)
    (hf : ClaimFrame I pl s s') : ClaimTie I pl w h s' := by
  obtain ⟨he, hla, hsa, ho, hc⟩ := ht
  obtain ⟨hp, hA, hO⟩ := hf
  refine ⟨?_, hla, hsa, hO _ ho, hc⟩
  rw [hp, hA]
  exact he

theorem claimFrame_refl (s : S) : ClaimFrame I pl s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩

theorem claimFrame_trans {s s' s'' : S} (h1 : ClaimFrame I pl s s') (h2 : ClaimFrame I pl s' s'') :
    ClaimFrame I pl s s'' :=
  ⟨fun d p => (h2.1 d p).trans (h1.1 d p), fun d h => (h2.2.1 d h).trans (h1.2.1 d h),
    fun d ho => h2.2.2 d (h1.2.2 d ho)⟩

/-- **L2 (an instance law): the claim fields read the state only through `view`.** -/
structure ClaimView {CV : Type} (view : S → CV) : Prop where
  pend_view : ∀ (q : Pl) (d : I.DeclC) (p : I.Pend) (s s' : S), view s' = view s →
    I.pendingDoor q d p s' = I.pendingDoor q d p s
  ahead_view : ∀ (q : Pl) (d : I.DeclC) (s s' : S) (h : Hist NL StageH), view s' = view s →
    I.ahead q d s' h = I.ahead q d s h
  other_view : ∀ (d : I.DeclC) (s s' : S), view s' = view s → I.OtherOk d s → I.OtherOk d s'

/-- **A step that keeps the view keeps the claim fields.** -/
theorem frame_of_view {CV : Type} {view : S → CV} (hv : ClaimView I view) {s s' : S} (e : view s' = view s) :
    ClaimFrame I pl s s' :=
  ⟨fun d p => hv.pend_view pl d p s s' e, fun d h => hv.ahead_view pl d s s' h e,
    fun d => hv.other_view d s s' e⟩

/-- **L3: a claim-writing step**: both sides of `ClaimTie`'s equation grow by the same `δ`, the coins are kept, and
the agreement, `OtherOk` and cell parts carry. -/
structure ClaimStep (w : CutW I) (h : Hist NL StageH) (s : S) (w' : CutW I) (h' : Hist NL StageH) (s' : S)
    (δ : ops.V) : Prop where
  lhs : ops.add w'.claim (I.pendingDoor pl w'.declC w'.pend s') =
    ops.add (ops.add w.claim (I.pendingDoor pl w.declC w.pend s)) δ
  rhs : ops.add (I.claimRun pl w'.declC h') (I.ahead pl w'.declC s' h') =
    ops.add (ops.add (I.claimRun pl w.declC h) (I.ahead pl w.declC s h)) δ
  coins : w'.declC = w.declC
  links : LinkAgree I w.declC h → LinkAgree I w.declC h'
  stages : StageAgree I w.declC h → StageAgree I w.declC h'
  other : I.OtherOk w.declC s → I.OtherOk w.declC s'
  cur : (h'.cur.pos, h'.cur.seeds) = w'.cur

/-- **`ClaimTie` across a claim-writing step.** -/
theorem claimTie_step {w w' : CutW I} {h h' : Hist NL StageH} {s s' : S} {δ : ops.V}
    (ht : ClaimTie I pl w h s) (hs : ClaimStep I pl w h s w' h' s' δ) : ClaimTie I pl w' h' s' := by
  obtain ⟨he, hla, hsa, ho, -⟩ := ht
  refine ⟨?_, ?_, ?_, ?_, hs.cur⟩
  · rw [hs.lhs, hs.rhs, he]
  · rw [hs.coins]
    exact hs.links hla
  · rw [hs.coins]
    exact hs.stages hsa
  · rw [hs.coins]
    exact hs.other ho

/-- **L1 is L3 at `δ = 0`** with the witness and hist unchanged (`vadd_zero`), so a lane may state every step as L3.
The cell part is `ClaimTie`'s own fifth conjunct, so it is an argument here. -/
theorem claimStep_of_frame {w : CutW I} {h : Hist NL StageH} {s s' : S} (hf : ClaimFrame I pl s s')
    (hc : (h.cur.pos, h.cur.seeds) = w.cur) : ClaimStep I pl w h s w h s' ops.zero := by
  obtain ⟨hp, hA, hO⟩ := hf
  refine ⟨?_, ?_, rfl, id, id, hO _, hc⟩
  · rw [hp, I.vadd_zero]
  · rw [hA, I.vadd_zero]

end Frame

end FlashVerify.Serial.ValueLaw
