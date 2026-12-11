import FlashVerify.Arm.StepRun

/-! # Route (A) sizing: `opensOK` splits over a block's parts

Lead's condition before route (A) moves `seq`/`readPart` (14 Nov): `slotPlan` collects roots as it
goes (`roots' := roots ++ rootsOf w.1`), so the plan at part `n` depends on every earlier part. Does
a per-part `opensOK` guard still give the whole-run `opensOK` that `OpensTie` asks for?

**Yes. This file proves it.** The second stretch's plan starts from the roots *after* the first
stretch's items. That is exactly the carry the reader leaves (`readRounds_roots`), and exactly the
`c'.roots` that `K12ChunkBaseRead.commit_read` already reports. So the guard in part `n`'s `readPart`
checks against that part's own start carry, `s.chain.roots`. This is the same pattern `armRun_parts`
(`Arm/StepRun.lean:77`) uses across *blocks*, here used across the *parts of one block*.

Nothing here edits `Arm/Step.lean` (arm-ties' file). `opensOK_of_forall₂` is on `lane/front44` but
not on `main`, so the converse of `opensOK_spec` is reproved locally as `opensOK_of_forall₂'`. -/

set_option autoImplicit false

namespace FlashVerify.Lane.Prox.K12OpensSplit

open FlashVerify.Arm
open FlashVerify.Contract (OpenedLeaf)
open FlashVerify.Lane.Head.RoundChannel (rootsOf)

/-- The converse of `opensOK_spec`: one leaf per slot, each passing, gives `opensOK`. -/
theorem opensOK_of_forall₂' {X : BCtx} {roots : List ByteArray} {ds : List Fmt.DeclaredRound}
    {drs : List Fmt.Drawn} {ws : List (List Fmt.ItemValue × ℕ)} {ls : List OpenedLeaf}
    (h : List.Forall₂ (fun p l => slotOK X p l = true) (slotPlan X roots ds drs ws) ls) :
    opensOK X roots ds drs ws ls = true := by
  simp only [opensOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.length_eq.symm, ?_⟩
  generalize slotPlan X roots ds drs ws = pl at h
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro q hq
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hp
    · exact ih q hq

/-- **`opensOK` over two stretches of rounds** from the first's check at `roots` and the second's at
the roots after the first's items. This is the per-part → whole-run step route (A) needs. -/
theorem opensOK_append (X : BCtx) (roots : List ByteArray) (ds₁ ds₂ : List Fmt.DeclaredRound)
    (drs₁ drs₂ : List Fmt.Drawn) (ws₁ ws₂ : List (List Fmt.ItemValue × ℕ))
    (ls₁ ls₂ : List OpenedLeaf)
    (h1 : drs₁.length = ds₁.length) (h2 : ws₁.length = ds₁.length)
    (ho₁ : opensOK X roots ds₁ drs₁ ws₁ ls₁ = true)
    (ho₂ : opensOK X (roots ++ ws₁.flatMap (fun w => rootsOf w.1)) ds₂ drs₂ ws₂ ls₂ = true) :
    opensOK X roots (ds₁ ++ ds₂) (drs₁ ++ drs₂) (ws₁ ++ ws₂) (ls₁ ++ ls₂) = true := by
  apply opensOK_of_forall₂'
  rw [slotPlan_append X roots ds₁ ds₂ drs₁ drs₂ ws₁ ws₂ h1 h2]
  exact forall₂_append (opensOK_spec ho₁) (opensOK_spec ho₂)

/-- **No openings, no leaves**: the empty stretch passes with no leaves (the base of a fold over
parts). -/
theorem opensOK_nil_rounds (X : BCtx) (roots : List ByteArray) :
    opensOK X roots [] [] [] [] = true := by
  simp [opensOK, slotPlan]

end FlashVerify.Lane.Prox.K12OpensSplit
