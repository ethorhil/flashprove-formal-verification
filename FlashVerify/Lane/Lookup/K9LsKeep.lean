import FlashVerify.Lane.Lookup.K9RunBehind
import Johnson.Desc.First.TailClaims.SelfRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Lookup.K9LsKeep

open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.First.TailClaims
open FlashVerify.Lane.Lookup.K8Claims (layTail)
open FlashVerify.Lane.Lookup.K9RunBehind (freeStep part_freeStep)
open OnBytes OnBytes.Model OnBytes.Model.HTailF2

/-- `onRow` keeps the slot coefficients.

**DELIBERATELY UNUSED — do not "fix" this as duplication, and do not take it for load-bearing.**
Nothing cites it: `coefBody_LS` below proves through `simp [onRow, …]`, the *definition*, not this
lemma. It is kept on the lead's ruling (14 Nov) because its cost is two lines plus a build-time
check, and an audited orphan is not dead weight the way an unaudited one would be — the
`#print axioms` line *performs* a check rather than documenting one.

**The general form lives on main and is stronger: `FKeep348.OnlyTrees.onRow`** (Batch), where
`OnlyTrees F F' := { F' with trees := F.trees } = F` — every non-`trees` field, against this one
field. Cite that, not this, for anything new. Note `OnlyTrees` means only-trees *within `F`*: it says
nothing about `tl`. -/
theorem onRow_LS (F : Fork) (t r : Nat) (f : HRow → HRow) : (onRow F t r f).LS = F.LS := rfl

/-- A `for` loop over a list, in `Id`, that keeps `LS`, keeps `LS`. -/
theorem forIn_list_LS {α : Type} (l : List α) (F : Fork) (body : α → Fork → Id (ForInStep Fork))
    (L : Array E) (hF : F.LS = L)
    (h : ∀ a G, G.LS = L → (body a G).run.value.LS = L) :
    (forIn l F body : Id Fork).LS = L := by
  induction l generalizing F with
  | nil => exact hF
  | cons a t ih =>
    rw [List.forIn_cons]
    have h1 := h a F hF
    dsimp only [bind, Bind.bind, pure, Pure.pure, Id.run] at h1 ⊢
    split
    · rename_i b hb
      rw [hb] at h1
      exact h1
    · rename_i b hb
      rw [hb] at h1
      exact ih b h1

theorem forIn_array_LS {α : Type} (l : Array α) (F : Fork) (body : α → Fork → Id (ForInStep Fork))
    (L : Array E) (hF : F.LS = L)
    (h : ∀ a G, G.LS = L → (body a G).run.value.LS = L) :
    (forIn l F body : Id Fork).LS = L := by
  rw [← Array.forIn_toList]
  exact forIn_list_LS _ F body L hF h

/-- Bind in `Id`, with the invariant carried. -/
theorem bind_LS (x : Id Fork) (f : Fork → Id Fork) (L : Array E)
    (hx : x.LS = L) (hf : ∀ r : Fork, r.LS = L → (f r).LS = L) : (x >>= f).LS = L := hf x hx

/-- Bind in `Id`, at a loop step, with the invariant carried. -/
theorem bind_step_LS (x : Id Fork) (f : Fork → Id (ForInStep Fork)) (L : Array E)
    (hx : x.LS = L) (hf : ∀ r : Fork, r.LS = L → (f r).run.value.LS = L) :
    (x >>= f).run.value.LS = L := hf x hx

theorem coefBody_LS (tl : HTailF2) (g : Forest.Heard) (F : Fork) : (coefBody tl g F).LS = F.LS := by
  unfold coefBody
  simp only [Id.run]
  refine bind_LS _ _ _ ?_ ?_
  · refine forIn_list_LS _ _ _ _ rfl ?_
    intro n G hG
    split <;> (try split) <;> simp [onRow, hG, ForInStep.value]
  intro r1 h1
  refine bind_LS _ _ _ ?_ ?_
  · refine forIn_list_LS _ _ _ _ h1 ?_
    intro q G hG
    refine bind_step_LS _ _ _ ?_ ?_
    · refine forIn_array_LS _ _ _ _ hG ?_
      intro p G' hG'
      simp [onRow, hG', ForInStep.value]
    intro r hr
    simpa [Id.run, ForInStep.value] using hr
  intro r2 h2
  refine bind_LS _ _ _ ?_ ?_
  · refine forIn_list_LS _ _ _ _ ?_ ?_
    · simpa [onRow] using h2
    intro e G hG
    simp [onRow, hG, ForInStep.value]
  intro r3 h3
  refine bind_LS _ _ _ ?_ ?_
  · refine forIn_list_LS _ _ _ _ ?_ ?_
    · simpa [onRow] using h3
    intro mu G hG
    simp [onRow, hG, ForInStep.value]
  intro r4 h4
  exact h4

/-- **The three smallness-test steps keep the slot coefficients.** `testsP` writes only through
`coefBody` (`HRow` fields of named rows, i.e. `F.trees`), so the fork it returns has the same `LS`. -/
theorem testsP_LS {nU : Array Nat} {tl : HTailF2} {F G : Fork}
    (h : testsP nU tl F = .ok G) : G.LS = F.LS := by
  unfold testsP at h
  cases hs : selfTestP tl nU F with
  | error e => simp [hs, bind, Except.bind] at h
  | ok u =>
    cases hc : coefficientsP tl F with
    | error e => simp [hs, hc, bind, Except.bind] at h
    | ok F' =>
      cases hr : rkSelfTestP tl F' with
      | error e => simp [hs, hc, hr, bind, Except.bind] at h
      | ok v =>
        simp [hs, hc, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        unfold coefficientsP at hc
        split at hc
        · simp at hc
        · rename_i g hg
          simp only [Except.ok.injEq] at hc
          subst hc
          exact coefBody_LS tl g F

/-- **p9's three runs on a layers link keep the slot coefficients.** For the composite that
`K9RunBehind.runBehind_layers` proves `L.runBehind s` equals: the K8 part of the result has
`F.LS = pk.F.LS`. Note `freeStep` is NOT the identity on the record (it normalises `rowsOwed`); this is
about `LS` only, and uses that it leaves the K8 part unchanged (`part_freeStep`). -/
theorem runBehind_layers_LS {nU : Array Nat} {s : S} {pk : K8Part}
    (hpk : k8PartP.get? s = some pk) {Gk : Fork}
    (hGk : testsP nU (layTail pk).tl (layTail pk).F = .ok Gk) :
    (k8PartP.get? (k8PartP.set (freeStep (k8PartP.set s (layTail pk))) { layTail pk with F := Gk })).map
      (fun p => p.F.LS) = some pk.F.LS := by
  have hpart : k8PartP.get? (freeStep (k8PartP.set s (layTail pk))) = some (layTail pk) := by
    rw [part_freeStep]; exact Law.part_set hpk (layTail pk)
  have h : k8PartP.get? (k8PartP.set _ { layTail pk with F := Gk }) = some _ :=
    Law.part_set hpart { layTail pk with F := Gk }
  rw [h]
  simp only [Option.map_some]
  exact congrArg some (testsP_LS hGk)

/-- **The same on an attention link** (no `free-slot` step): the composite of
`K9RunBehind.runBehind_attention` keeps `F.LS`. -/
theorem runBehind_attention_LS {nU : Array Nat} {s : S} {pk : K8Part}
    (hpk : k8PartP.get? s = some pk) {Gk : Fork}
    (hGk : testsP nU (layTail pk).tl (layTail pk).F = .ok Gk) :
    (k8PartP.get? (k8PartP.set (k8PartP.set s (layTail pk)) { layTail pk with F := Gk })).map
      (fun p => p.F.LS) = some pk.F.LS := by
  have hpart : k8PartP.get? (k8PartP.set s (layTail pk)) = some (layTail pk) :=
    Law.part_set hpk (layTail pk)
  have h : k8PartP.get? (k8PartP.set _ { layTail pk with F := Gk }) = some _ :=
    Law.part_set hpart { layTail pk with F := Gk }
  rw [h]
  simp only [Option.map_some]
  exact congrArg some (testsP_LS hGk)
end FlashVerify.Lane.Lookup.K9LsKeep
