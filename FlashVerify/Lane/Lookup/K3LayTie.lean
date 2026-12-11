import FlashVerify.Lane.Lookup.K3LaySeq

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A step 3 (first piece): a K3-lay run is a block-local run

`K3Lloc.decide_ok_of_rows` takes an `lloc` run over K3's round positions (`hrun`). The K3-lay chunk
certifies a run of `K3LaySeq.Q3L` instead. This file is the bridge: **a `Q3L` run with witnesses
`ws` gives an `lloc` run with the same witnesses**, from the same chain state, appending to any
record the views `roundStepV` derives — because both sequences make the *same* `roundStepV` call on
the same chain state and witness (`Q3L` then runs the course's small step, `lloc` appends the view).

* `shapesOf codes`, `plan0 plan`: `lloc`'s shapes and plan from `Q3L`'s codes and plan (the plan
  constants dropped).
* **`lloc_of_q3l`**: the bridge, generic in the number of steps.

This piece does not depend on the open ruling on what the K3-lay rows must check
(`docs/lane-notes/K3-rowA-sizing.md` §6): every route to `decide_ok_of_rows` needs it.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open FlashVerify.Contract
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS)
open FlashVerify.Lane.Lookup.K3Lloc (roundStepV LState llocStep lloc)
open FlashVerify.Lane.Lookup.K3LaySpec (LayS layStep)
open FlashVerify.Pilot.ChunkVmM (PlanE)
open OnBytes.Model (Aff)

/-- `lloc`'s shapes: each code's round shape. -/
def shapesOf {m : ℕ} (codes : Fin m → Code) (s : Fin m) : Shape := (codes s).sh

/-- `lloc`'s plan: `Q3L`'s plan with the plan constants dropped. -/
def plan0 {m : ℕ} (plan : List (PlanE m 2)) : List (PlanE m 0) :=
  plan.map fun e => (e.1, (#v[] : Vector ℕ 0))

theorem plan0_get {m : ℕ} (plan : List (PlanE m 2)) (k : ℕ) (s : Fin m) (a : Vector ℕ 2)
    (h : plan[k]? = some (s, a)) : (plan0 plan)[k]? = some (s, #v[]) := by
  simp [plan0, List.getElem?_map, h]

/-- **A `Q3L` run is an `lloc` run** over round positions (`k + steps ≤ n`), with the same
witnesses, from the same chain state: the chain ends where `Q3L`'s does, the record is kept, and the
views appended are the ones `roundStepV` derives. -/
theorem lloc_of_q3l (lab : ℕ) {m : ℕ} (codes : Fin m → Code) (plan : List (PlanE m 2))
    {Cl : Type} (claim : Aff → Cl) (p3 : VerifiableInference.Desc.First.Look.P) (n : ℕ) :
    ∀ (steps k : ℕ) (σ σ' : GS3) (ws : ∀ j, (Q3L lab codes plan).ω j) (lay : LayS),
      k + steps ≤ n →
      (Q3L lab codes plan).runFrom ws k steps σ = some σ' →
      ∃ vs : List Fmt.RoundView,
        (lloc lab (shapesOf codes) (plan0 plan) claim p3 n).runFrom (fun j => ws j) k steps
            ⟨σ.ts, lay⟩ = some ⟨σ'.ts, ⟨lay.rcd, lay.rs ++ vs⟩⟩ := by
  intro steps
  induction steps with
  | zero =>
    intro k σ σ' ws lay _ h
    have hs : σ = σ' := by simpa [SeqSpec.runFrom] using h
    subst hs
    exact ⟨[], by simp [SeqSpec.runFrom]⟩
  | succ s ih =>
    intro k σ σ' ws lay hk h
    simp only [SeqSpec.runFrom] at h
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    have hkn : k < n := by omega
    have h1' : stepAt3 lab codes plan k σ (ws k) = some σ1 := h1
    unfold stepAt3 at h1'
    cases hpl : plan[k]? with
    | none => rw [hpl] at h1'; cases h1'
    | some e =>
      obtain ⟨sc, a⟩ := e
      rw [hpl] at h1'
      simp only at h1'
      by_cases hw : (codes sc).op.wordsOK (ws k).1 = true
      swap
      · rw [if_neg hw] at h1'; cases h1'
      rw [if_pos hw] at h1'
      cases hrv : roundStepV lab (codes sc).sh σ.ts (ws k) with
      | none => rw [hrv] at h1'; cases h1'
      | some p =>
        obtain ⟨ts', v⟩ := p
        rw [hrv] at h1'
        simp only at h1'
        obtain ⟨h', -, rfl⟩ := Option.map_eq_some_iff.mp h1'
        have hstep : llocStep lab (shapesOf codes) (plan0 plan) claim p3 n k ⟨σ.ts, lay⟩ (ws k) =
            some ⟨ts', ⟨lay.rcd, lay.rs ++ [v]⟩⟩ := by
          unfold llocStep
          rw [if_pos hkn, plan0_get plan k sc a hpl]
          simp only [shapesOf]
          rw [hrv]
          have hlay : layStep claim p3 n k lay [v] = some ⟨lay.rcd, lay.rs ++ [v]⟩ := by
            unfold layStep
            rw [if_pos hkn, if_pos (by simp)]
          simp [hlay]
        obtain ⟨vs, hvs⟩ := ih (k + 1) _ σ' ws ⟨lay.rcd, lay.rs ++ [v]⟩ (by omega) h2
        refine ⟨v :: vs, ?_⟩
        simp only [SeqSpec.runFrom]
        rw [hstep]
        simp only [Option.bind_some]
        rw [hvs]
        simp

end FlashVerify.Lane.Lookup.K3LayC
