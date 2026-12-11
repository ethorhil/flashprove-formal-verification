import FlashVerify.Lane.Lookup.K3Lloc
import FlashVerify.Lane.Lookup.K3ChunkKey
import FlashVerify.Lane.Lookup.K3ChunkProof
import FlashVerify.Lane.Layers.HA.NonZero

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, row A: β ≠ 0 at the K3 places comes from the chain, not from a row check

Ruling 211 (4) asks: does every Sum/Level call's β (the one element its "PSC Y" round draws) lie
among the elements the round draws with `Fmt.drawNZ`? If yes, `SumOps`' `hβ` (upstream's
`isZeroE β = false`) holds of the views the `Q3L` chain derives and the K3-lay rows need no zero
check; if not, a Y row would need an in-circuit inverse check.

**Answer: yes, at both K3 place shape tables.** Two facts:

* **Chain layer** (`beta_nz_of_view`): a view that `roundStepV` derives at a shape drawing exactly
  one element, with `drawNZ = 1`, outside the kind `seeds`, has exactly one drawn element `b`, and
  `isZeroE (E.ofTriple b) = false`. The view's draws are `Fmt.drawRound` of the round's row by
  `roundStepV`'s definition; `drawRound` draws the plain elements first and the `drawNZ` ones
  **last** (`HA.drawRound_elems`) — so the `drawNZ` elements are a **suffix** of the draws, not a
  prefix as ruling 211 (4) phrased it. With `drawE = drawNZ = 1` the suffix is the whole list, so
  the two readings agree here; for a shape with `drawE > drawNZ ≥ 1` only the LAST `drawNZ` elements
  carry the fact.
* **Plan layer** (`key_y`, `proof_y`, by `decide`): in `K3ChunkKey.shapes` (place `key:c1:l0:p2`)
  and `K3ChunkProof.shapes` (place `proof:c1:l0:p2`, and `proof:c1:l24:p3`, whose
  `K3ChunkHead.shapes` is this table by `abbrev`), every shape named `PSC Y` or `PSC Y/2` has
  `drawE = 1`, `drawNZ = 1` and kind `.elems`.

**Scope, stated so it is not over-read.** (1) The plan facts are about these Lean shape tables. That
the tables are the stored places' shapes is the open class (c) row *"K3-C's `planStr` ↔ the stored
place"* (`docs/obligations.md`), unchanged by this file. (2) Which rounds of a K3-lay plan run
`SumOps`' Y op is fixed by the `Q3L` codes, which are not instantiated per place yet; the tie must
place the Y op only on these shapes. (3) Nothing consumes these lemmas yet: their consumer is the
tie theorem's Sum/Level part (`hβ`), after HA-1's composites.

**First caller (ruling 216): none yet — PROVED, NOT WIRED.** The first caller will be the tie
theorem's Sum/Level part, discharging `hβ` of `SumOk` / `LevelOk` / `BitsOk` at the K3 places
(after `SumOps`/`LevelOps`, both on main); not written.
-/

namespace FlashVerify.Lane.Lookup.K3LayC

open OnBytes (E isZeroE)
open FlashVerify.Lane.Lookup.K3Chunk (Shape TS)
open FlashVerify.Lane.Lookup.K3Lloc (roundStepV roundStepV_eq)

/-- **β ≠ 0 from the chain step alone.** A view `roundStepV` derives at a shape that draws one
element with `drawNZ = 1` (kind not `seeds`) has exactly one drawn element, and it is not 0 in the
form upstream's `isZeroE` tests. -/
theorem beta_nz_of_view {lab : ℕ} {sh : Shape} {s s' : TS} {w : List UInt64 × ℕ}
    {v : Fmt.RoundView} (h : roundStepV lab sh s w = some (s', v)) (hk : sh.kd ≠ .seeds)
    (h1 : sh.e.drawE = 1) (hnz : sh.e.drawNZ = 1) :
    ∃ b, v.drawn.elems = [b] ∧ isZeroE (E.ofTriple b) = false := by
  obtain ⟨-, row, rfl⟩ := roundStepV_eq h
  obtain ⟨xs, ys, he, hxl, hyl, hy⟩ :=
    FlashVerify.Lane.Layers.HA.drawRound_elems .two sh.e sh.kd row hk
  rw [h1, hnz] at hxl
  rw [hnz] at hyl
  have hx : xs = [] := List.eq_nil_of_length_eq_zero hxl
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hyl
  subst hx
  refine ⟨b, by simpa using he, ?_⟩
  exact FlashVerify.Lane.Layers.HA.isZeroE_ofTriple b (hy b (by simp))

/-- **Plan fact, `key:c1:l0:p2`**: every Y shape draws one element, with `drawNZ = 1`, kind `.elems`. -/
theorem key_y : ∀ s : Fin 12,
    ((K3ChunkKey.shapes s).e.name = "PSC Y" ∨ (K3ChunkKey.shapes s).e.name = "PSC Y/2") →
      (K3ChunkKey.shapes s).e.drawE = 1 ∧ (K3ChunkKey.shapes s).e.drawNZ = 1 ∧
        (K3ChunkKey.shapes s).kd = .elems := by
  decide

/-- **Plan fact, `proof:c1:l0:p2` (and `proof:c1:l24:p3`, same table)**: every Y shape draws one
element, with `drawNZ = 1`, kind `.elems`. -/
theorem proof_y : ∀ s : Fin 13,
    ((K3ChunkProof.shapes s).e.name = "PSC Y" ∨ (K3ChunkProof.shapes s).e.name = "PSC Y/2") →
      (K3ChunkProof.shapes s).e.drawE = 1 ∧ (K3ChunkProof.shapes s).e.drawNZ = 1 ∧
        (K3ChunkProof.shapes s).kd = .elems := by
  decide

/-- The Y shapes are present (a known-present case for the two `decide`s above: neither holds
vacuously). -/
theorem y_present : (K3ChunkKey.shapes 2).e.name = "PSC Y" ∧ (K3ChunkKey.shapes 5).e.name = "PSC Y/2" ∧
    (K3ChunkProof.shapes 3).e.name = "PSC Y" ∧ (K3ChunkProof.shapes 7).e.name = "PSC Y/2" := by
  decide

end FlashVerify.Lane.Lookup.K3LayC
