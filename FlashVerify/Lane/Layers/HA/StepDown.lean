import FlashVerify.Lane.Layers.HA.FormValue
import FlashVerify.Lane.Layers.HA.Row
import Johnson.Desc.First.ProdV.Level

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G11 `StepDown`: K3's step from one product-tree level to the next

After a level (`ProdV.level`: a masked sum with ends `vL·vR`, then the round LINE that draws `xi`),
`ProdV.stepDown` (`Johnson/Desc/First/ProdV/Level.lean:106`) makes the next level's point
`xi :: r` and its start form `(1 − xi)·slot(sL) + xi·slot(sR)`. The next level's hearing needs the
form's public part `T = (1 − xi)·vL + xi·vR` (`MaskedSum.hear` step 1, G3).

* **The gadget is `E3.FoldPair`** at `(vL, vR, xi)`: `T = vL + xi·(vR − vL)`, 3 cells, degree 2
  (cheaper than G3's two `MAdd`s). The next point and the next form are a **recipe** (no cell): the
  point is the draws, the form's two coefficients `1 − xi` and `xi` are linear in the `xi` cell, so a
  later `RowConst` (G8) takes them as expressions.
* Spec side: `stepDown_point` (the point, by `rfl`); `stepDown_form` (the form read in the field:
  slots `(sL, 1 − xi)`, `(sR, xi)`, no entries, constant 0); `stepDown_publicPart` (where `sL`, `sR` are
  shown, the public part reads `(1 − xi)·vL + xi·vR`); `stepDown_tie` (`FoldPair`'s output is it).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_add tw_sub tw_mul tw_one tw_zero)
open OnBytes (E zeroE oneE addE subE mulE)
open OnBytes.Model (Aff Fork)
open VerifiableInference.Desc.First.ProdV (LevelOut stepDown)

/-- **The next point** is the LINE draw in front of the level's point (no arithmetic). -/
theorem stepDown_point (o : LevelOut) : (stepDown o).1 = #[o.xi] ++ o.r := rfl

/-- **The next start form, read in the field**: `(1 − xi)` under `sL`, `xi` under `sR`, nothing else. -/
theorem stepDown_form (o : LevelOut) :
    slotsTw (stepDown o).2 = [(o.sL, 1 - tw o.xi), (o.sR, tw o.xi)] ∧
      (stepDown o).2.ents.toList = [] ∧ tw (stepDown o).2.const = 0 := by
  have e : (stepDown o).2 = Aff.addMul (Aff.addMul {} (Aff.slot o.sL) (subE oneE o.xi))
      (Aff.addMul {} (Aff.slot o.sR) o.xi) oneE := rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · unfold slotsTw
    rw [FlashVerify.Pilot.K3Tie.addMul_slots, FlashVerify.Pilot.K3Tie.addMul_slots,
      FlashVerify.Pilot.K3Tie.addMul_slots]
    simp [Aff.slot, tw_mul, tw_sub, tw_one]
  · rw [FlashVerify.Pilot.K3Tie.addMul_ents, FlashVerify.Pilot.K3Tie.addMul_ents,
      FlashVerify.Pilot.K3Tie.addMul_ents]
    rfl
  · rw [FlashVerify.Pilot.K3Tie.addMul_const, FlashVerify.Pilot.K3Tie.addMul_const,
      FlashVerify.Pilot.K3Tie.addMul_const]
    simp [Aff.slot, tw_zero]

/-- **The next form's public part**: where `sL` and `sR` are shown (`vL`, `vR`), it returns and
reads `(1 − xi)·vL + xi·vR`. -/
theorem stepDown_publicPart (o : LevelOut) (F : Fork) (vL vR : E) (hL : F.shown o.sL = some vL)
    (hR : F.shown o.sR = some vR) :
    ∃ T, F.publicPart (stepDown o).2 = some T ∧ tw T = (1 - tw o.xi) * tw vL + tw o.xi * tw vR := by
  obtain ⟨hs, -, hc⟩ := stepDown_form o
  have hsl : (stepDown o).2.slots.toList.map (·.1) = [o.sL, o.sR] := by
    have := congrArg (List.map (·.1)) hs
    simpa [slotsTw, List.map_map, Function.comp_def] using this
  obtain ⟨T, hT, hv⟩ := publicPart_eq F (stepDown o).2 (fun x hx => by
    have : x.1 ∈ (stepDown o).2.slots.toList.map (·.1) := List.mem_map_of_mem hx
    rw [hsl] at this
    rcases List.mem_cons.mp this with h | h
    · exact ⟨vL, h ▸ hL⟩
    · rw [List.mem_singleton] at h; exact ⟨vR, h ▸ hR⟩)
  refine ⟨T, hT, ?_⟩
  rw [hv, hc, formM_eq, zero_add]
  have hm : (stepDown o).2.slots.toList.map (fun x => (tw x.2, tw ((F.shown x.1).getD zeroE))) =
      [(1 - tw o.xi, tw vL), (tw o.xi, tw vR)] := by
    have e : (stepDown o).2.slots.toList.map (fun x => (tw x.2, tw ((F.shown x.1).getD zeroE))) =
        (slotsTw (stepDown o).2).map (fun x => (x.2, tw ((F.shown x.1).getD zeroE))) := by
      simp [slotsTw, List.map_map, Function.comp_def]
    rw [e, hs]
    simp [hL, hR]
  rw [hm]
  simp

/-- **`FoldPair` makes the next `T`**: cells meaning `vL`, `vR` and `xi` give the public part of the
next start form. -/
theorem stepDown_tie {i : FoldIn (F P)} {c : Ext (F P)} (h : foldSpec i c) (o : LevelOut) (F : Fork)
    (vL vR : E) (hL : F.shown o.sL = some vL) (hR : F.shown o.sR = some vR)
    (ha : toE i.a = tw vL) (hb : toE i.b = tw vR) (hg : toE i.g = tw o.xi) :
    ∃ T, F.publicPart (stepDown o).2 = some T ∧ toE c = tw T := by
  obtain ⟨T, hT, hv⟩ := stepDown_publicPart o F vL vR hL hR
  refine ⟨T, hT, ?_⟩
  rw [hv, h, ha, hb, hg]
  ring

end FlashVerify.Lane.Layers.HA
