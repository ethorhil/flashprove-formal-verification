import FlashVerify.Lane.Layers.K5GroupDutyT

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the K5 group step's multi-shape kind (MS-1 `MKind`, 17 codes)

* `HK s`: each code's hint cells; `stepK s`: its step circuit (one of the six families);
* `stepS`: every code's `PosDuty` (the families' duties at the code's constants);
* `kindG`: the `MKind` of the group (one chunk over the 162 rounds, progress one round per row,
  the plan table `planL "k5g:plan" (planG n0)`, ends `Ends.progStd` over a cut-digest gadget).
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext toE)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVmM
open Air.Flat

/-- The hint cells of each code. -/
def HK : Fin NC → TypeMap
  | ⟨0, _⟩ => VH (3 * (13 + 1)) (entC 0) 13
  | ⟨1, _⟩ => RH (3 * (opC 1).sent) (entC 1)
  | ⟨2, _⟩ => RH (3 * (opC 2).sent) (entC 2)
  | ⟨3, _⟩ => VH (3 * (opC 3).sent) (entC 3) 31
  | ⟨4, _⟩ => VH (3 * (7 + 1)) (entC 4) 7
  | ⟨5, _⟩ => VH (3 * (17 + 1)) (entC 5) 15
  | ⟨6, _⟩ => GH 0 (entC 6)
  | ⟨7, _⟩ => VH (3 * (2 + 1)) (entC 7) 3
  | ⟨8, _⟩ => VH (3 * (0 + 1)) (entC 8) 0
  | ⟨9, _⟩ => VH 0 (entC 9) 14
  | ⟨10, _⟩ => KH (3 * 20) (entC 10) 16
  | ⟨11, _⟩ => RH (3 * (opC 11).sent) (entC 11)
  | ⟨12, _⟩ => RH (3 * (opC 12).sent) (entC 12)
  | ⟨13, _⟩ => RH (3 * (opC 13).sent) (entC 13)
  | ⟨14, _⟩ => RH (3 * (opC 14).sent) (entC 14)
  | ⟨15, _⟩ => VH (3 * (opC 15).sent) (entC 15) 164
  | ⟨16, _⟩ => GH 0 (entC 16)
  | ⟨_ + 17, h⟩ => absurd h (by simp only [NC]; omega)

instance iHK : ∀ s, ProvableType (HK s)
  | ⟨0, _⟩ => inferInstanceAs (ProvableType (VH (3 * (13 + 1)) (entC 0) 13))
  | ⟨1, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 1).sent) (entC 1)))
  | ⟨2, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 2).sent) (entC 2)))
  | ⟨3, _⟩ => inferInstanceAs (ProvableType (VH (3 * (opC 3).sent) (entC 3) 31))
  | ⟨4, _⟩ => inferInstanceAs (ProvableType (VH (3 * (7 + 1)) (entC 4) 7))
  | ⟨5, _⟩ => inferInstanceAs (ProvableType (VH (3 * (17 + 1)) (entC 5) 15))
  | ⟨6, _⟩ => inferInstanceAs (ProvableType (GH 0 (entC 6)))
  | ⟨7, _⟩ => inferInstanceAs (ProvableType (VH (3 * (2 + 1)) (entC 7) 3))
  | ⟨8, _⟩ => inferInstanceAs (ProvableType (VH (3 * (0 + 1)) (entC 8) 0))
  | ⟨9, _⟩ => inferInstanceAs (ProvableType (VH 0 (entC 9) 14))
  | ⟨10, _⟩ => inferInstanceAs (ProvableType (KH (3 * 20) (entC 10) 16))
  | ⟨11, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 11).sent) (entC 11)))
  | ⟨12, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 12).sent) (entC 12)))
  | ⟨13, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 13).sent) (entC 13)))
  | ⟨14, _⟩ => inferInstanceAs (ProvableType (RH (3 * (opC 14).sent) (entC 14)))
  | ⟨15, _⟩ => inferInstanceAs (ProvableType (VH (3 * (opC 15).sent) (entC 15) 164))
  | ⟨16, _⟩ => inferInstanceAs (ProvableType (GH 0 (entC 16)))
  | ⟨_ + 17, h⟩ => absurd h (by simp only [NC]; omega)

instance : NeZero (opC 1).sent := ⟨by decide⟩
instance : NeZero (opC 2).sent := ⟨by decide⟩
instance : NeZero (opC 3).sent := ⟨by decide⟩
instance : NeZero (opC 11).sent := ⟨by decide⟩
instance : NeZero (opC 12).sent := ⟨by decide⟩
instance : NeZero (opC 13).sent := ⟨by decide⟩
instance : NeZero (opC 14).sent := ⟨by decide⟩
instance : NeZero (opC 15).sent := ⟨by decide⟩

variable (lab r0 wk n0 : ℕ)

/-- **The step circuit of each code** (a family at the code's constants). -/
def stepK : (s : Fin NC) → GeneralFormalCircuit (F P) (SA (HK s)) GCut
  | ⟨0, _⟩ => bStep lab r0 (entC 0) (kindC 0) (workC wk 0) (KbC 0) 13 (.sent 12) none (by decide) 13 (by decide)
  | ⟨1, _⟩ => @rStep lab r0 (entC 1) (kindC 1) (workC wk 1) (KbC 1) (opC 1).sent 1 ⟨by decide⟩ (by decide) (momPl _) false (by decide)
  | ⟨2, _⟩ => @rStep lab r0 (entC 2) (kindC 2) (workC wk 2) (KbC 2) (opC 2).sent 0 ⟨by decide⟩ (by decide) (momY _) true (by decide)
  | ⟨3, _⟩ => @vStep lab r0 (entC 3) (kindC 3) (workC wk 3) (KbC 3) (opC 3).sent ⟨by decide⟩ true 31 (by decide)
  | ⟨4, _⟩ => bStep lab r0 (entC 4) (kindC 4) (workC wk 4) (KbC 4) 7 (.sent 6) none (by decide) 7 (by decide)
  | ⟨5, _⟩ => bStep lab r0 (entC 5) (kindC 5) (workC wk 5) (KbC 5) 17 (.sent 1) none (by decide) 15 (by decide)
  | ⟨6, _⟩ => gStep lab r0 (entC 6) (kindC 6) (workC wk 6) (KbC 6) (by decide) false
  | ⟨7, _⟩ => bStep lab r0 (entC 7) (kindC 7) (workC wk 7) (KbC 7) 2 (.sent 0) (some 1) (by decide) 3 (by decide)
  | ⟨8, _⟩ => bStep lab r0 (entC 8) (kindC 8) (workC wk 8) (KbC 8) 0 .carried none (by decide) 0 (by decide)
  | ⟨9, _⟩ => jStep lab r0 (entC 9) (kindC 9) (workC wk 9) (KbC 9) 14 (by decide)
  | ⟨10, _⟩ => kStep lab r0 (entC 10) (kindC 10) (workC wk 10) (KbC 10) (by decide)
  | ⟨11, _⟩ => @rStep lab r0 (entC 11) (kindC 11) (workC wk 11) (KbC 11) (opC 11).sent 1 ⟨by decide⟩ (by decide) (momPl _) false (by decide)
  | ⟨12, _⟩ => @rStep lab r0 (entC 12) (kindC 12) (workC wk 12) (KbC 12) (opC 12).sent 1 ⟨by decide⟩ (by decide) (momPl _) false (by decide)
  | ⟨13, _⟩ => @rStep lab r0 (entC 13) (kindC 13) (workC wk 13) (KbC 13) (opC 13).sent 1 ⟨by decide⟩ (by decide) (momPl _) false (by decide)
  | ⟨14, _⟩ => @rStep lab r0 (entC 14) (kindC 14) (workC wk 14) (KbC 14) (opC 14).sent 0 ⟨by decide⟩ (by decide) (momY _) true (by decide)
  | ⟨15, _⟩ => @vStep lab r0 (entC 15) (kindC 15) (workC wk 15) (KbC 15) (opC 15).sent ⟨by decide⟩ false 164 (by decide)
  | ⟨16, _⟩ => gStep lab r0 (entC 16) (kindC 16) (workC wk 16) (KbC 16) (by decide) true
  | ⟨_ + 17, h⟩ => absurd h (by simp only [NC]; omega)

variable (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P)

include hlab hr hA in
/-- **Every code's position duty** (MS-1 `PosDuty`, plan check `tableAt 0 (planG n0)`, one round
per row). -/
theorem stepS : ∀ s : Fin NC, PosDuty (Q5G lab r0 wk n0) R5G.Rel (tableAt 0 (planG n0) s) 0 (fun j => j) 162
    (stepK lab r0 wk s)
  | ⟨0, _⟩ => fun a o _ hs => bDuty lab r0 wk n0 hlab hr 0 13 (.sent 12) none (by decide) rfl rfl (fun _ h => by cases h <;> decide) (fun _ h => by cases h <;> decide) (by norm_num) hA 13 a o hs
  | ⟨1, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 1 1 (by decide) (momPl _) false (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨2, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 2 0 (by decide) (momY _) true (by decide) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨3, _⟩ => fun a o _ hs => vDuty lab r0 wk n0 hlab hr 3 true 31 (by decide) rfl (fun _ => by decide) (by decide) hA a o hs
  | ⟨4, _⟩ => fun a o _ hs => bDuty lab r0 wk n0 hlab hr 4 7 (.sent 6) none (by decide) rfl rfl (fun _ h => by cases h <;> decide) (fun _ h => by cases h <;> decide) (by norm_num) hA 7 a o hs
  | ⟨5, _⟩ => fun a o _ hs => bDuty lab r0 wk n0 hlab hr 5 17 (.sent 1) none (by decide) rfl rfl (fun _ h => by cases h <;> decide) (fun _ h => by cases h <;> decide) (by norm_num) hA 15 a o hs
  | ⟨6, _⟩ => fun a o _ hs => gDuty lab r0 wk n0 hlab hr 6 false (by decide) rfl rfl a o hs
  | ⟨7, _⟩ => fun a o _ hs => bDuty lab r0 wk n0 hlab hr 7 2 (.sent 0) (some 1) (by decide) rfl rfl (fun _ h => by cases h <;> decide) (fun _ h => by cases h <;> decide) (by norm_num) hA 3 a o hs
  | ⟨8, _⟩ => fun a o _ hs => bDuty lab r0 wk n0 hlab hr 8 0 .carried none (by decide) rfl rfl (fun _ h => by cases h <;> decide) (fun _ h => by cases h <;> decide) (by norm_num) hA 0 a o hs
  | ⟨9, _⟩ => fun a o _ hs => jDuty lab r0 wk n0 hlab hr 9 (by decide) rfl rfl 14 a o hs
  | ⟨10, _⟩ => fun a o _ hs => kDuty lab r0 wk n0 hlab hr 10 (by decide) rfl rfl hA a o hs
  | ⟨11, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 11 1 (by decide) (momPl _) false (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨12, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 12 1 (by decide) (momPl _) false (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨13, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 13 1 (by decide) (momPl _) false (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨14, _⟩ => fun a o _ hs => rDuty lab r0 wk n0 hlab hr 14 0 (by decide) (momY _) true (by decide) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) a o hs
  | ⟨15, _⟩ => fun a o _ hs => vDuty lab r0 wk n0 hlab hr 15 false 164 (by decide) rfl (fun h => absurd h (by decide)) (by decide) hA a o hs
  | ⟨16, _⟩ => fun a o _ hs => gDuty lab r0 wk n0 hlab hr 16 true (by decide) rfl rfl a o hs
  | ⟨_ + 17, h⟩ => absurd h (by simp only [NC]; omega)

end FlashVerify.Lane.Layers.K5G
