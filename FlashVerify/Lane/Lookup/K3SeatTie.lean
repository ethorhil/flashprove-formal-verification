import FlashVerify.Lane.Lookup.K3SeatCensus
import Johnson.Desc.Kinds.Law.K6PubInScope
import Johnson.Desc.K6.Honest.Law.IotaWritten
import Johnson.Goal.Meaning.HeadShapeScope

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay seat census at the public files in the goals' scope (class (c) tie)

`K3SeatCensus.seatCensus_ok` is the census at written values: the head plan `pStored` and the
written place's shape `(coreW 3 false).shape`. `K3LayOwes.fromK3Lay6_of_decide.hcensus` asks it at
`p = parOf X.hS (workOf X)` and the shape `h3` of `placeAt X 24 false`. This file ties the two at
every public record `X` that `publicOf` returns on files in the goals' scope (so at the stored
files), by upstream theorems:

* `seatSh_par_in_scope` (tie (i), the part `seatSh` reads): `seatSh` reads of the plan only
  `Norm.ls`, `Norm.lt` and `floor`; these are the scan's closed values, whatever the free lines
  (`Meaning.HeadS.hS_in_scope`). The whole plan is NOT `pStored` in scope: `sizes.epsF/MF/KF` and
  the policy are free lines (`Ladder/Stored.lean`, `FreeLines`); only at `storedLines` do they agree.
  `work_in_scope`: `workOf X` is `pStored`'s work (`Meaning.HeadS.frame_in_scope`).
* `place_shape_in_scope` (tie (ii), the part `seatSh` and `v` read): the place's shape is
  `X.HLy.fs` (`InScope.calls_place`), with `dT, NC, rK, iota = 27, 6, 4, [1,1,1,0,0,0]`
  (`InScope.fs_in_scope`, `ProofFile.Honest.K6.iota_in_scope`); the written shape has the same four
  (`coreW_fields`, `decide +kernel`). The shapes are not claimed equal: the written calls are
  stripped of their tables.
* `hcensus_in_scope`: exactly `fromK3Lay6_of_decide.hcensus` at such `X`, from `seatCensus_shape`.
-/

namespace FlashVerify.Lane.Lookup.K3SeatTie

open OnBytes.Model.Forest (Shape)
open FlashVerify.Lane.Lookup.K3LaySeat (seatSh)
open FlashVerify.Lane.Lookup.K3SeatCensus (pStored seatCensus_shape)
open VerifiableInference.Desc.Kinds

/-- `seatSh` reads of the shape only `dT`, `NC`, `rK`, `iota`. -/
theorem seatSh_shape {p : Head.Par} {g g' : Shape} (hd : g.dT = g'.dT) (hn : g.NC = g'.NC)
    (hr : g.rK = g'.rK) (hi : g.iota = g'.iota) : seatSh p g = seatSh p g' := by
  unfold seatSh
  rw [hd, hn, hr, hi]

/-- The written place's shape: the four numbers `seatSh` reads. -/
theorem coreW_fields : ((Johnson.AtFull.Lots.K3.coreW 3 false).shape.map
    fun g => (g.dT, g.NC, g.rK, g.iota)) = some (27, 6, 4, #[1, 1, 1, 0, 0, 0]) := by
  decide +kernel

section
variable {Z : VerifierAndGoals.PublicFiles} {pp : Inst.Model.ScalesAndPolicy}
  {lay : Option ByteArray} {X : OnBytes.Model.Verify.Public}

/-- **Tie (i), as `seatSh` reads it**: in scope the head plan passes `seatSh` exactly where the
written plan `pStored` does. -/
theorem seatSh_par_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (hR : VerifierAndGoals.readFiles Z = .ok pp)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X) (g : Shape) :
    seatSh (Head.parOf X.hS (Head.Law.workOf X)) g = seatSh pStored g := by
  unfold seatSh
  rw [Meaning.HeadS.hS_in_scope hZ hR h]
  rfl

/-- The work bits in scope are the written plan's. -/
theorem work_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (hR : VerifierAndGoals.readFiles Z = .ok pp)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X) :
    Head.Law.workOf X =
      (OnBytes.Params.settingOf OnBytes.Road.K4.Trial.AttK7Owners.PW.frame).workOf .field
        .request := by
  unfold Head.Law.workOf
  rw [Meaning.HeadS.frame_in_scope hZ hR h]
  rfl

/-- **Tie (ii), as `seatSh` and `v` read it**: the shape of the lookup on segment 24's calls is
`X.HLy.fs`, with the written numbers. -/
theorem place_shape_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (hR : VerifierAndGoals.readFiles Z = .ok pp)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {p3 : VerifiableInference.Desc.First.Look.P} {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3) :
    h3 = X.HLy.fs ∧ h3.dT = 27 ∧ h3.NC = 6 ∧ h3.rK = 4 ∧ h3.iota = #[1, 1, 1, 0, 0, 0] := by
  obtain ⟨p3', e3, s3, -, -⟩ := Head.Law.InScope.calls_place hZ h
  rw [hp] at e3
  obtain rfl := Option.some.inj e3
  have eh : h3 = X.HLy.fs := Option.some.inj (hs.symm.trans s3)
  subst eh
  have F := Head.Law.InScope.fs_in_scope hZ hR h
  exact ⟨rfl, F.dT, F.NC, F.rK, ProofFile.Honest.K6.iota_in_scope hZ hR h⟩

/-- **`fromK3Lay6_of_decide.hcensus` in scope**, at `p = parOf X.hS (workOf X)` and the place's
shape, from the census `seatCensus_shape`. -/
theorem hcensus_in_scope (hZ : VerifierAndGoals.InScope Z = true)
    (hR : VerifierAndGoals.readFiles Z = .ok pp)
    (h : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {p3 : VerifiableInference.Desc.First.Look.P} {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3) :
    seatSh (Head.parOf X.hS (Head.Law.workOf X)) h3 = true ∧ 0 < h3.v := by
  obtain ⟨-, d3, n3, r3, i3⟩ := place_shape_in_scope hZ hR h hp hs
  obtain ⟨g, hg, hseat, -⟩ := seatCensus_shape
  have hf := coreW_fields
  rw [hg] at hf
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨dg, ng, rg, ig⟩ := hf
  refine ⟨?_, ?_⟩
  · rw [seatSh_par_in_scope hZ hR h,
      seatSh_shape (g' := g) (by rw [d3, dg]) (by rw [n3, ng]) (by rw [r3, rg]) (by rw [i3, ig])]
    exact hseat
  · unfold OnBytes.Model.Forest.Shape.v
    rw [d3, r3]
    decide

end

end FlashVerify.Lane.Lookup.K3SeatTie

#print axioms FlashVerify.Lane.Lookup.K3SeatTie.hcensus_in_scope
#print axioms FlashVerify.Lane.Lookup.K3SeatTie.work_in_scope
