import FlashVerify.Lane.Lookup.K3LaySeat
import Johnson.AtFull.Shape.AtX
import Johnson.AtFull.Desc.Lots.K3Written

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay seat census (class (c)): `seatSh p h₀ = true ∧ 0 < h₀.v`

At the written head plan `pStored = parOf (headShape PW yFull) work` (the stored files' head
shape and work bits) and the head calls place's written shape `(coreW 3 false).shape`
(`Johnson.AtFull.Lots.K3`, segment 24 has sort 3). By `decide +kernel`, as `K3ForK4.vPos_8`.

Limit: this is the census on the written values. That `placeAt X 24 false` of the stored public
record has this shape, and that `X.hS`, `workOf X` are these, is a separate (c) link.
-/

namespace FlashVerify.Lane.Lookup.K3SeatCensus

open FlashVerify.Lane.Lookup.K3LaySeat (seatSh)
open VerifiableInference.Desc.Kinds

/-- The stored files' head plan: `parOf` at the head shape and the work bits. -/
def pStored : Head.Par :=
  Head.parOf (OnBytes.Model.Verify.headShape OnBytes.Road.K4.Trial.AttK7Owners.PW
    OnBytes.Road.K4.Trial.Values.yFull)
    ((OnBytes.Params.settingOf OnBytes.Road.K4.Trial.AttK7Owners.PW.frame).workOf .field .request)

/-- The census test: the head calls place has a shape that passes `seatSh` with a key coordinate. -/
def seatCensus : Bool :=
  match (Johnson.AtFull.Lots.K3.coreW 3 false).shape with
  | some h => seatSh pStored h && decide (0 < h.v)
  | none => false

theorem seatCensus_ok : seatCensus = true := by decide +kernel

/-- The census in the shape `K3LayOwes`' `hcensus` reads it. -/
theorem seatCensus_shape :
    ∃ h, (Johnson.AtFull.Lots.K3.coreW 3 false).shape = some h ∧
      seatSh pStored h = true ∧ 0 < h.v := by
  have hk := seatCensus_ok
  unfold seatCensus at hk
  split at hk
  · rename_i h hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨h, hs, hk.1, hk.2⟩
  · exact absurd hk (by simp)

end FlashVerify.Lane.Lookup.K3SeatCensus

#print axioms FlashVerify.Lane.Lookup.K3SeatCensus.seatCensus_shape
