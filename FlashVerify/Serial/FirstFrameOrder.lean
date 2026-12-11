import FlashVerify.Serial.FirstShapeReach
import FlashVerify.Serial.ValueLaw
import Johnson.AtFull.Shape.CarriedRowsOrder
import Johnson.IMR.SeatKeeps

/-!
# `OrderAll`'s frame-copy paths at every state reached in the first chain's FRONT

Front 4.4 (Lead 5 rulings 199/200). `OrderAll s` (`Serial/ValueLaw.lean`) asks `OrderForm` of the
form at every one of `formAt`'s 16 paths (`Serial/Erase.lean`). This file covers the **12 frame-copy
paths** only: `rowsC cp` and `rowsKept cp k` for the four copies `walk`, `link`, `headFr`, `finFr`.

* `FrameOrd s`: `OrderForm` at those 12 paths.
* `frameAt_mem`: every copy `frameAt` returns is a member of upstream's `framesIn`
  (`Johnson/Goal/Meaning/RecAll.lean`), so `frameOrd_of_eachF : EachF OrdF s → FrameOrd s`, with
  `OrdF f = CarrOrd f.rows` (`Johnson/AtFull/Shape/CarriedRowsOrder.lean`).
* `reach_of_fitsP`: a property kept by every block's `Fits` holds along `Reach`.
* **`reach_frameOrd`**: at `onlineDescription … = .ok F` with `F.planOk`, `FrameOrd` at every state
  reached by the wrapped (`below`) blocks within the front, same shape as `reach_stOk`.

**How.** Upstream's `seatKeeps_carr : SeatKeeps CarrStays` and `seatBack_carr : SeatBack CarrStays`
(general, no head premise), through `Meaning.K2.descPure_flat` (`Johnson/IMR/SeatKeeps.lean`):
every block of `c.blocksInOrder` that passes its plan test is `Decides CarrStays`. `seatBack_carr`
IS used: `descPure_flat` asks it (the flat list includes the blocks behind the last link). So the
proof holds at every `k`; the bound `k ≤ (frontOf c).length` in the statement is kept only to match
`reach_stOk`'s shape and is not used. Start: `start_ord` (premise: the public part alone).

**Out of scope (named):**
* the statement rows (`sample`, `open`): Prox's `first_chain_storeOrder`, not used or imported here;
* the finish row (`finRowC`, `finRowKept`: `.fin a ↦ a.row`, not a frame copy): not covered.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes
open VerifiableInference.Desc (Block Chain FileDescription)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.Keeps (Fits steps_of_fits)
open VerifiableInference.Desc.Sound (below)
open Meaning.K2 (frontOf)
open Johnson.Desc.First.Walk.Tied (Reach)

/-- **`OrderForm` at the 12 frame-copy paths.** -/
def FrameOrd (s : S) : Prop :=
  (∀ (cp : Copy) (c : Form), formAt s (.rowsC cp) = some c → OnBytes.Slice.ProxRun.OrderForm c) ∧
    ∀ (cp : Copy) (k : Nat) (c : Form), formAt s (.rowsKept cp k) = some c →
      OnBytes.Slice.ProxRun.OrderForm c

/-- Every frame copy that `frameAt` returns is among upstream's `framesIn`. -/
theorem frameAt_mem {s : S} {cp : Copy} {f : ReqFrame} (h : frameAt s cp = some f) :
    f ∈ Meaning.K2.framesIn s := by
  unfold frameAt at h
  unfold Meaning.K2.framesIn
  cases cp <;> cases hh : s.here <;> simp_all

/-- **The frame-copy paths from upstream's carried-rows order at every copy.** -/
theorem frameOrd_of_eachF {s : S} (h : Meaning.K2.EachF Johnson.AtFull.Shape.OrdF s) :
    FrameOrd s := by
  refine ⟨fun cp c hc => ?_, fun cp k c hc => ?_⟩
  · simp only [formAt] at hc
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 hc
    exact (h f (frameAt_mem hf)).1
  · simp only [formAt] at hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨f, hf, hk⟩ := Option.bind_eq_some_iff.1 hx
    exact (h f (frameAt_mem hf)).2 x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))

/-- **A property that every block's `Fits` keeps holds at every reached state.** -/
theorem reach_of_fitsP {Pp Cl : Type} {P : S → Prop} {ft : ℕ} {bs : List (Block S Cl)}
    {start : Pp → S} (h0 : ∀ z, P (start z))
    (hb : ∀ b ∈ bs, b.planOk = true → Fits (fun s t : S => P s → P t) b)
    (hp : ∀ b ∈ bs, b.planOk = true) {k : ℕ} {a : Pp × S} (h : Reach ft bs start k a) : P a.2 := by
  induction h with
  | zero z => exact h0 z
  | @succ k z s s' b _ hk hy ih =>
    obtain ⟨R, c, _, hs⟩ := hy
    have hm := List.mem_of_getElem? hk
    have w : P s → P s' := steps_of_fits (hb b hm (hp b hm)) (hp b hm) ft s R c s' _ hs
    exact w ih

/-- **`OrderForm` at the 12 frame-copy paths at every state reached in the first chain's FRONT.** -/
theorem reach_frameOrd {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {F : FileDescription ProofFile.Inst}
    (h : ProofFile.onlineDescription o pol lay KL = .ok F) (hpl : F.planOk = true) :
    ∃ (Z : ProofFile.Pub) (c : Chain S ProofFile.Cl) (A : ProofFile.SharedSeat)
      (B : ProofFile.SecondSeat),
      ProofFile.pureRoad.pub o pol lay KL = .ok Z ∧
      F = ProofFile.fileDescBy o ProofFile.pureRoad.links Z A B (fun s => s) (ProofFile.startS Z) c ∧
      (frontOf c).length = 14 * (ProofFile.subsOf Z).length + 3 ∧
      ∀ k : ℕ, k ≤ (frontOf c).length → ∀ (ft : ℕ) (z : ProofFile.InstPub) (s : S),
        Reach ft (c.blocksInOrder.map below) (ProofFile.startS Z) k (z, s) → FrameOrd s := by
  obtain ⟨Z, A, B, c, hZ, hE, hdec⟩ :=
    Meaning.K2.descPure_flat Johnson.AtFull.Shape.seatKeeps_carr Johnson.AtFull.Shape.seatBack_carr
      (fun _ _ => trivial) h
  have hfits : ∀ b ∈ c.blocksInOrder, b.planOk = true →
      Fits (fun s t : S => Meaning.K2.EachF Johnson.AtFull.Shape.OrdF s →
        Meaning.K2.EachF Johnson.AtFull.Shape.OrdF t) b :=
    fun b hb hpb => VerifiableInference.Desc.Keeps.fits_of_decides (hdec b hb hpb)
  have hpl' := hpl
  rw [hE] at hpl'
  have hp : ∀ b ∈ c.blocksInOrder, b.planOk = true :=
    (VerifiableInference.Desc.Keeps.planOk_blocks _ hpl').1
  obtain ⟨Z', c', A', B', hZ', hE', -, hlen, -⟩ :=
    VerifiableInference.Desc.First.K2.keepsBoth_front h hpl
  have eZ := pub_eq hZ' hZ
  subst eZ
  have ec := chain_eq_of_fileDescBy (hE'.symm.trans hE)
  subst ec
  refine ⟨_, _, A, B, hZ, hE, hlen, fun k _ ft z s hr => ?_⟩
  exact frameOrd_of_eachF
    (reach_of_fitsP (P := Meaning.K2.EachF Johnson.AtFull.Shape.OrdF)
      (fun z => Johnson.AtFull.Shape.start_ord hZ z) hfits hp
      (Johnson.Desc.First.Walk.Tied.reach_raw hr))

end FlashVerify.Serial.FirstShapeOk
