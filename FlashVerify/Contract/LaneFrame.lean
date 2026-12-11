import FlashVerify.Contract.LaneBnd
import FlashVerify.Contract.LaneDutyK3
import FlashVerify.Compose.StateBytes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The generic frame wrapper, contract side (Layers; 4.7 review task 7)

A lane proves its chunks on its **local** sequence `L` (state `L.σ`). In the whole run `Q` its state
is one part of a bigger state; the rest (the **frame**, `ℓ.Fr` of the lane's `Lens`) must ride
through the lane's chunks unchanged, behind one blob handle.

The wrapper works on the product sequence `withFrame L Fr` (state `L.σ × Fr`, the step acts on the
first part and keeps the frame). A wrapped chunk's cut cells are `FrameCells`: the **inner digest**
(the lane's own cut digest of its cells) and the **frame handle** (`BlobFor.handle` of the frame's
canonical bytes); the outer cut digest is the cut hash of these 64 cells (`frameSb`, canonical bytes).
So any lane chunk is wrapped without touching its own entry/exit hashing: the wrapper's entry and exit
add one 64-cell cut digest each (`Pilot/ChunkVmFrame.lean`), its step rows copy the handle cells.

1. `withFrame`, `withFrame_segment` (a framed segment is a local segment, frame fixed).
2. `FrameCells`, `frameRel` (the wrapped cut relation; `unique` from the inner cut hash, the inner
   relation and the handle hash), `frameSb`; `FrC`/`frameRC` (the wrapped carried cells and their
   relation: the lane's carried cells plus the handle cells).
3. `shiftCuts` (the local cut schedule shifted by one empty first chunk, where a lane builds its
   inner kind) and `frameCuts`: the local cut schedule shifted by one empty first chunk, so every wrapped chunk has
   index `i.succ ≠ 0` and owes no start clause (only the run's front proves one).
-/

namespace FlashVerify.Contract.Join

open FlashVerify.Contract
open Air.Flat

/-! ## 1. A local sequence with a frame riding along -/

/-- **The local sequence with a frame**: state `L.σ × Fr`; step `k` is `L`'s on the first part,
the frame kept. -/
def withFrame (L : SeqSpec) (Fr : Type) : SeqSpec where
  σ := L.σ × Fr
  ω := L.ω
  step k s w := (L.step k s.1 w).map fun t => (t, s.2)
  len := L.len
  inh := L.inh

theorem withFrame_runFrom (L : SeqSpec) (Fr : Type) (ws : ∀ j, L.ω j) :
    ∀ (k n : ℕ) (t : L.σ) (f : Fr),
      (withFrame L Fr).runFrom ws k n (t, f) = (L.runFrom ws k n t).map fun t' => (t', f)
  | _, 0, _, _ => rfl
  | k, n + 1, t, f => by
    show ((L.step k t (ws k)).map fun t => (t, f)).bind ((withFrame L Fr).runFrom ws (k + 1) n) =
      ((L.step k t (ws k)).bind (L.runFrom ws (k + 1) n)).map fun t' => (t', f)
    cases L.step k t (ws k) with
    | none => rfl
    | some u => exact withFrame_runFrom L Fr ws (k + 1) n u f

/-- **A framed segment is a local segment with the frame fixed.** -/
theorem withFrame_segment {L : SeqSpec} {Fr : Type} {a b : ℕ} {t t' : L.σ} {f f' : Fr} :
    (withFrame L Fr).Segment a b (t, f) (t', f') ↔ L.Segment a b t t' ∧ f' = f := by
  constructor
  · rintro ⟨ws, h⟩
    rw [withFrame_runFrom] at h
    cases hr : L.runFrom ws a (b - a) t with
    | none => rw [hr] at h; cases h
    | some u =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨ws, hr⟩, rfl⟩
  · rintro ⟨⟨ws, h⟩, rfl⟩
    exact ⟨ws, by rw [withFrame_runFrom, h]; rfl⟩

/-! ## 2. The wrapped cut cells and carried cells -/

/-- **A wrapped chunk's cut cells**: the lane's own cut digest and the frame handle. -/
structure FrameCells (F : Type) where
  inner : Digest32 F
  handle : Digest32 F
deriving ProvableStruct

/-- `FrameCells` as a cell layout (for the canonical cut bytes). -/
def frameSR : StateRel Unit := ⟨FrameCells, fun _ => ()⟩

/-- **The wrapped cut bytes**: the canonical ones (8 little-endian bytes per cell). -/
def frameSb : StateBytes FrameCells (8 * ProvableType.size FrameCells) :=
  (Compose.stateBytesFor frameSR).toStateBytes

theorem frameSb_enc (c : FrameCells (F P)) : frameSb.enc c = Ledger.stateBytesCanon frameSR c := rfl

variable {L : SeqSpec} {Fr : Type}

/-- **The wrapped cut relation**: the inner digest is the lane's cut digest of cells standing for
the lane's part, the handle is the frame's. -/
def frameRel (R : StateRelR L.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) (bf : Ledger.BlobFor Fr) :
    StateRelR (withFrame L Fr).σ where
  Cells := FrameCells
  Rel c s := (∃ y, digestOf c.inner = stateHash (sb.enc y) ∧ R.Rel y s.1) ∧
    digestOf c.handle = bf.handle stateHashI s.2
  unique c s s' h h' := by
    obtain ⟨⟨y, hy, hr⟩, hh⟩ := h
    obtain ⟨⟨y', hy', hr'⟩, hh'⟩ := h'
    rcases eq_or_collision sb (hy.symm.trans hy') with rfl | hc
    · rcases R.unique y s.1 s'.1 hr hr' with he | hc
      · rcases bf.eq_or_hashCollision (hh.symm.trans hh') with hf | hc
        · exact Or.inl (Prod.ext he hf)
        · exact Or.inr hc
      · exact Or.inr hc
    · exact Or.inr hc

/-- **The wrapped carried cells**: the lane's carried cells and the frame handle cells. -/
structure FrC (C : TypeMap) (F : Type) where
  x : C F
  h : Digest32 F
deriving ProvableStruct

/-- The wrapped carried cells stand for a framed state: the lane's cells for its part, the handle
cells for the frame. -/
def frameRC {C : TypeMap} (RC : C (F P) → L.σ → Prop) (bf : Ledger.BlobFor Fr)
    (x : FrC C (F P)) (s : (withFrame L Fr).σ) : Prop :=
  RC x.x s.1 ∧ digestOf x.h = bf.handle stateHashI s.2

/-! ## 3. The shifted cut schedule -/

/-- **The shifted local cut schedule**: an empty chunk `0` (positions `0 … 0`), then the local cuts
(`pos (j + 1) = cuts.pos j`). A lane builds its inner kind at chunk `i.succ` of it, so the inner ends
owe no start clause. -/
def shiftCuts {N : ℕ} (cuts : Cuts L N) : Cuts L (N + 1) where
  pos j := match j with
    | 0 => 0
    | j + 1 => cuts.pos j
  zero := rfl
  last := cuts.last
  mono i hi := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact cuts.mono i (by omega)

theorem shiftCuts_succ {N : ℕ} (cuts : Cuts L N) (j : ℕ) :
    (shiftCuts cuts).pos (j + 1) = cuts.pos j := rfl

/-- **The framed cut schedule**: an empty chunk `0` (positions `0 … 0`), then the local cuts, so local
chunk `i` is wrapped chunk `i.succ` (no start clause owed). Same positions as `shiftCuts cuts`. -/
def frameCuts {N : ℕ} (cuts : Cuts L N) : Cuts (withFrame L Fr) (N + 1) where
  pos := (shiftCuts cuts).pos
  zero := (shiftCuts cuts).zero
  last := (shiftCuts cuts).last
  mono := (shiftCuts cuts).mono

theorem frameCuts_succ {N : ℕ} (cuts : Cuts L N) (j : ℕ) :
    (frameCuts (Fr := Fr) cuts).pos (j + 1) = cuts.pos j := rfl

end FlashVerify.Contract.Join
