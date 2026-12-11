import FlashVerify.Serial.FirstShapeSeat
import Johnson.Top.H0.K2Hands.BothFrontS
import Johnson.Top.H0.K2Hands.SampleReach
import Johnson.Top.H0.Walk.Reach

/-!
# The first chain's `ShapeOk` at every reached state of the FRONT

Front 4.4, per-block preservation; plan in `docs/lane-notes/firstrelw-inst.md`. Puts together
`FirstShapeSeat.lean`'s open-row part (`descPure_RO`: every block of the first chain fits `RO`) and
upstream's sample-row part (`keepsBoth_front`: every block of the first `k ≤ (frontOf c).length`
keeps `RowsInv QGoodS` on drawn-canonical rounds), at ONE chain (`chain_eq_of_fileDescBy`).

* `reach_stOkOpen`: along `Reach` over a list whose blocks all fit `RO` (pattern of
  `Meaning.K2.reach_tidyL`).
* `pub_eq`, `chain_eq_of_fileDescBy`: the public part and the chain are determined.
* `sampleGoodS_of_empty`, `sampleGoodS_startS`: the sample invariant at the first state.
* **`reach_stOk`**: at `onlineDescription … = .ok F` with `F.planOk`, every state reached by the
  wrapped (`below`) blocks of the first chain within its front has `StOk`.

**Scope.** The FRONT only (`k ≤ (frontOf c).length`): the sample part beyond it (K12/K13 behind the
last link) is not covered by `keepsBoth_front`. The open part holds over the whole flat list. The
`below` wrapping is what supplies drawn-canonical rounds (`keepsD_below`) and fitting rounds
(`reach_raw` back to the raw blocks, whose steps fit their rounds).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes
open VerifiableInference.Desc (Block Chain FileDescription)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.Keeps (Fits steps_of_fits)
open VerifiableInference.Desc.Sound (below)
open Meaning.K2 (ByS frontOf)
open Johnson.Desc.First.Walk.Tied (Reach)

/-- **`StOkOpen` at every reached state**, where every block of the list fits `RO`. -/
theorem reach_stOkOpen {Pp Cl : Type} {ft : ℕ} {bs : List (Block S Cl)} {start : Pp → S}
    (h0 : ∀ z, StOkOpen (start z).st)
    (hb : ∀ b ∈ bs, b.planOk = true → Fits (ByS RO) b) (hp : ∀ b ∈ bs, b.planOk = true)
    {k : ℕ} {a : Pp × S} (h : Reach ft bs start k a) : StOkOpen a.2.st := by
  induction h with
  | zero z => exact h0 z
  | @succ k z s s' b _ hk hy ih =>
    obtain ⟨R, c, _, hs⟩ := hy
    have hm := List.mem_of_getElem? hk
    have w : RO s.st s'.st := steps_of_fits (hb b hm (hp b hm)) (hp b hm) ft s R c s' _ hs
    exact w ih

/-- The public part of the plain road is determined. -/
theorem pub_eq {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {Z Z' : ProofFile.Pub} (h1 : ProofFile.pureRoad.pub o pol lay KL = .ok Z)
    (h2 : ProofFile.pureRoad.pub o pol lay KL = .ok Z') : Z = Z' :=
  Except.ok.inj (h1.symm.trans h2)

/-- The first chain of a description that `fileDescBy` makes is the chain handed to it (the
pattern of upstream's `first_inj`, `Johnson/Loose/H2K12/TieAt354.lean`). -/
theorem chain_eq_of_fileDescBy {o o' : ProofFile.SecondHashFunctionArgument}
    {mk mk' : ProofFile.LinksBy} {Z Z' : ProofFile.Pub}
    {A A' : ProofFile.SharedSeat} {B B' : ProofFile.SecondSeat}
    {g g' : S → S} {s s' : ProofFile.InstPub → S} {c c' : Chain S ProofFile.Cl}
    (h : ProofFile.fileDescBy o mk Z A B g s c = ProofFile.fileDescBy o' mk' Z' A' B' g' s' c') :
    c = c' :=
  eq_of_heq (congr_arg_heq FileDescription.first h)

/-- A statement with no message satisfies the sample invariant. -/
theorem sampleGoodS_of_empty {st : Statement} (ho : st.oracles = #[]) :
    VerifiableInference.Desc.First.K2.SampleGoodS st := by
  intro o x hx _
  rw [ho] at hx
  simp at hx

/-- **The sample invariant at the first chain's first state** (the public part's first state with
the request laid, or the blank state). -/
theorem sampleGoodS_startS {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {Z : ProofFile.Pub} (h : ProofFile.pureRoad.pub o pol lay KL = .ok Z) (p : ProofFile.InstPub) :
    VerifiableInference.Desc.First.K2.SampleGoodS (ProofFile.startS Z p).st := by
  unfold ProofFile.startS
  dsimp only
  split
  · rw [Meaning.K2.s0_firstT h]
    exact sampleGoodS_of_empty rfl
  · exact sampleGoodS_of_empty rfl

/-- **`StOk` at every state reached in the first chain's FRONT.** -/
theorem reach_stOk {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {F : FileDescription ProofFile.Inst}
    (h : ProofFile.onlineDescription o pol lay KL = .ok F) (hpl : F.planOk = true) :
    ∃ (Z : ProofFile.Pub) (c : Chain S ProofFile.Cl) (A : ProofFile.SharedSeat)
      (B : ProofFile.SecondSeat),
      ProofFile.pureRoad.pub o pol lay KL = .ok Z ∧
      F = ProofFile.fileDescBy o ProofFile.pureRoad.links Z A B (fun s => s) (ProofFile.startS Z) c ∧
      (frontOf c).length = 14 * (ProofFile.subsOf Z).length + 3 ∧
      ∀ k : ℕ, k ≤ (frontOf c).length → ∀ (ft : ℕ) (z : ProofFile.InstPub) (s : S),
        Reach ft (c.blocksInOrder.map below) (ProofFile.startS Z) k (z, s) → StOk s.st := by
  obtain ⟨Z, A, B, c, hZ, hE, hfits⟩ := descPure_RO h
  obtain ⟨Z', c', A', B', hZ', hE', -, hlen, hall⟩ :=
    VerifiableInference.Desc.First.K2.keepsBoth_front h hpl
  have eZ := pub_eq hZ' hZ
  subst eZ
  have ec := chain_eq_of_fileDescBy (hE'.symm.trans hE)
  subst ec
  rw [hE] at hpl
  have hp := (VerifiableInference.Desc.Keeps.planOk_blocks _ hpl).1
  refine ⟨_, _, A, B, hZ, hE, hlen, fun k hk ft z s hr => ?_⟩
  have hopen : StOkOpen s.st :=
    reach_stOkOpen (fun z => ((stOk_iff _).1 (stOk_startS hZ z)).1) hfits (fun b hb => hp b hb)
      (Johnson.Desc.First.Walk.Tied.reach_raw hr)
  have hsamp : StOkSample s.st :=
    stOkSample_of_rowsInv ((VerifiableInference.Desc.First.K2.sampleGoodS_iff _).1
      (VerifiableInference.Desc.First.K2.goodS_of_reach (hall k hk).good
        (sampleGoodS_startS hZ z) hr))
  exact (stOk_iff _).2 ⟨hopen, hsamp⟩

end FlashVerify.Serial.FirstShapeOk
