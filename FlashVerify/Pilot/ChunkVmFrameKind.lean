import FlashVerify.Pilot.ChunkVmFrame
import FlashVerify.Pilot.ChunkVmFrameEnds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The frame wrapper on a whole multi-shape kind (Layers, frame-wrapper item 6, assembly)

A lane's multi-shape kind `K : MKind … R cuts sb Start Finish i C RC ρ n name m q` whose ends are
progress-form (`Ends.prog`, bundled as `ProgEnds`) is wrapped for the framed sequence
`Join.withFrame Q Fr` (`Contract/LaneFrame.lean`):
* `ProgEnds`, `ProgEnds.toEnds`: the arguments of `Ends.prog`, and the ends they build.
* `ProgEnds.frame`: the framed entry and exit (`frameEntry`/`frameExit`, `Pilot/ChunkVmFrameEnds.lean`)
  around the inner ones, at wrapped chunk `i.succ` of `Join.frameCuts cuts`.
* `MKind.frame`: steps `frameStep`, step duties by `posDuty_frame`, plan check and offset unchanged,
  ends framed.
* `MKind.frame_soundness`: `MKind.soundness` at the framed kind, i.e. soundness for
  `ChunkSpecR (frameRel R sb bf) (frameCuts cuts) frameSb StartW (FinishW R sb Finish) i.succ`, the
  `hsound` shape `Join.Duty.ofFramed` (`Contract/LaneFrameLift.lean`) consumes.
-/

namespace FlashVerify.Pilot.ChunkVmM

open FlashVerify.Contract
open FlashVerify.Contract.Join
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmFrame
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **Progress-form ends, bundled**: the arguments of `Ends.prog`. -/
structure ProgEnds (nP nO : ℕ) {Q : SeqSpec} (R : StateRelR Q.σ) {N Lb : ℕ} (cuts : Cuts Q N)
    (sb : StateBytes R.Cells Lb) (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)
    (C : TypeMap) [ProvableType C] (RC : C (F P) → Q.σ → Prop) (ρ : ℕ → ℕ) (n : ℕ) (name : String) where
  hP : n + 2 < P
  h0 : ρ 0 = cuts.pos i.val
  hn : ρ n = cuts.pos (i.val + 1)
  HE : TypeMap
  HX : TypeMap
  [iHE : ProvableType HE]
  [iHX : ProvableType HX]
  entry : GeneralFormalCircuit (F P) HE (EOut C)
  exit : GeneralFormalCircuit (F P) (XH C HX) Digest32
  entryA : ∀ a d, entry.Assumptions a d
  entryS : ∀ a o d, entry.Spec a o d →
    EntryOK R sb Start i RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x
  entryN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  exitA : ∀ a d, exit.Assumptions a d
  exitS : ∀ a o d, exit.Spec a o d →
    ExitOK R sb Finish i RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o
  exitN : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
    ia.channel.name ≠ name
  entryHint : Var (Msg C) (F P) → HE (Cell (F P))
  exitHint : Var (Msg C) (F P) → HX (Cell (F P))
  entryPad : EnIn HE (F P)
  exitPad : ExIn C HX (F P)

attribute [instance] ProgEnds.iHE ProgEnds.iHX

section Frame

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N Lb : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells Lb} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {ρ : ℕ → ℕ} {n : ℕ} {name : String}
  {m q : ℕ}

/-- The ends `Ends.prog` builds from bundled arguments. -/
def ProgEnds.toEnds (E : ProgEnds nP nO R cuts sb Start Finish i C RC ρ n name) :
    Ends nP nO R cuts sb Start Finish i C RC ρ n name :=
  Ends.prog E.hP E.h0 E.hn E.entry E.exit E.entryA E.entryS E.entryN E.exitA E.exitS E.exitN
    E.entryHint E.exitHint E.entryPad E.exitPad

/-- **The framed progress-form ends** at wrapped chunk `i.succ` of `frameCuts cuts`, from inner
ends at chunk `i.succ` of `shiftCuts cuts` (same positions; no inner start clause): the inner entry
and exit wrapped by `frameEntry`/`frameExit` (one 64-cell cut digest each). `hG`: the cut-digest
gadget `frameG` uses no channel named `name`; `hintH`: the hint for the entry's handle cells (witness generation only). -/
def ProgEnds.frame {Fr : Type} (bf : Ledger.BlobFor Fr)
    (E : ProgEnds nP nO R (shiftCuts cuts) sb Start Finish i.succ C RC ρ n name)
    (hG : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++ frameG.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (hintH : Var (Msg (FrC C)) (F P) → Digest32 (Cell (F P))) :
    ProgEnds nP nO (frameRel R sb bf) (frameCuts (Fr := Fr) cuts) frameSb StartW
      (FinishW R sb Finish) i.succ (FrC C) (frameRC RC bf) ρ n name where
  hP := E.hP
  h0 := E.h0
  hn := E.hn
  HE := FrEH E.HE
  HX := E.HX
  entry := frameEntry E.entry
  exit := frameExit E.exit
  entryA := frameEntryA E.entry E.entryA
  entryS := frameEntryOK (R := R) (sb := sb) (bf := bf) (i := i) (Start := Start) (RC := RC)
    E.entry E.entryS
  entryN := frameEntryN E.entry name E.entryN hG
  exitA := frameExitA E.exit E.exitA
  exitS := frameExitOK (R := R) (sb := sb) (bf := bf) (i := i) (Finish := Finish) (RC := RC)
    E.exit E.exitS
  exitN := frameExitN E.exit name E.exitN hG
  entryHint mv := ⟨E.entryHint ⟨mv.k, mv.d, mv.x.x⟩, hintH mv⟩
  exitHint mv := E.exitHint ⟨mv.k, mv.d, mv.x.x⟩
  entryPad := ⟨E.entryPad.en, ⟨E.entryPad.h, Vector.replicate 32 0⟩⟩
  exitPad := ⟨E.exitPad.en, ⟨E.exitPad.x, Vector.replicate 32 0⟩, E.exitPad.h⟩

/-- **The framed multi-shape kind**: steps `frameStep` (duties by `posDuty_frame`), plan check,
offset, tags unchanged, ends `E.frame`. `hE`: the kind's ends are the progress-form ends `E`. -/
def MKind.frame {Fr : Type} (bf : Ledger.BlobFor Fr)
    (K : MKind nP nO R (shiftCuts cuts) sb Start Finish i.succ C RC ρ n name m q)
    (E : ProgEnds nP nO R (shiftCuts cuts) sb Start Finish i.succ C RC ρ n name)
    (hE : K.ends = E.toEnds)
    (hG : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++ frameG.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (hintH : Var (Msg (FrC C)) (F P) → Digest32 (Cell (F P))) :
    MKind nP nO (frameRel R sb bf) (frameCuts (Fr := Fr) cuts) frameSb StartW
      (FinishW R sb Finish) i.succ (FrC C) (frameRC RC bf) ρ n name m q where
  ends := (E.frame bf hG hintH).toEnds
  mono := K.mono
  check := K.check
  off := K.off
  hP := K.hP
  hpos := K.hpos
  H := K.H
  iH := K.iH
  tag := K.tag
  hnames := by
    have h := K.hnames
    rw [hE] at h
    exact h
  step s := frameStep (K.step s)
  stepA s := frameStep_assumptions (K.stepA s)
  stepS s := posDuty_frame bf (K.stepS s)
  stepN s := frameStep_N (K.step s) name (K.stepN s)
  checkN := K.checkN
  stepHint s := frameHint (K.stepHint s)
  stepPad s := framePad (K.stepPad s)

/-- **Ensemble soundness of the framed kind**: `MKind.soundness` at `K.frame`, for the wrapped chunk
`i.succ` of `frameCuts cuts` (the `hsound` shape of `Join.Duty.ofFramed`). -/
theorem MKind.frame_soundness {Fr : Type} (bf : Ledger.BlobFor Fr)
    (K : MKind nP nO R (shiftCuts cuts) sb Start Finish i.succ C RC ρ n name m q)
    (E : ProgEnds nP nO R (shiftCuts cuts) sb Start Finish i.succ C RC ρ n name)
    (hE : K.ends = E.toEnds)
    (hG : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++ frameG.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (hintH : Var (Msg (FrC C)) (F P) → Digest32 (Cell (F P)))
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (K.frame bf E hE hG hintH).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (frameRel R sb bf) (frameCuts (Fr := Fr) cuts) frameSb StartW
        (FinishW R sb Finish) i.succ) :=
  (K.frame bf E hE hG hintH).soundness ens hv hA

end Frame

end FlashVerify.Pilot.ChunkVmM
