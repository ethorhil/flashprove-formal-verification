import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Contract.LaneFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The frame wrapper's entry and exit circuits (Layers, frame-wrapper item 6)

A lane's entry and exit circuits (black boxes, any `Ends`) are wrapped for the framed sequence
`Join.withFrame L Fr` (`Contract/LaneFrame.lean`): the wrapped cut cells are `Join.FrameCells`
(the lane's own cut digest, the frame handle) and the outer cut digest is the 64-cell cut digest
`frameG` (BLAKE2b) of them.
* `frameEntry`: inner entry → `(di, x0)`; hint handle `h`; output `(frameG (di, h), (x0, h))`.
* `frameExit`: inner exit on the lane's carried cells → `dO`; output `frameG (dO, h)`.
* `frameEntryOK`/`frameExitOK`: the inner `EntryOK`/`ExitOK` duties at chunk `i.succ` (of
  `Join.shiftCuts`; local chunk `i`) give the
  wrapped duties at wrapped chunk `i.succ` (`Join.frameCuts`), with `StartW := True` and
  `FinishW pub c := ∃ y, digestOf c.inner = stateHash (sb.enc y) ∧ Finish pub y`.
* `frameEntryN`/`frameExitN` (channel names), `frameEntryA`/`frameExitA` (assumptions).
-/

namespace FlashVerify.Pilot.ChunkVmFrame

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVm
open Air.Flat

/-- **The 64-cell cut-digest gadget** on the wrapped cut cells. -/
instance frameCells_neZero : NeZero (ProvableType.size Join.FrameCells) := ⟨by decide⟩

def frameG : CutDigest.Gadget stateHashI Join.FrameCells :=
  CutDigest.blake2b Join.FrameCells (by decide) (by decide)

/-- The gadget's digest is the cut hash of the canonical wrapped bytes. -/
theorem frameG_digest (c : Join.FrameCells (F P)) (d : Digest32 (F P)) (data : ProverData (F P))
    (h : frameG.circuit.Spec c d data) : digestOf d = stateHash (Join.frameSb.enc c) := by
  rw [frameG.sound _ _ _ h, Join.frameSb_enc]
  rfl

/-! ## Entry -/

/-- The wrapped entry's hint: the inner entry's hint and the frame handle. -/
structure FrEH (HE : TypeMap) (F : Type) where
  e : HE F
  h : Digest32 F
deriving ProvableStruct

variable {C : TypeMap} [ProvableType C] {HE : TypeMap} [ProvableType HE]

def frameEntryMain (entry : GeneralFormalCircuit (F P) HE (EOut C)) (a : Var (FrEH HE) (F P)) :
    Circuit (F P) (Var (EOut (Join.FrC C)) (F P)) := do
  let o ← entry a.e
  let d ← frameG.circuit ⟨o.d, a.h⟩
  return ⟨d, ⟨o.x, a.h⟩⟩

instance frameEntryElaborated (entry : GeneralFormalCircuit (F P) HE (EOut C)) :
    ElaboratedCircuit (F P) (FrEH HE) (EOut (Join.FrC C)) (frameEntryMain entry) := by
  elaborate_circuit

/-- **The wrapped entry.** -/
def frameEntry (entry : GeneralFormalCircuit (F P) HE (EOut C)) :
    GeneralFormalCircuit (F P) (FrEH HE) (EOut (Join.FrC C)) where
  main := frameEntryMain entry
  elaborated := frameEntryElaborated entry
  Assumptions a data := entry.Assumptions a.e data
  Spec a o data := ∃ od, entry.Spec a.e ⟨od, o.x.x⟩ data ∧
    frameG.circuit.Spec ⟨od, a.h⟩ o.d data ∧ o.x.h = a.h
  ProverAssumptions a data hint := entry.ProverAssumptions a.e data hint
  channelsWithRequirements := entry.channelsWithRequirements ++ frameG.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [frameEntryMain]
    obtain ⟨hE, hG⟩ := h_holds
    have hx : ProvableStruct.eval env (entry.output input_var_e i₀) =
        ⟨Vector.map (Expression.eval env) (entry.output input_var_e i₀).d,
          eval env (entry.output input_var_e i₀).x⟩ := eval_eout env _ _
    have he := hE h_assumptions
    rw [hx] at he
    refine ⟨⟨Vector.map (Expression.eval env) (entry.output input_var_e i₀).d, ?_,
      hG (frameG.assume _ _)⟩, Or.inr h_assumptions, Or.inr (frameG.assume _ _)⟩
    convert he using 2
  completeness := by
    circuit_proof_start [frameEntryMain]
    exact ⟨h_assumptions, trivial⟩

/-! ## Exit -/

variable {HX : TypeMap} [ProvableType HX]

def frameExitMain (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)
    (a : Var (XH (Join.FrC C) HX) (F P)) : Circuit (F P) (Var Digest32 (F P)) := do
  let dO ← exit ⟨a.x.x, a.h⟩
  frameG.circuit ⟨dO, a.x.h⟩

instance frameExitElaborated (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32) :
    ElaboratedCircuit (F P) (XH (Join.FrC C) HX) Digest32 (frameExitMain exit) := by
  elaborate_circuit

/-- **The wrapped exit.** -/
def frameExit (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32) :
    GeneralFormalCircuit (F P) (XH (Join.FrC C) HX) Digest32 where
  main := frameExitMain exit
  elaborated := frameExitElaborated exit
  Assumptions a data := exit.Assumptions ⟨a.x.x, a.h⟩ data
  Spec a d data := ∃ dO, exit.Spec ⟨a.x.x, a.h⟩ dO data ∧ frameG.circuit.Spec ⟨dO, a.x.h⟩ d data
  ProverAssumptions a data hint := exit.ProverAssumptions ⟨a.x.x, a.h⟩ data hint
  channelsWithRequirements := exit.channelsWithRequirements ++ frameG.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [frameExitMain]
    obtain ⟨hE, hG⟩ := h_holds
    exact ⟨⟨_, hE h_assumptions, hG (frameG.assume _ _)⟩, Or.inr h_assumptions,
      Or.inr (frameG.assume _ _)⟩
  completeness := by
    circuit_proof_start [frameExitMain]
    exact ⟨h_assumptions, trivial⟩

/-! ## The duties -/

section Duties

variable {L : SeqSpec} (R : StateRelR L.σ) {Lb : ℕ} (sb : StateBytes R.Cells Lb) {Fr : Type}
  (bf : Ledger.BlobFor Fr) {N : ℕ} (i : Fin N) {nP nO : ℕ}
  (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (RC : C (F P) → L.σ → Prop)

/-- The wrapped start clause: none (no wrapped chunk is chunk `0`). -/
def StartW : PubIn nP nO (F P) → Join.FrameCells (F P) → Prop := fun _ _ => True

/-- The wrapped finish clause: the inner digest stands for cells passing `Finish`. -/
def FinishW (pub : PubIn nP nO (F P)) (c : Join.FrameCells (F P)) : Prop :=
  ∃ y, digestOf c.inner = stateHash (sb.enc y) ∧ Finish pub y

/-- **The wrapped entry's duty** at wrapped chunk `i.succ`, from the inner entry's at chunk `i.succ` of
`Join.shiftCuts` (no start clause there). -/
theorem frameEntryOK (entry : GeneralFormalCircuit (F P) HE (EOut C))
    (hin : ∀ a o d, entry.Spec a o d →
      EntryOK R sb Start i.succ RC (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x) :
    ∀ a o d, (frameEntry entry).Spec a o d →
      EntryOK (Join.frameRel R sb bf) Join.frameSb StartW i.succ (Join.frameRC RC bf)
        (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x := by
  rintro a o d ⟨od, hE, hG, hh⟩
  have hd := frameG_digest _ _ _ hG
  refine ⟨fun c s hc hr => ?_, fun h0 => absurd h0 (Nat.succ_ne_zero i.val)⟩
  rcases eq_or_collision Join.frameSb (hd.symm.trans hc) with rfl | hcol
  · obtain ⟨⟨y, hy, hry⟩, hhd⟩ := hr
    rcases (hin _ _ _ hE).1 y s.1 hy hry with hx | hcol
    · exact Or.inl ⟨hx, by rw [hh]; exact hhd⟩
    · exact Or.inr hcol
  · exact Or.inr hcol

/-- **The wrapped exit's duty** at wrapped chunk `i.succ`, from the inner exit's at chunk `i.succ`. -/
theorem frameExitOK (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)
    (hex : ∀ a o d, exit.Spec a o d →
      ExitOK R sb Finish i.succ RC (d.getPublicInput (ChunkPub nP nO)).pub a.x o) :
    ∀ a o d, (frameExit exit).Spec a o d →
      ExitOK (Join.frameRel R sb bf) Join.frameSb (FinishW R sb Finish) i.succ (Join.frameRC RC bf)
        (d.getPublicInput (ChunkPub nP nO)).pub a.x o := by
  rintro a o d ⟨dO, hE, hG⟩ s ⟨hrc, hh⟩
  have hd := frameG_digest _ _ _ hG
  rcases hex _ _ _ hE s.1 hrc with ⟨y, hy, hry, hfin⟩ | hcol
  · exact Or.inl ⟨⟨dO, a.x.h⟩, hd, ⟨⟨y, hy, hry⟩, hh⟩, fun hl => ⟨y, hy, hfin hl⟩⟩
  · exact Or.inr hcol

end Duties

/-! ## Channel names and assumptions -/

theorem toSubcircuit_flat {I O : TypeMap} [ProvableType I] [ProvableType O]
    (c : GeneralFormalCircuit (F P) I O) (off : ℕ) (a : Var I (F P)) :
    (c.toSubcircuit off a).ops.toFlat = ((c.main a).operations off).toFlat :=
  Operations.toNested_toFlat _

/-- The wrapped entry uses no channel named `name` if the inner entry and the gadget don't. -/
theorem frameEntryN (entry : GeneralFormalCircuit (F P) HE (EOut C)) (name : String)
    (hE : ∀ off a, ∀ ia ∈ FlatOperation.interactions (entry.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (hG : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++ frameG.circuit.channelsWithRequirements,
      ch.name ≠ name) :
    ∀ off a, ∀ ia ∈ FlatOperation.interactions ((frameEntry entry).toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name := by
  intro off a ia hia
  rw [toSubcircuit_flat] at hia
  simp only [frameEntry, frameEntryMain, circuit_norm, FlatOperation.interactions_append,
    List.mem_append, List.append_nil] at hia
  rcases hia with h | h
  · exact hE _ _ _ h
  · exact name_ok frameG.circuit name hG _ _ _ h

/-- The wrapped exit uses no channel named `name` if the inner exit and the gadget don't. -/
theorem frameExitN (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32) (name : String)
    (hE : ∀ off a, ∀ ia ∈ FlatOperation.interactions (exit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (hG : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++ frameG.circuit.channelsWithRequirements,
      ch.name ≠ name) :
    ∀ off a, ∀ ia ∈ FlatOperation.interactions ((frameExit exit).toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name := by
  intro off a ia hia
  rw [toSubcircuit_flat] at hia
  simp only [frameExit, frameExitMain, circuit_norm, FlatOperation.interactions_append,
    List.mem_append, List.append_nil] at hia
  rcases hia with h | h
  · exact hE _ _ _ h
  · exact name_ok frameG.circuit name hG _ _ _ h

theorem frameEntryA (entry : GeneralFormalCircuit (F P) HE (EOut C))
    (h : ∀ a d, entry.Assumptions a d) : ∀ a d, (frameEntry entry).Assumptions a d :=
  fun a d => h a.e d

theorem frameExitA (exit : GeneralFormalCircuit (F P) (XH C HX) Digest32)
    (h : ∀ a d, exit.Assumptions a d) : ∀ a d, (frameExit exit).Assumptions a d :=
  fun a d => h _ d

end FlashVerify.Pilot.ChunkVmFrame
