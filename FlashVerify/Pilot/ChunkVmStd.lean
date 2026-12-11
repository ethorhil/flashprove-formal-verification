import FlashVerify.Pilot.ChunkVm
import FlashVerify.Pilot.CutDigest

/-!
# The standard many-row chunk kind (step 4 groundwork G2)

When the carried cells are the cut cells (`C = R.Cells`, `RC = R.Rel`) and the cut bytes are the
canonical ones, the entry and exit circuits are a cut-digest gadget `G : CutDigest.Gadget H R.Cells`
(the hash is a parameter, PLAN decision 12; today `CutDigest.blake2b`, `H = stateHashI`), and a lane
writes only its step circuit:
* entry: the hint cut cells `x0` and their digest (the begin message's, so the chunk's `digIn`);
* exit: the digest of the last carried cells (the end message's, so the chunk's `digOut`).
`ChunkSpecR` is stated with `stateHash`, so the gadget's hash must be it (`hH`, `rfl` for
`stateHashI`). `Std.kind` builds the `ChunkVm.Kind`; `ChunkVm.Kind.soundness` gives `ChunkSpecR`.
-/

namespace FlashVerify.Pilot.ChunkVm.Std

open FlashVerify.Contract
open FlashVerify.Narrow (Word)

variable {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) {H : CutHashI} (G : CutDigest.Gadget H R.Cells)

/-! ## Entry: hint cut cells, their digest -/

def entryMain (x : Var R.Cells (F P)) : Circuit (F P) (Var (EOut R.Cells) (F P)) := do
  let d ← G.circuit x
  return ⟨d, x⟩

instance entryElaborated : ElaboratedCircuit (F P) R.Cells (EOut R.Cells) (entryMain R G) := by
  elaborate_circuit

def entry : GeneralFormalCircuit (F P) R.Cells (EOut R.Cells) where
  main := entryMain R G
  elaborated := entryElaborated R G
  Spec x o data := G.circuit.Spec x o.d data ∧ o.x = x
  ProverAssumptions x data hint := G.circuit.ProverAssumptions x data hint
  ProverSpec x o hint := G.circuit.ProverSpec x o.d hint ∧ o.x = x
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [entryMain]
    exact ⟨h_holds (G.assume _ _), Or.inr (G.assume _ _)⟩
  completeness := by
    circuit_proof_start [entryMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

/-! ## Exit: the digest of the last carried cells -/

def exitMain (x : Var (XH R.Cells unit) (F P)) : Circuit (F P) (Var Digest32 (F P)) :=
  G.circuit x.x

instance exitElaborated : ElaboratedCircuit (F P) (XH R.Cells unit) Digest32 (exitMain R G) := by
  elaborate_circuit

def exit : GeneralFormalCircuit (F P) (XH R.Cells unit) Digest32 where
  main := exitMain R G
  elaborated := exitElaborated R G
  Spec a d data := G.circuit.Spec a.x d data
  ProverAssumptions a data hint := G.circuit.ProverAssumptions a.x data hint
  ProverSpec a d hint := G.circuit.ProverSpec a.x d hint
  channelsWithRequirements := G.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [exitMain]
    exact ⟨h_holds (G.assume _ _), Or.inr (G.assume _ _)⟩
  completeness := by
    circuit_proof_start [exitMain]
    exact ⟨h_assumptions, (h_env h_assumptions).2⟩

/-! ## The duties -/

variable {N L : ℕ} (cuts : Cuts Q N) (sb : StateBytes R.Cells L)
  (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (CutDigest.rel R.Cells) y)
  (hH : H.hash = stateHash) {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
  (i : Fin N)

include hsb hH in
theorem digest_eq (x : R.Cells (F P)) (d : Digest32 (F P)) (data : ProverData (F P))
    (h : G.circuit.Spec x d data) : digestOf d = stateHash (sb.enc x) := by
  rw [G.sound _ _ _ h, hsb, Contract.Ledger.BlobFor.handle, hH]
  rfl

include hsb hH in
theorem entryOK (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s) :
    ∀ a o d, (entry R G).Spec a o d →
      EntryOK R sb Start i R.Rel (d.getPublicInput (ChunkPub nP nO)).pub o.d o.x := by
  rintro a ⟨od, ox⟩ d ⟨hs, hx⟩
  simp only at hs hx ⊢
  subst hx
  have hd := digest_eq R G sb hsb hH _ _ _ hs
  refine ⟨fun y s hy hr => ?_, fun hi => Or.inl ?_⟩
  · rcases eq_or_collision sb (hd.symm.trans hy) with rfl | hc
    · exact Or.inl hr
    · exact Or.inr hc
  · obtain ⟨s, hS, hR⟩ := hstart hi _ ox
    exact ⟨ox, s, hd, hS, hR⟩

include hsb hH in
theorem exitOK (hfin : i.val + 1 = N → ∀ pub x, Finish pub x) :
    ∀ a o d, (exit R G).Spec a o d →
      ExitOK R sb Finish i R.Rel (d.getPublicInput (ChunkPub nP nO)).pub a.x o :=
  fun a _ _ h _ hs => Or.inl ⟨a.x, digest_eq R G sb hsb hH _ _ _ h, hs, fun hl => hfin hl _ _⟩

open Air.Flat.WitnessGeneration (Cell)

/-- **The standard chunk kind.** A lane gives its step circuit (its duty `stepS`, and that it uses no
channel named `name`), the hints and the padding rows; entry and exit are the gadget `G`. The chunk
size `n` (steps) and `w` (positions per step) are free parameters (CS-0: the chunk cap is chosen in
step 5). -/
def kind (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (CutDigest.rel R.Cells) y)
    (hH : H.hash = stateHash)
    (hstart : i.val = 0 → ∀ pub x, ∃ s, Start pub x ∧ R.Rel x s)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x)
    (w n : ℕ) (name : String) (hP : n + 2 < P) (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + n * w)
    {HS : TypeMap} [ProvableType HS] (step : GeneralFormalCircuit (F P) (KX R.Cells HS) R.Cells)
    (stepA : ∀ a d, step.Assumptions a d)
    (stepS : ∀ a o d, step.Spec a o d → StepOK cuts i R.Rel w n a.k.val a.x o)
    (stepN : ∀ ch ∈ step.channelsWithGuarantees ++ step.channelsWithRequirements, ch.name ≠ name)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg R.Cells) (F P) → HS (Cell (F P)))
    (entryHint : Var (Msg R.Cells) (F P) → R.Cells (Cell (F P)))
    (stepPad : StepIn R.Cells HS (F P)) (entryPad : EnIn R.Cells (F P))
    (exitPad : ExIn R.Cells unit (F P)) :
    Kind nP nO R cuts sb Start Finish i R.Cells R.Rel w n name where
  H := HS
  HE := R.Cells
  HX := unit
  step := step
  entry := entry R G
  exit := exit R G
  hP := hP
  hlen := hlen
  stepA := stepA
  stepS := stepS
  stepN := name_ok step name stepN
  entryA _ _ := trivial
  entryS := entryOK R G sb hsb hH Start i hstart
  entryN := name_ok (entry R G) name (by simpa [entry, entryMain, circuit_norm] using hG)
  exitA _ _ := trivial
  exitS := exitOK R G sb hsb hH Finish i hfin
  exitN := name_ok (exit R G) name (by simpa [exit, exitMain, circuit_norm] using hG)
  stepHint := stepHint
  entryHint := entryHint
  exitHint _ := ()
  stepPad := stepPad
  entryPad := entryPad
  exitPad := exitPad

end FlashVerify.Pilot.ChunkVm.Std
