import FlashVerify.Lane.Enc.K2Chunk
import FlashVerify.Lane.Enc.K2ChunkClose

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 6: the close chunk as a `ChunkVm.Kind` over a close gadget

The close (position `m + 1`) is one row. Its circuit is the **close gadget** `CloseG`: the interface
the assembled `decide` circuit (record blob opened, gathered columns read back, the SW gadgets; see
docs/lane-notes/K2-C.md) must meet. Its duty, on cut cells of an opened state (`tag = 1`): the
record behind the output's handle is upstream's `blockStep` of the record behind the input's, on its
rounds and the logged columns, or a collision. `K2ChunkClose.close_of_decide` (and `close_link` /
`close_head` / `close_finish`) turn the K2 lemma rows into that `blockStep`.

* `stepOK_close`: `CloseG`'s duty is `ChunkVm.StepOK` at the close chunk (`cuts.pos i = m + 1`, one
  row).
* `kindClose`: the close chunk's kind (`ChunkVm.Std.kind`, any hash, entry/exit the cut digest).
-/

namespace FlashVerify.Lane.Enc.K2ChunkCloseRow

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2Chunk (sb hsb entryHint entryPad exitPad)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List Slot) (H : CutHashI)
  (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray) (fr : S → ByteArray)

/-- **The close gadget**: what the assembled close circuit proves (hint cells `HC`: the record's
cells, the rounds' cells, the logged columns, the SW gadgets' cells). `sound` concludes the block's
words below the prime (`Arm.wordsOK` on the rounds and the logged columns, register row
"circuit-layer `wordsOK`") beside upstream's block step: the circuit performs that check, and the
sequence's close (`K2ChunkSeq.step_close`) asks it. -/
structure CloseG (HC : TypeMap) [ProvableType HC] where
  circuit : GeneralFormalCircuit (F P) (KX Cut HC) Cut
  assume : ∀ a d, circuit.Assumptions a d
  tag : ∀ a o d, circuit.Spec a o d → a.x.tag = 1
  sound : ∀ a o d, circuit.Spec a o d → ∀ s rs acc, Rel H encS encO fr a.x (.opened s rs acc) →
    (FlashVerify.Arm.wordsOK rs (colsOf lay acc) = true ∧
      ∃ s', blockStep ft b s (rs, colsOf lay acc) = some s' ∧ Rel H encS encO fr o (.post s')) ∨
      HashCollision

variable {ft b lay H encS encO fr} {m : ℕ}

/-- **The close gadget's duty is the close chunk's `StepOK`.** -/
theorem stepOK_close {HC : TypeMap} [ProvableType HC] (C : CloseG ft b lay H encS encO fr HC) {N : ℕ}
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (hpos : cuts.pos i.val = m + 1) :
    ∀ a o d, C.circuit.Spec a o d → StepOK cuts i (Rel H encS encO fr) 1 1 a.k.val a.x o := by
  intro a o d h hk1 hkn s hs
  obtain ⟨t2, t21, t10⟩ := two_ne
  have ht := C.tag a o d h
  have hk : a.k.val = 1 := by omega
  cases s with
  | pre s => exact absurd (hs.1.symm.trans ht) (Ne.symm t10)
  | post s => exact absurd (hs.1.symm.trans ht) t21
  | opened s rs acc =>
    rcases C.sound a o d h s rs acc hs with ⟨hwd, s', hb, hr⟩ | hc
    · refine Or.inl ⟨.post s', hr, fun _ => ([], []), ?_⟩
      rw [hk, hpos, show m + 1 + (1 - 1) * 1 = m + 1 by omega,
        show m + 1 + 1 * 1 - (m + 1) = 1 by omega]
      show ((seq ft b lay m).step (m + 1) _ _).bind _ = _
      rw [step_close ft b lay m rfl _ _ _ _ hwd, hb]
      rfl
    · exact Or.inr hc

/-- **The close chunk's kind** (one row; any hash; `Finish` is the caller's, proved at the last
chunk). -/
def kindClose {HC : TypeMap} [ProvableType HC] (C : CloseG ft b lay H encS encO fr HC)
    (hH : H.InStatement) (hS : Binds H encS) (hO : Binds H encO)
    {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
    (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (hpos : cuts.pos i.val = m + 1)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hP : 1 + 2 < P)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x)
    (Gc : CutDigest.Gadget H Cut) (hHs : H.hash = stateHash) (name : String)
    (hC : ∀ ch ∈ C.circuit.channelsWithGuarantees ++ C.circuit.channelsWithRequirements, ch.name ≠ name)
    (hGc : ∀ ch ∈ Gc.circuit.channelsWithGuarantees ++ Gc.circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg Cut) (F P) → HC (Cell (F P))) (stepPad : StepIn Cut HC (F P)) :
    Kind nP nO (rel H encS encO fr hH hS hO) cuts sb Start Finish i Cut (Rel H encS encO fr) 1 1 name :=
  Std.kind (R := rel H encS encO fr hH hS hO) (G := Gc) (cuts := cuts) (sb := sb)
    (Start := Start) (Finish := Finish) (i := i)
    hsb hHs (fun h0 => absurd (show cuts.pos i.val = 0 by rw [h0, cuts.zero]) (by omega))
    hfin 1 1 name hP hlen C.circuit C.assume (stepOK_close C cuts i hpos) hC hGc
    stepHint entryHint stepPad entryPad exitPad

end FlashVerify.Lane.Enc.K2ChunkCloseRow
