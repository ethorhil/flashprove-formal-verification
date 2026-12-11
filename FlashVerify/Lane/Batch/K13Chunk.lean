import FlashVerify.Lane.Batch.K13Seq
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Lane.Head.RoundChannel.Facts

/-!
# K13's two complete blocks: local row duty to VM kind

This assembly is shared by the proof and key instances. `PairRow` is an explicit
remaining circuit interface, not an implementation of the K13 decision: the
reader, arithmetic and statement-effect circuits must produce its `realize`
fact. The fact takes the represented input provided by `StepOK`, so a passive
frame digest needs no preimage witness. Authenticated readers may instead
return a collision. RC-1 names the two
`StepReady` checks and proves their link to `Block.step`; the concrete reader
still has to establish those checks on its verified transcript reads.

No cut is introduced inside either joined block. One VM step covers both
positions. `kind` is for a noninitial chunk (K13 is at the arm's end); the caller
supplies its schedule embedding and terminal condition. Concrete `PairRow`s,
side-table ensembles and hint layouts remain K13-C work.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Chunk

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Lane.Head.RoundChannel (StepReady groupedCols stepOfReady)
open VerifiableInference.Desc
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} (ft : Nat) (b₀ b₁ : Block S Cl) (R : StateRelR S)

/-- The complete upstream blocks, in their legal order. -/
abbrev pairSeq := blocksSeq ft [b₀, b₁]

theorem pair_segment {s u t : S} (w₀ w₁ : BWit)
    (h₀ : blockStep ft b₀ s w₀ = some u) (h₁ : blockStep ft b₁ u w₁ = some t) :
    (pairSeq ft b₀ b₁).Segment 0 2 s t := by
  refine ⟨fun j => if j = 0 then w₀ else w₁, ?_⟩
  change (blockStep ft b₀ s w₀).bind (fun v =>
    (blockStep ft b₁ v w₁).bind (fun z => some z)) = some t
  rw [h₀]
  simp only [Option.bind_some, h₁]

/-- The circuit implementation still to be supplied by K13-C. Each readiness
fact includes all columns, so no unconsumed opening can disappear at the seam. -/
structure PairRow where
  Hint : TypeMap
  [hintType : ProvableType Hint]
  circuit : GeneralFormalCircuit (F P) (KX R.Cells Hint) R.Cells
  assume : ∀ a d, circuit.Assumptions a d
  realize : ∀ a o d, circuit.Spec a o d → ∀ s, R.Rel a.x s →
    (∃ (u t : S) (w₀ w₁ : BWit), R.Rel o t ∧
      StepReady ft b₀.rounds w₀ ∧ StepReady ft b₁.rounds w₁ ∧
      b₀.decide s (w₀.1.map noDigest) (groupedCols ft b₀.rounds w₀.1 w₀.2) = .ok u ∧
      b₁.decide u (w₁.1.map noDigest) (groupedCols ft b₁.rounds w₁.1 w₁.2) = .ok t) ∨
        HashCollision

attribute [instance] PairRow.hintType

/-- The proof-file row interface, at its two actual complete blocks. -/
abbrev ProofRow {Cl : Type} (ft : Nat) (p : K13.Where)
    (commitW : Block First.S Cl) (R : StateRelR First.S) :=
  PairRow ft (K13.atM3 p) (K13.atM4 p commitW) R

/-- The key-file row interface includes the pile laying in its first block. -/
abbrev KeyRow {β Cl : Type} (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys))
    (one : OnBytes.Params.OneTime) (pieces : Key.Pieces) (sent : Nat)
    (sendW : Block (Key.ChainState β) Cl) (R : StateRelR (Key.ChainState β)) :=
  PairRow ft (Key.batchTableRows keysOf one pieces sent) sendW R

variable (row : PairRow ft b₀ b₁ R)

/-- The row covers every represented input and propagates reader collisions. -/
theorem stepOK {N : Nat} (cuts : Cuts (pairSeq ft b₀ b₁) N) (i : Fin N)
    (hpos : cuts.pos i.val = 0) : ∀ a o d, row.circuit.Spec a o d →
      StepOK cuts i R.Rel 2 1 a.k.val a.x o := by
  intro a o d h hk₁ hk₂ s hs
  have hk : a.k.val = 1 := by omega
  rcases row.realize a o d h s hs with ⟨u, t, w₀, w₁, ht, hr₀, hr₁, hd₀, hd₁⟩ | hc
  ·
    refine Or.inl ⟨t, ht, ?_⟩
    rw [hk, hpos]
    exact pair_segment ft b₀ b₁ w₀ w₁
      (stepOfReady ft b₀ s u w₀ hr₀ hd₀) (stepOfReady ft b₁ u t w₁ hr₁ hd₁)
  · exact Or.inr hc

theorem proof_stepOK {Cl : Type} (ft : Nat) (p : K13.Where) (commitW : Block First.S Cl)
    (R : StateRelR First.S) (row : ProofRow ft p commitW R) {N : Nat}
    (cuts : Cuts (K13Seq.proofSeq ft p commitW) N) (i : Fin N) (hpos : cuts.pos i.val = 0) :
    ∀ a o d, row.circuit.Spec a o d → StepOK cuts i R.Rel 2 1 a.k.val a.x o :=
  stepOK ft (K13.atM3 p) (K13.atM4 p commitW) R row cuts i hpos

theorem key_stepOK {β Cl : Type} (ft : Nat) (keysOf : β → List (List OnBytes.Lkp.Keys))
    (one : OnBytes.Params.OneTime) (pieces : Key.Pieces) (sent : Nat)
    (sendW : Block (Key.ChainState β) Cl) (R : StateRelR (Key.ChainState β))
    (row : KeyRow ft keysOf one pieces sent sendW R) {N : Nat}
    (cuts : Cuts (K13Seq.keySeq ft keysOf one pieces sent sendW) N) (i : Fin N)
    (hpos : cuts.pos i.val = 0) :
    ∀ a o d, row.circuit.Spec a o d → StepOK cuts i R.Rel 2 1 a.k.val a.x o :=
  stepOK ft (Key.batchTableRows keysOf one pieces sent) sendW R row cuts i hpos

/-- Canonical injective cut bytes, independent of the chosen hash gadget. -/
def bytes : StateBytes R.Cells (8 * ProvableType.size R.Cells) :=
  (FlashVerify.Compose.stateBytesFor (CutDigest.rel R.Cells)).toStateBytes

/-- Conditional K13 VM kind, on the explicit pair-row interface above. -/
def kind {H : CutHashI} (G : CutDigest.Gadget H R.Cells) (hH : H.hash = stateHash)
    {nP nO N : Nat} (cuts : Cuts (pairSeq ft b₀ b₁) N) (i : Fin N)
    (hi : i.val ≠ 0) (hpos : cuts.pos i.val = 0)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 2)
    (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hfin : i.val + 1 = N → ∀ pub x, Finish pub x) (name : String)
    (hrowN : ∀ ch ∈ row.circuit.channelsWithGuarantees ++ row.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (hGN : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg R.Cells) (F P) → row.Hint (Cell (F P)))
    (entryHint : Var (Msg R.Cells) (F P) → R.Cells (Cell (F P)))
    (stepPad : StepIn R.Cells row.Hint (F P)) (entryPad : EnIn R.Cells (F P))
    (exitPad : ExIn R.Cells unit (F P)) :
    Kind nP nO R cuts (bytes R) Start Finish i R.Cells R.Rel 2 1 name :=
  Std.kind (Q := pairSeq ft b₀ b₁) R G cuts (bytes R) Start Finish i
    (fun _ => rfl) hH (fun h => absurd h hi) hfin 2 1 name (by decide) hlen
    row.circuit row.assume (stepOK ft b₀ b₁ R row cuts i hpos) hrowN hGN
    stepHint entryHint stepPad entryPad exitPad

/-- Ensemble soundness, once the concrete side tables and VM are assembled.
`K` can be the proof or key `kind` above; no soundness premise is hidden in a
Boolean cell. The unresolved `PairRow` is a Lean structure argument. -/
theorem chunkSoundR {Q : SeqSpec} {R : StateRelR Q.σ} {N L nP nO : Nat}
    {cuts : Cuts Q N} {sb : StateBytes R.Cells L}
    {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : Nat} {name : String}
    (K : Kind nP nO R cuts sb Start Finish i C RC w n name)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) (ChunkSpecR R cuts sb Start Finish i) :=
  K.soundness ens hv hA

end FlashVerify.Lane.Batch.K13Chunk
