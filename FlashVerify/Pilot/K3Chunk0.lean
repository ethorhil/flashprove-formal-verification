import FlashVerify.Pilot.K3Chunk
import FlashVerify.Narrow.Vertex

/-!
# Step 4.5 pilot: chunk 0 of the K3 family (the empty start segment)

`K3Chunk.cuts3` has two chunks: chunk 0 runs from cut 0 to cut 0 (no rounds), chunk 1 is the tie's
three rounds (`K3Chunk`, `K3Ensemble`). Chunk 0's forward `ChunkSpecR` asks for

* **start**: cut cells behind `digIn` and a state they represent (`Start` is `True` in the pilot);
* **step**: from any cells and state behind `digIn`, cells and a state behind `digOut`, joined by
  the empty segment.

The row takes the cut's core cells (counter, claim, ε, last challenge, chain value, chain counter,
factor) as input and fixes the log cells to the **empty log**: digest words 0 (the 32 bytes of
`logIV`), no closed blocks, empty tail. Then the state with the core's values and no events is
represented by the cells, so the start needs no log preimage. The row hashes the cut once
(`CutHash` over the 42 `K3Cut` cells) and emits the digest as both `digIn` and `digOut`; the step is
`segment_refl` with the same cells and state.

* `chunk0_of_row`: the row's facts on values give `ChunkSpecR … ⟨0, _⟩`.
* `soundness`, `completeness`, `chunkRow`: the row as a CLean general circuit.
-/

namespace FlashVerify.Pilot.K3Chunk0

open FlashVerify.Contract (ChunkPub PubIn ChunkSpecR logDigest logIV digestOf stateHash)
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Draw (P P_eq)
open FlashVerify.Pilot.K3S
open FlashVerify.Pilot.K3Chunk (cuts3 sb3)
open FlashVerify.Log (canonE eOfExt)
open FlashVerify.Transcript.Call (wordsBA size_wordsBA)

/-- The core cells of a cut inside the place (`K3Cut` without its log cells). -/
structure Core0 (F : Type) where
  next : F
  claim : Ext F
  eps : Ext F
  last : Ext F
  rho : Vector (Word F) 4
  r : F
  fac : Ext F
deriving ProvableStruct

/-- **The chunk-0 row's input**: the public cells, the cut's core, the emit multiplicity. -/
structure In (nP nO : ℕ) (F : Type) where
  pub : PubIn nP nO F
  c : Core0 F
  mult : F
deriving ProvableStruct

/-- The cut cells with an empty log, as expressions. -/
def cutE (c : Var Core0 (F P)) : Var K3Cut (F P) :=
  ⟨c.next, c.claim, c.eps, c.last, c.rho, c.r, c.fac, Vector.replicate 4 ⟨0, 0⟩, 0,
    Vector.replicate 10 0, 0⟩

/-- The cut cells with an empty log, as values. -/
def cutF (c : Core0 (F P)) : K3Cut (F P) :=
  ⟨c.next, c.claim, c.eps, c.last, c.rho, c.r, c.fac, Vector.replicate 4 ⟨0, 0⟩, 0,
    Vector.replicate 10 0, 0⟩

/-- **The chunk fact for chunk 0**: its public cells meet the forward `ChunkSpecR` for chunk 0 of
`cuts3`. Same name and message type as `K3Chunk.chunkChannel` (chunk 1), in its own ensemble. -/
def chunkChannel (lab nP nO : ℕ) : Channel (F P) (ChunkPub nP nO) where
  name := "chunk"
  Guarantees c _ := ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True)
    ⟨0, by decide⟩ c

/-! ## The state an empty-log cut represents -/

/-- The state of an empty-log cut: the core's values, no events. -/
noncomputable def s0 (c : Core0 (F P)) : K3S :=
  ⟨c.next.val, eOfExt c.claim, eOfExt c.eps, eOfExt c.last, wordsBA (c.rho.toList.map Word.toU),
    c.r.val, eOfExt c.fac, []⟩

theorem stream_s0 (c : Core0 (F P)) : k3Stream (s0 c) = [] := by
  simp [k3Stream, s0]

theorem chunks10_nil : Log.chunks10 ([] : List (F P)) = ([], []) := by
  rw [Log.chunks10]; simp

/-- Four zero words are the empty log's digest (`logIV`, 32 zero bytes). -/
theorem zero_words : wordsBA ((Vector.replicate 4 (⟨0, 0⟩ : Word (F P))).toList.map Word.toU) =
    logDigest [] := by
  decide

/-- **An empty-log cut represents `s0`.** -/
theorem rel_s0 (c : Core0 (F P)) : k3LogState.rel.Rel (cutF c) (s0 c) := by
  have hc : k3Compact (s0 c) = some (K3Fwd.absCore (cutF c)) := by
    rw [K3Fwd.compact_of_facts ⟨show c.next.val < P from ZMod.val_lt _, show c.r.val < P from ZMod.val_lt _,
      K3Cells.canonE_eOfExt _,
      K3Cells.canonE_eOfExt _, K3Cells.canonE_eOfExt _, K3Cells.canonE_eOfExt _, by
        simp [s0, size_wordsBA], by simp [s0]⟩]
    rfl
  refine K3Fwd.rel_pack hc ?_ ?_ ?_
  · simp only [k3Split, Log.splitOf, stream_s0, chunks10_nil, List.map_nil]
    exact zero_words
  · simp only [k3Split, Log.splitOf, stream_s0, chunks10_nil, List.map_nil, List.length_nil]
    simp [cutF]
  · simp only [k3Split, Log.splitOf, stream_s0, chunks10_nil]
    simp [cutF]

/-! ## The row's facts on values -/

theorem pos0 (lab : ℕ) : (cuts3 lab).pos 0 = 0 := rfl
theorem pos1 (lab : ℕ) : (cuts3 lab).pos 1 = 0 := rfl

/-- **The chunk-0 row's facts give the chunk fact's guarantee.** -/
theorem chunk0_of_row (lab nP nO : ℕ) (pub : PubIn nP nO (F P)) (c : Core0 (F P))
    (D : Vector (Word (F P)) 4) (hin : CutHash.Spec (ProvableType.toElements (cutF c)) D)
    (a0 a1 a2 a3 : U64 (F P)) (h0 : DWord.Spec D[0] a0) (h1 : DWord.Spec D[1] a1)
    (h2 : DWord.Spec D[2] a2) (h3 : DWord.Spec D[3] a3) :
    ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨0, by decide⟩
      ⟨pub, NVertex.dBytes a0 a1 a2 a3, NVertex.dBytes a0 a1 a2 a3⟩ := by
  have hD := K3Chunk.dig_of D (cutF c) a0 a1 a2 a3 hin h0 h1 h2 h3
  refine ⟨fun _ => Or.inl ⟨cutF c, s0 c, hD, trivial, rel_s0 c⟩, fun x s hx hs => Or.inl ⟨x, s, hx, hs, ?_, ?_⟩⟩
  · show (q3 lab _ _ _).Segment ((cuts3 lab).pos 0) ((cuts3 lab).pos (0 + 1)) s s
    rw [pos0, pos1]
    exact Contract.SeqSpec.segment_refl _ 0 s
  · intro h; exact absurd h (by decide)

/-! ## The row -/

variable (lab nP nO : ℕ)

def main (i : Var (In nP nO) (F P)) : Circuit (F P) Unit := do
  let d ← CutHash.circuit 42 (by norm_num) (by norm_num) (ProvableType.toElements (M := K3Cut) (cutE i.c))
  let a0 ← DWord.circuit d[0]
  let a1 ← DWord.circuit d[1]
  let a2 ← DWord.circuit d[2]
  let a3 ← DWord.circuit d[3]
  (chunkChannel lab nP nO).emit i.mult ⟨i.pub, NVertex.dBytes a0 a1 a2 a3, NVertex.dBytes a0 a1 a2 a3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
instance elaborated : ElaboratedCircuit (F P) (In nP nO) unit (main lab nP nO) := by
  elaborate_circuit

theorem eval_cutE (env : Environment (F P)) (n r : Expression (F P)) (cl ep la fa : Var Ext (F P))
    (rho : Var (ProvableVector Word 4) (F P)) :
    (eval env (cutE ⟨n, cl, ep, la, rho, r, fa⟩) : K3Cut (F P)) =
      cutF ⟨Expression.eval env n, ProvableStruct.eval env cl, ProvableStruct.eval env ep,
        ProvableStruct.eval env la, eval env rho, Expression.eval env r, ProvableStruct.eval env fa⟩ := by
  have hz : (eval env (Vector.replicate 4 (⟨0, 0⟩ : Word (Expression (F P)))) : Vector (Word (F P)) 4) =
      Vector.replicate 4 ⟨0, 0⟩ := by
    apply Vector.ext
    intro j hj
    rw [← getElem_eval_vector]
    simp only [Vector.getElem_replicate]
    first
      | rfl
      | simp [circuit_norm, explicit_provable_type]
  unfold cutE
  rw [K3Chunk.eval_cut, hz]
  simp [cutF, circuit_norm, explicit_provable_type]

set_option maxHeartbeats 8000000 in
/-- **Soundness of the chunk-0 row**: the emitted fact meets its guarantee (the forward
`ChunkSpecR` for chunk 0). -/
theorem soundness : GeneralFormalCircuit.Soundness (Input := In nP nO) (Output := unit) (F P)
    (main lab nP nO) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, CutHash.circuit, DWord.circuit, DWord.Spec, chunkChannel]
  obtain ⟨hin, ⟨n0, p0⟩, ⟨n1, p1⟩, ⟨n2, p2⟩, ⟨n3, p3⟩⟩ := h_holds
  intro _
  simp only [← ProvableStruct.eval_eq_eval, getElem_eval_vector] at p0 p1 p2 p3
  simp only [NVertex.map_dBytes]
  rw [K3Chunk.toElems_eval, eval_cutE] at hin
  exact chunk0_of_row lab nP nO _ _ _ hin _ _ _ _ ⟨n0, p0⟩ ⟨n1, p1⟩ ⟨n2, p2⟩ ⟨n3, p3⟩

set_option maxHeartbeats 8000000 in
/-- **Completeness of the chunk-0 row**: any core cells can be filled (the hash words are `Ok`). -/
theorem completeness : GeneralFormalCircuit.Completeness (Input := In nP nO) (Output := unit) (F P)
    (main lab nP nO) (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, CutHash.circuit, DWord.circuit, DWord.Spec, chunkChannel]
  obtain ⟨hin, -⟩ := h_env
  have hok := hin.1
  clear hin
  simp only [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
  exact ⟨hok 0, hok 1, hok 2, hok 3⟩

/-- **The chunk-0 row** as a general circuit: it emits the chunk fact, whose guarantee is the
forward `ChunkSpecR` for chunk 0 (`soundness`); any prover can fill it (`completeness`). -/
def chunkRow : GeneralFormalCircuit (F P) (In nP nO) unit where
  name := "k3chunk0"
  main := main lab nP nO
  elaborated := elaborated lab nP nO
  Spec _ _ _ := True
  ProverAssumptions _ _ _ := True
  channelsWithRequirements := [(chunkChannel lab nP nO).toRaw]
  soundness := soundness lab nP nO
  completeness := completeness lab nP nO

theorem chunkRow_guar (c : RawChannel (F P)) (h : c ∈ (chunkRow lab nP nO).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [chunkRow, elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-! ## The ensemble -/

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- A cell from the prover's hints for the chunk-0 row (hint table `k3chunk0`, 22 cells, one row). -/
def hc (j : ℕ) : Cell (F P) := .witness (.hintGet "k3chunk0" 22 (.const 0) ⟨j % 22, Nat.mod_lt _ (by norm_num)⟩)

def hW (j : ℕ) : Word (Cell (F P)) := ⟨hc j, hc (j + 1)⟩
def hE (j : ℕ) : Ext (Cell (F P)) := ⟨hc j, hc (j + 1), hc (j + 2)⟩

/-- **The chunk-0 row's cells**: the public part from the pulled fact, the core from the 22 hints in
`Core0` order: next 0, claim 1, eps 4, last 7, rho 10 (8 cells), r 18, fac 19. -/
def chunkInputOf (m : Var (ChunkPub nP nO) (F P)) : In nP nO (Cell (F P)) :=
  ⟨⟨m.pub.commitment.map Slice.cell, m.pub.prompt.map Slice.cell, m.pub.output.map Slice.cell⟩,
    ⟨hc 0, hE 1, hE 4, hE 7, Vector.ofFn fun i : Fin 4 => hW (10 + 2 * i.val), hc 18, hE 19⟩,
    .multiplicity⟩

/-- The padding row: every core is a valid input (the row has no assertions of its own; its hash
calls go to chips that answer any call), multiplicity 0. -/
def chunkPad : In nP nO (F P) :=
  ⟨⟨Vector.replicate _ 0, Vector.replicate nP 0, Vector.replicate nO 0⟩,
    ⟨0, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, Vector.replicate 4 ⟨0, 0⟩, 0, ⟨0, 0, 0⟩⟩, 0⟩

def chunkComponent : Component (F P) where
  circuit := chunkRow lab nP nO
  generation := .demand {
    trigger := .pull
    channel := chunkChannel lab nP nO
    input m := pure (chunkInputOf nP nO m)
    padding := chunkPad nP nO
  }

/-- The chunk-0 fact's guarantee: the forward `ChunkSpecR` for chunk 0 of `cuts3`. -/
abbrev Spec0 (c : ChunkPub nP nO (F P)) : Prop :=
  ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨0, by decide⟩ c

def verifier : Verifier.Program (F P) (ChunkPub nP nO) where
  main input := Verifier.pull (chunkChannel lab nP nO) input
  Spec input _ := Spec0 lab nP nO input
  soundness data h := by
    simp only [circuit_norm, chunkChannel] at h ⊢
    simpa [circuit_norm, explicit_provable_type] using h

theorem verifier_guar (c : RawChannel (F P))
    (hc : c ∈ ((verifier lab nP nO).main (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithGuarantees) :
    c = (chunkChannel lab nP nO).toRaw := by
  simp [verifier, circuit_norm] at hc
  exact hc

theorem verifier_req :
    ((verifier lab nP nO).main (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements = [] := by
  simp [verifier, circuit_norm]

/-- **The chunk-0 ensemble**: the chunk-0 row, the narrow `blake2b_f`, `blake2b_g` and `xor64`
chips, the `bytes` and `byte_xor` lookups; the verifier pulls the chunk fact. -/
def ensemble : Ensemble (F P) (ChunkPub nP nO) where
  tables := [chunkComponent lab nP nO, fComponent, gComponent, xComponent, bytes.component,
    byteXor.component]
  unique_names := by
    simp [circuit_norm, chunkComponent, chunkRow, fComponent, fRow, gComponent, Narrow.row,
      xComponent, xRow, bytes, byteXor]
  channels := [(chunkChannel lab nP nO).toRaw, fChannel.toRaw, gChannel.toRaw, xChannel.toRaw,
    bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by
    simp [circuit_norm, chunkChannel, fChannel, gChannel, xChannel, bytes, byteXor]
  verifier := verifier lab nP nO
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases chunkRow_guar lab nP nO c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [(chunkChannel lab nP nO).toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.fRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [fChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.gRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [gChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases NVertex.xRow_guar c hc with rfl | rfl <;> simp
      · have hc' : c ∈ [xChannel.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · simp [circuit_norm]
    · simp [circuit_norm]
  verifier_channels := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [verifier_guar lab nP nO c hc]; simp
    · have hc' : c ∈ ((verifier lab nP nO).main
          (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements := hc
      rw [verifier_req] at hc'; simp at hc'

theorem R0 (h : 0 < (ensemble lab nP nO).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO).tables[0]'h) =
      [(chunkChannel lab nP nO).toRaw] := rfl
theorem R1 (h : 1 < (ensemble lab nP nO).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO).tables[1]'h) = [fChannel.toRaw] := rfl
theorem R2 (h : 2 < (ensemble lab nP nO).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO).tables[2]'h) = [gChannel.toRaw] := rfl
theorem R3 (h : 3 < (ensemble lab nP nO).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO).tables[3]'h) = [xChannel.toRaw] := rfl

/-- **Ensemble soundness for chunk 0.** For any balance check: if a witness for the public chunk
tuples satisfies all table constraints and balances every channel, each public tuple
`(pub, digIn, digOut)` meets the forward `Compose.ChunkSpecR` for chunk 0 of `cuts3` (the empty
start segment, on `K3S.k3LogState`). This is the hypothesis `h0` of `K3Ensemble.chunkSoundR`. -/
theorem ensemble_soundness (balance : Balance (F P)) :
    (ensemble lab nP nO).Soundness balance (fun _ _ => True) (Spec0 lab nP nO) := by
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    refine ⟨[(chunkChannel lab nP nO).toRaw, fChannel.toRaw, gChannel.toRaw, xChannel.toRaw,
      bytes.channel.toRaw, byteXor.channel.toRaw], List.Subset.refl _, ?_, ?_, ?_⟩
    · rw [Ensemble.channelsWithGuarantees_subset_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [verifier_guar lab nP nO c hc]; simp
      · intro t ht
        simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · intro c hc
          rcases chunkRow_guar lab nP nO c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases NVertex.fRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases NVertex.gRow_guar c hc with rfl | rfl <;> simp
        · intro c hc; rcases NVertex.xRow_guar c hc with rfl | rfl <;> simp
        · simp [circuit_norm]
        · simp [circuit_norm]
    · intro c hc
      have noReq : c ∉ (verifier lab nP nO).channelsWithRequirements := fun h => by
        have h' : c ∈ ((verifier lab nP nO).main
            (varFromOffset (ChunkPub nP nO) 0)).operations.channelsWithRequirements := h
        rw [verifier_req] at h'; simp at h'
      refine ⟨Or.inr noReq, ?_, Or.inr ?_⟩
      · intro i hi j hj hg hr
        simp only [ensemble, List.length_cons, List.length_nil] at hi hj
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | omega
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             simp [circuit_norm] at hg
             done)
          | (simp only [R0, R1, R2, R3, List.mem_cons, List.not_mem_nil, or_false] at hr
             simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             subst hr
             first
               | (rcases chunkRow_guar lab nP nO _ hg with h | h | h)
               | (rcases NVertex.fRow_guar _ hg with h | h)
               | (rcases NVertex.gRow_guar _ hg with h | h)
               | (rcases NVertex.xRow_guar _ hg with h | h)
             all_goals
               have := congrArg RawChannel.name h
               simp [Channel.toRaw, Lookup.channel, chunkChannel, fChannel, gChannel, xChannel, bytes,
                 byteXor] at this)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact noReq
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

end FlashVerify.Pilot.K3Chunk0
