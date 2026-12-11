import FlashVerify.Pilot.K3Chunk
import FlashVerify.Narrow.Vertex
import FlashVerify.Pilot.LogTable

/-!
# Step 4.5 pilot: the K3 chunk ensemble (the tie's three rounds between two cuts in the place)

Tables (each table that pulls a channel stands before its pusher): the K3 chunk row (pushes the
chunk fact, pulls the three round facts), the three round-fact rows (`RoundFactD.row` for "PSC
epsilon", "PSC Y", "PSC values"; counter as a cell), the narrow `blake2b_f`, `blake2b_g` and
`xor64` chips, the `bytes` and `byte_xor` lookups. The verifier pulls the chunk fact at the public
cells `(pub, digIn, digOut)`. Ensemble soundness at every balance check gives the forward
`Compose.ChunkSpecR` for chunk 1 of `K3Chunk.cuts3` (the tie's rounds; chunk 0 is the empty start
segment, another ensemble). The chunk row is at log-tail length `t = 0` (the cut-in log is
block-aligned), which the padding row needs (`x.tlen = t`).
-/

namespace FlashVerify.Pilot.K3Ensemble

open FlashVerify.Contract (RoundMsg roundChannel RoundOK ChunkPub PubIn ChunkSpecR)
open FlashVerify.Narrow
open FlashVerify.Pilot.K3S
open FlashVerify.Pilot.K3Chunk (In chunkChannel cuts3 sb3)
open Air.Flat
open FlashVerify.Draw (P P_eq)

variable (lab nP nO : ℕ) (hlab : lab < 2 ^ 48)

theorem labP (hlab : lab < 2 ^ 48) : lab < P := lt_trans hlab (by rw [P_eq]; norm_num)

/-- **The K3 chunk row** at log-tail length 0. -/
abbrev chunkRow : GeneralFormalCircuit (F P) (In nP nO) unit :=
  K3Chunk.chunkRow lab 0 nP nO (by norm_num) (labP lab hlab)

/-! ## The round-fact rows -/

/-- "PSC epsilon": 3 message words, kind `join`, 5 verifier blocks, one element drawn. -/
def row0 : GeneralFormalCircuit (F P) (RoundFactD.RowIn 3) unit :=
  RoundFactD.row 3 lab .join 0 5 e0 (by norm_num) (Or.inl rfl) hlab (Or.inl (by decide)) rfl rfl
    (by decide) (by decide) (by decide) (by decide)

/-- "PSC Y": 9 message words, kind `elems`, 9 verifier blocks, one non-zero element drawn. -/
def rowY : GeneralFormalCircuit (F P) (RoundFactD.RowIn 9) unit :=
  RoundFactD.row 9 lab .elems 0 9 eY (by norm_num) (Or.inl rfl) hlab (Or.inl (by decide)) rfl rfl
    (by decide) (by decide) (by decide) (by decide)

/-- "PSC values": 9 message words, kind `nothing`, no blocks, nothing drawn. -/
def rowV : GeneralFormalCircuit (F P) (RoundFactD.RowIn 9) unit :=
  RoundFactD.row 9 lab .nothing 0 0 eV (by norm_num) (Or.inl rfl) hlab (Or.inr rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide)

theorem row0_guar (c : RawChannel (F P)) (h : c ∈ (row0 lab hlab).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [row0, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem rowY_guar (c : RawChannel (F P)) (h : c ∈ (rowY lab hlab).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowY, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem rowV_guar (c : RawChannel (F P)) (h : c ∈ (rowV lab hlab).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowV, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The round channels the chunk row pulls. -/
abbrev ch0 : Channel (F P) (RoundMsg 3 e0 false) := roundChannel 3 e0 false .join 0 5
abbrev chY : Channel (F P) (RoundMsg 9 eY false) := roundChannel 9 eY false .elems 0 9
abbrev chV : Channel (F P) (RoundMsg 9 eV false) := roundChannel 9 eV false .nothing 0 0
/-- The log-update channel the chunk row pulls (tail length 0, 89 event cells). -/
abbrev chL : Channel (F P) (LogTable.Msg 89) := LogTable.logChannel 0 89

/-- The log channel's name pieces as literals: `simp` does not evaluate `Nat.repr`, so name
distinctness against `"log:" ++ Nat.repr 0 ++ ":" ++ Nat.repr 89` needs these. -/
theorem repr0 : Nat.repr 0 = "0" := rfl
theorem repr89 : Nat.repr 89 = "89" := rfl

/-- The log-update table at tail length 0, 89 cells (8 absorbs per row). -/
def logRow : GeneralFormalCircuit (F P) (LogTable.RowIn 89) unit := LogTable.row 0 89 (by norm_num) (by norm_num)

theorem logRow_guar (c : RawChannel (F P)) (h : c ∈ logRow.channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [logRow, LogTable.row, LogTable.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem chunkRow_guar (c : RawChannel (F P))
    (h : c ∈ (chunkRow lab nP nO hlab).channelsWithGuarantees) :
    c = ch0.toRaw ∨ c = chY.toRaw ∨ c = chV.toRaw ∨ c = chL.toRaw ∨ c = bytes.channel.toRaw ∨
      c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [chunkRow, K3Chunk.chunkRow, K3Chunk.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-! ## Components -/

open Air.Flat.WitnessGeneration (Cell)

/-- A cell from the prover's hints for the chunk row (hint table `k3chunk`, 138 cells, one row). -/
def hc (j : ℕ) : Cell (F P) := .witness (.hintGet "k3chunk" 138 (.const 0) ⟨j % 138, Nat.mod_lt _ (by norm_num)⟩)

def hW (j : ℕ) : Word (Cell (F P)) := ⟨hc j, hc (j + 1)⟩
def hWs (o k : ℕ) : Vector (Word (Cell (F P))) k := Vector.ofFn fun i => hW (o + 2 * i.val)
def hE (j : ℕ) : E3.Ext (Cell (F P)) := ⟨hc j, hc (j + 1), hc (j + 2)⟩

/-- The cut-in cells from the hints 0..41, in `K3Cut` order: next 0, claim 1, eps 4, last 7,
rho 10 (8 cells), r 18, fac 19, dig 22 (8), cnt 30, tail 31 (10), tlen 41. -/
def hCut : K3Cut (Cell (F P)) :=
  ⟨hc 0, hE 1, hE 4, hE 7, hWs 10 4, hc 18, hE 19, hWs 22 4, hc 30,
    Vector.ofFn fun i : Fin 10 => hc (31 + i.val), hc 41⟩

/-- **The chunk row's cells**: the public part from the pulled fact, the rest from the 120 hints in
`In` order (`tools/k3_fixture.lean`'s `prover`): x 0..41, m0 42 (6), mY 48 (18), mV 66 (18),
n0 84, nY 86, nV 88, rho1 90 (8), rho2 98, rho3 106, eps 114 (3), beta 117 (3), the log update's
claimed result: digest 120 (8), tail 128 (10). -/
def chunkInputOf (m : Var (ChunkPub nP nO) (F P)) : In nP nO (Cell (F P)) :=
  ⟨⟨m.pub.commitment.map Slice.cell, m.pub.prompt.map Slice.cell, m.pub.output.map Slice.cell⟩,
    hCut, hWs 42 3, hWs 48 9, hWs 66 9, hW 84, hW 86, hW 88, hWs 90 4, hWs 98 4, hWs 106 4,
    hE 114, hE 117, ⟨hWs 120 4, Vector.ofFn fun i : Fin 10 => hc (128 + i.val)⟩, .multiplicity⟩

/-! ### Padding: a valid dummy tie

Padding rows run the row's constraints and pull like any other row (their emit has multiplicity
0), so the padding input must be a valid row whose three round facts the round rows can push:
`K3S.q3`'s three steps from the zero state (zero chain value, counter 0, zero claim, ε, last
challenge and factor, empty log: digest `logIV` = 0, no blocks, empty tail) on zero messages and
nonces, at the real label. The next chain values and the drawn ε, β are **computed by upstream's
`queryW` and `drawRound`** (inside `q3`'s step) at definition time. At label `1179798785` all three
steps return and β ≠ 0 (`tools/k3_export.lean` checks `padOk`). -/

/-- The sequence the chunk runs (`K3Chunk.cuts3`'s kinds, work bits and blocks). -/
def Q3 : Contract.SeqSpec :=
  q3 lab (fun k => [K3Chunk.k0, K3Chunk.kY, K3Chunk.kV].getD k K3Chunk.kV) (fun _ => 0)
    (fun k => [5, 9, 0].getD k 0)

def padS0 : K3S := ⟨0, OnBytes.zeroE, OnBytes.zeroE, OnBytes.zeroE, Fmt.zeroBytes 32, 0, OnBytes.zeroE, []⟩

/-- One step of the dummy tie on `n` zero words, nonce 0. -/
def padStep (k n : ℕ) (s : K3S) : Option K3S := (Q3 lab).step k s (List.replicate n 0, 0)

def padS1 : K3S := (padStep lab 0 3 padS0).getD padS0
def padS2 : K3S := (padStep lab 1 9 (padS1 lab)).getD padS0
def padS3 : K3S := (padStep lab 2 9 (padS2 lab)).getD padS0

/-- All three dummy steps return, and the drawn β is not 0. -/
def padOk : Bool :=
  (padStep lab 0 3 padS0).isSome && (padStep lab 1 9 (padS1 lab)).isSome &&
    (padStep lab 2 9 (padS2 lab)).isSome && (padS2 lab).last != OnBytes.zeroE

/-- The little-endian `u64` at word `k` of `b`. -/
def leWord (b : ByteArray) (k : ℕ) : ℕ :=
  (List.range 8).foldr (fun i acc => (b.get! (8 * k + i)).toNat + 256 * acc) 0

def wordOfNat (w : ℕ) : Word (F P) := ⟨((w % 2 ^ 32 : ℕ) : F P), ((w / 2 ^ 32 : ℕ) : F P)⟩
def rhoW (b : ByteArray) : Vector (Word (F P)) 4 := Vector.ofFn fun i => wordOfNat (leWord b i.val)
def extOf (e : OnBytes.E) : E3.Ext (F P) := ⟨(e.c0.toNat : F P), (e.c1.toNat : F P), (e.c2.toNat : F P)⟩

/-- The cut cells of a state with an empty log (digest `logIV`, no blocks, empty tail). -/
def cutEmpty (s : K3S) : K3Cut (F P) :=
  ⟨(s.next : F P), extOf s.claim, extOf s.eps, extOf s.last, rhoW s.rho, (s.r : F P), extOf s.fac,
    rhoW Contract.logIV, 0, Vector.replicate 10 0, 0⟩

/-- The dummy tie's log update from the empty log (digest `logIV`, empty tail): the closed blocks of
its 89 event cells absorbed, the rest as the new tail (as `tools/k3_fixture.lean`'s `logOf`). -/
def padLog : LogAppend.Out (F P) :=
  let ch := Log.chunks10 ((padS3 lab).ev.flatMap Ser.enc)
  let dig := ch.1.foldl (fun d b => Contract.stateHash (d ++ Log.cellBytes b)) Contract.logIV
  ⟨rhoW dig, Vector.ofFn fun j : Fin 10 => ((ch.2.getD j.val 0 : ℕ) : F P)⟩

def chunkPad : In nP nO (F P) :=
  ⟨⟨Vector.replicate _ 0, Vector.replicate nP 0, Vector.replicate nO 0⟩, cutEmpty padS0,
    Vector.replicate 3 ⟨0, 0⟩, Vector.replicate 9 ⟨0, 0⟩, Vector.replicate 9 ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩,
    ⟨0, 0⟩, rhoW (padS1 lab).rho, rhoW (padS2 lab).rho, rhoW (padS3 lab).rho, extOf (padS1 lab).eps,
    extOf (padS2 lab).last, padLog lab, 0⟩

def chunkComponent : Component (F P) where
  circuit := chunkRow lab nP nO hlab
  generation := .demand {
    trigger := .pull
    channel := chunkChannel lab nP nO
    input m := pure (chunkInputOf nP nO m)
    padding := chunkPad lab nP nO
  }

/-- A round row's cells, from the pulled round message. -/
def roundInputOf {n : ℕ} {e : Fmt.Entry} (m : Var (RoundMsg n e false) (F P)) :
    RoundFactD.RowIn n (Cell (F P)) :=
  ⟨Slice.cell m.r, m.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    m.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell m.nonce.lo, Slice.cell m.nonce.hi⟩, .multiplicity⟩

/-- The round rows' padding is the zero row (valid: `r = 0` gives `(r + 1) z = 1`; it pulls only
the hash chips and lookups, which answer any call). -/
def comp0 : Component (F P) where
  circuit := row0 lab hlab
  generation := .demand { trigger := .pull, channel := ch0, input m := pure (roundInputOf m) }

def compY : Component (F P) where
  circuit := rowY lab hlab
  generation := .demand { trigger := .pull, channel := chY, input m := pure (roundInputOf m) }

def compV : Component (F P) where
  circuit := rowV lab hlab
  generation := .demand { trigger := .pull, channel := chV, input m := pure (roundInputOf m) }

def compL : Component (F P) := LogTable.component 0 89 (by norm_num) (by norm_num)

/-! ## The verifier -/

/-- The chunk fact's guarantee: the forward `ChunkSpecR` for chunk 1 of `cuts3`. -/
abbrev Spec1 (c : ChunkPub nP nO (F P)) : Prop :=
  ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩ c

def verifier : Verifier.Program (F P) (ChunkPub nP nO) where
  main input := Verifier.pull (chunkChannel lab nP nO) input
  Spec input _ := Spec1 lab nP nO input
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

/-! ## The ensemble -/

def ensemble : Ensemble (F P) (ChunkPub nP nO) where
  tables := [chunkComponent lab nP nO hlab, comp0 lab hlab, compY lab hlab, compV lab hlab, compL,
    fComponent, gComponent, xComponent, bytes.component, byteXor.component]
  unique_names := by
    simp [circuit_norm, chunkComponent, chunkRow, K3Chunk.chunkRow, comp0, compY, compV, row0, rowY,
      rowV, RoundFactD.row, compL, LogTable.component, LogTable.row, repr0, repr89, e0, eY, eV, VerifiableInference.Desc.Part.MaskedSum.entry, fComponent,
      fRow, gComponent, Narrow.row, xComponent, xRow, bytes, byteXor]
  channels := [(chunkChannel lab nP nO).toRaw, ch0.toRaw, chY.toRaw, chV.toRaw, chL.toRaw,
    fChannel.toRaw, gChannel.toRaw, xChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw]
  unique_channel_names := by
    simp [circuit_norm, chunkChannel, roundChannel, LogTable.logChannel, repr0, repr89, e0, eY, eV,
      VerifiableInference.Desc.Part.MaskedSum.entry, fChannel, gChannel, xChannel, bytes, byteXor]
  verifier := verifier lab nP nO
  tables_channels := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases chunkRow_guar lab nP nO hlab c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [(chunkChannel lab nP nO).toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases row0_guar lab hlab c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [ch0.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases rowY_guar lab hlab c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [chY.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases rowV_guar lab hlab c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [chV.toRaw] := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
        tauto
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · rcases logRow_guar c hc with rfl | rfl | rfl <;> simp
      · have hc' : c ∈ [chL.toRaw] := hc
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

theorem R0 (h : 0 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[0]'h) =
      [(chunkChannel lab nP nO).toRaw] := rfl
theorem R1 (h : 1 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[1]'h) = [ch0.toRaw] := rfl
theorem R2 (h : 2 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[2]'h) = [chY.toRaw] := rfl
theorem R3 (h : 3 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[3]'h) = [chV.toRaw] := rfl
theorem R4 (h : 4 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[4]'h) = [chL.toRaw] := rfl
theorem R5 (h : 5 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[5]'h) = [fChannel.toRaw] := rfl
theorem R6 (h : 6 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[6]'h) = [gChannel.toRaw] := rfl
theorem R7 (h : 7 < (ensemble lab nP nO hlab).tables.length) :
    ChannelInterface.channelsWithRequirements ((ensemble lab nP nO hlab).tables[7]'h) = [xChannel.toRaw] := rfl

/-- **Ensemble soundness.** For any balance check: if a witness for the public chunk tuples
satisfies all table constraints and balances every channel, each public tuple
`(pub, digIn, digOut)` meets the forward `Compose.ChunkSpecR` for chunk 1 of `cuts3` (the tie's
three rounds, on `K3S.k3LogState`). -/
theorem ensemble_soundness (balance : Balance (F P)) :
    (ensemble lab nP nO hlab).Soundness balance (fun _ _ => True) (Spec1 lab nP nO) := by
  apply Ensemble.soundness_of_tableSoundness_and_specConsistency
  · apply Ensemble.tableSoundness_of_soundChannels
    refine ⟨[(chunkChannel lab nP nO).toRaw, ch0.toRaw, chY.toRaw, chV.toRaw, chL.toRaw,
      fChannel.toRaw, gChannel.toRaw, xChannel.toRaw, bytes.channel.toRaw, byteXor.channel.toRaw],
      List.Subset.refl _, ?_, ?_, ?_⟩
    · rw [Ensemble.channelsWithGuarantees_subset_iff]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [verifier_guar lab nP nO c hc]; simp
      · intro t ht
        simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro c hc
          rcases chunkRow_guar lab nP nO hlab c hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · intro c hc; rcases row0_guar lab hlab c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases rowY_guar lab hlab c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases rowV_guar lab hlab c hc with rfl | rfl | rfl <;> simp
        · intro c hc; rcases logRow_guar c hc with rfl | rfl | rfl <;> simp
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
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | omega
          | (simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             simp [circuit_norm] at hg
             done)
          | (simp only [R0, R1, R2, R3, R4, R5, R6, R7, List.mem_cons, List.not_mem_nil, or_false] at hr
             simp only [ensemble, List.getElem_cons_zero, List.getElem_cons_succ] at hg
             subst hr
             first
               | (rcases chunkRow_guar lab nP nO hlab _ hg with h | h | h | h | h | h | h)
               | (rcases row0_guar lab hlab _ hg with h | h | h)
               | (rcases rowY_guar lab hlab _ hg with h | h | h)
               | (rcases rowV_guar lab hlab _ hg with h | h | h)
               | (rcases logRow_guar _ hg with h | h | h)
               | (rcases NVertex.fRow_guar _ hg with h | h)
               | (rcases NVertex.gRow_guar _ hg with h | h)
               | (rcases NVertex.xRow_guar _ hg with h | h)
             all_goals
               have := congrArg RawChannel.name h
               simp [Channel.toRaw, Lookup.channel, chunkChannel, roundChannel, LogTable.logChannel, repr0, repr89, e0, eY, eV,
                 VerifiableInference.Desc.Part.MaskedSum.entry, fChannel, gChannel, xChannel, bytes,
                 byteXor] at this)
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact noReq
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  · intro _ _ _ t ht input data
    simp only [ensemble, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro witness h
    have hv := h.1
    simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hv
    exact hv

/-- **The K3 family's `ChunkSoundR`, given chunk 0's**: with this ensemble for chunk 1 (the tie's
rounds) and any ensemble `ens0` for chunk 0 (the empty start segment) that is sound for its own
`ChunkSpecR`, the two-chunk family of `cuts3` meets `Ledger.ChunkSoundR` (`Start`/`Finish` left
open, `True`, for the arm lemma to fix). -/
theorem chunkSoundR (ens0 : Ensemble (F P) (ChunkPub nP nO))
    (h0 : ∀ balance : Balance (F P), ens0.Soundness balance (fun _ _ => True)
      (ChunkSpecR k3LogState.rel (cuts3 lab) sb3 (fun _ _ => True) (fun _ _ => True) ⟨0, by decide⟩)) :
    Contract.Ledger.ChunkSoundR k3LogState.rel
      (fun i : Fin 2 => if i.val = 0 then ens0 else ensemble lab nP nO hlab) (cuts3 lab) sb3
      (fun _ _ => True) (fun _ _ => True) := by
  intro ⟨k, hk⟩ balance
  match k, hk with
  | 0, _ => exact h0 balance
  | 1, _ => exact ensemble_soundness lab nP nO hlab balance
  | k + 2, hk => exact absurd hk (by omega)

end FlashVerify.Pilot.K3Ensemble
