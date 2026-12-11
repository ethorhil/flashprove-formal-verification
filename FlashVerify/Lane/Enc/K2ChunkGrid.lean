import FlashVerify.Lane.Enc.K2ChunkLeafG3
import FlashVerify.Lane.Head.MerkleGrid.Ensemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! K2-Cg: the public leaf parameters and the RC-2 provider tables. No grid witness generator
is supplied here: soundness concerns arbitrary accepted traces. -/

namespace FlashVerify.Lane.Enc.K2Chunk

open FlashVerify.Contract FlashVerify.Narrow FlashVerify.Pilot
open FlashVerify.Lane.Enc.K2ChunkStep
open FlashVerify.Lane.Enc.K2ChunkLeafG3
open FlashVerify.Lane.Head.MerkleGrid
open FlashVerify.Lane.Head
open Air.Flat

/-- Pairing concatenates channel metadata; keep this equation at the gadget boundary. -/
theorem pair_channels {Lc T : ℕ} {A B : TypeMap} [ProvableType A] [ProvableType B]
    (L₁ : LeafG Lc T A) (L₂ : LeafG Lc T B) :
    (pairG L₁ L₂).circuit.channelsWithGuarantees =
      L₁.circuit.channelsWithGuarantees ++ L₂.circuit.channelsWithGuarantees := rfl

/-- One column pulls four XORs, its compression chain, digest bytes, and the grid. -/
theorem col_channels (sh : Fmt.Shape) (W s8 o op : ℕ)
    (h4 : 4 ≤ Leaf.L W s8) (h64 : 8 * Leaf.L W s8 < 2 ^ 64)
    (ho : o + 2 * W ≤ 319) (hop : op < 319) (cfg : Vector (F P) 32)
    (st : Vector (Word (F P)) 4) (ha : 2 ^ 23 < P) (hsa : sh.a = 22) :
    (K2ChunkLeafG.colG sh 22 3 20 W s8 h4 h64 319 o op ho hop cfg st ha hsa).circuit.channelsWithGuarantees =
      [xChannel.toRaw, xChannel.toRaw, xChannel.toRaw, xChannel.toRaw] ++
        ((List.ofFn fun _ : Fin (FlashVerify.Transcript.Call.nf (Leaf.L W s8 - 4) + 1) => fChannel.toRaw) ++
          (List.replicate 32 bytes.channel.toRaw ++ [(slotChannelOf 22 3 20).toRaw])) := rfl

/-- Public-file parameters of the three groups; shapes have their own leaf labels. -/
structure LeafParams where
  sh₁ : Fmt.Shape
  sh₂ : Fmt.Shape
  sh₃ : Fmt.Shape
  salt : ℕ
  cfg : Vector (F P) 32
  st₁ : Vector (Word (F P)) 4
  st₂ : Vector (Word (F P)) 4
  st₃ : Vector (Word (F P)) 4
  hsa₁ : sh₁.a = 22
  hsa₂ : sh₂.a = 22
  hsa₃ : sh₃.a = 22
  h4₁ : 4 ≤ Leaf.L 124 salt
  h64₁ : 8 * Leaf.L 124 salt < 2 ^ 64
  h4₂ : 4 ≤ Leaf.L 3 salt
  h64₂ : 8 * Leaf.L 3 salt < 2 ^ 64
  h4₃ : 4 ≤ Leaf.L 31 salt
  h64₃ : 8 * Leaf.L 31 salt < 2 ^ 64

namespace LeafParams

abbrev Own (p : LeafParams) := ColH3 22 20 p.salt 124 3 31 3

/-- The real three-group leaf gadget, with K2's 319-cell layout. -/
def gadget (p : LeafParams) : LeafG 319 3 p.Own :=
  K2.colG3K p.sh₁ p.sh₂ p.sh₃ 22 20 p.salt (by rw [RoundChannel.P_eq]; norm_num)
    p.hsa₁ p.hsa₂ p.hsa₃ p.cfg p.h4₁ p.h64₁ p.h4₂ p.h64₂ p.h4₃ p.h64₃ p.st₁ p.st₂ p.st₃

end LeafParams

set_option maxHeartbeats 4000000 in
/-- The leaf gadget only pulls the grid and the existing hash chips. -/
theorem leaf_guar (p : LeafParams) (c : RawChannel (F P))
    (h : c ∈ p.gadget.circuit.channelsWithGuarantees) :
    c = (slotChannelOf 22 3 20).toRaw ∨ c = fChannel.toRaw ∨ c = xChannel.toRaw ∨
      c = gChannel.toRaw ∨ c = byteXor.channel.toRaw ∨ c = bytes.channel.toRaw := by
  simp only [LeafParams.gadget, K2.colG3K, colG3, pair_channels, col_channels] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_ofFn, List.mem_replicate] at h
  aesop (config := { maxRuleApplications := 100 })

theorem leaf_req (p : LeafParams) : p.gadget.circuit.channelsWithRequirements = [] := rfl

variable (PublicIO : TypeMap) [ProvableType PublicIO] (balance : Balance (F P))

/-- Hash chips followed by the BLAKE2b vertex table. -/
def vertexBase : SoundEnsemble (F P) PublicIO balance :=
  ChipBase.base PublicIO balance
  |>.addChannel Slice.vertexChannel.toRaw (by
    rw [ChipBase.base_channels]
    simp [Slice.vertexChannel, bytes, byteXor, Channel.toRaw, Lookup.channel,
      xChannel, fChannel, gChannel])
  |>.addTable Slice.vertexComponent
    (fun c hc => by
      show c ∈ (ChipBase.base PublicIO balance).finished
      rw [ChipBase.base_finished]
      have hc' : c ∈ [bytes.channel.toRaw, byteXor.channel.toRaw] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
      tauto)
    (fun c hc => by
      change c ∈ [Slice.vertexChannel.toRaw] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., ?_⟩
      change Slice.vertexChannel.toRaw ∉ (ChipBase.base PublicIO balance).finished
      rw [ChipBase.base_finished]
      simp [Slice.vertexChannel, bytes, byteXor, Channel.toRaw, Lookup.channel,
        xChannel, fChannel, gChannel])
    (by
      show _ ∉ (ChipBase.base PublicIO balance).tables.map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor])
  |>.markFinished Slice.vertexChannel.toRaw (List.mem_cons_self ..)

/-- RC-2's K2 grid: one slot per row, 22 position bits, three roots, depth 20. -/
def gridBase : SoundEnsemble (F P) PublicIO balance :=
  vertexBase PublicIO balance
  |>.addChannel (slotChannelOf 22 3 20).toRaw (by
    change _ ∉ (Slice.vertexChannel.toRaw :: (ChipBase.base PublicIO balance).channels).map _
    rw [ChipBase.base_channels]
    simp [slotChannelOf, forestChannelP, Slice.vertexChannel, bytes, byteXor, Channel.toRaw,
      Lookup.channel, xChannel, fChannel, gChannel])
  |>.addTable (gridCompT 22 3 20 pow22 three_lt_P (by decide))
    (fun c hc => by
      rw [grid_guar 22 3 20 pow22 three_lt_P (by decide) c hc]
      exact List.mem_cons_self ..)
    (fun c hc => by
      obtain rfl := grid_req 22 3 20 pow22 three_lt_P (by decide) c hc
      refine ⟨List.mem_cons_self .., ?_⟩
      change _ ∉ Slice.vertexChannel.toRaw :: (ChipBase.base PublicIO balance).finished
      rw [ChipBase.base_finished]
      simp [slotChannelOf, forestChannelP, Slice.vertexChannel, bytes, byteXor, Channel.toRaw,
        Lookup.channel, xChannel, fChannel, gChannel])
    (by
      show _ ∉ (vertexBase PublicIO balance).tables.map _
      change _ ∉ (Slice.vertexComponent :: (ChipBase.base PublicIO balance).tables).map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor, gridCompT, rowC])
  |>.markFinished (slotChannelOf 22 3 20).toRaw (List.mem_cons_self ..)

theorem gridBase_finished : (gridBase PublicIO balance).finished =
    (slotChannelOf 22 3 20).toRaw :: Slice.vertexChannel.toRaw ::
      (ChipBase.base PublicIO balance).finished := rfl

theorem gridBase_channels : (gridBase PublicIO balance).channels =
    (slotChannelOf 22 3 20).toRaw :: Slice.vertexChannel.toRaw ::
      (ChipBase.base PublicIO balance).channels := rfl

theorem gridBase_tables : (gridBase PublicIO balance).tables =
    gridCompT 22 3 20 pow22 three_lt_P (by decide) :: Slice.vertexComponent ::
      (ChipBase.base PublicIO balance).tables := rfl

end FlashVerify.Lane.Enc.K2Chunk
