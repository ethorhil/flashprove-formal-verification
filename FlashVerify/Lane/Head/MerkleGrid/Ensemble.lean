import FlashVerify.Lane.Head.MerkleGrid.ReaderB
import FlashVerify.Lane.Head.MerkleGrid.GenInput
import FlashVerify.Pilot.ChipBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2b (2): the Merkle grid as a CLean table, in an ensemble with a tree reader

Card RC-2 stage 2b (Head lane).

* `gridComp a` (the **grid table**): one `SlotRow 1 a 1 a` per row (one slot per row, route B's
  default), circuit `rowC`. It pulls one `vertex` fact per level from the existing BLAKE2b vertex
  table (`Slice.vertexComponent`, channel `Slice.vertexChannel`) and pushes its slot's 1-slot opening
  `slotMsg 0` (and, at `N = 1`, the same message as `msg`) on `slotChannelOf a 1 a`
  (= `forestChannelP 1 a 1 a`), whose requirement is `ForestGTP` (`pushOne`, `push`).
* `readerComp` (RC-2 2b's route-B tree reader, `treeBC`): pulls `N` one-slot openings.
* `ens` (a `SoundEnsemble` on FlashProve's hash chips, `ChipBase.base`): chips, then the vertex
  table (finished), the grid table (`slotChannelOf` finished), the reader.
* `ens_opened` (**soundness**): in every witness the ensemble accepts (constraints, interactions fit,
  balance), every reader row gives RC-1's `SlotsOK` and `TreeOpened` with real Merkle openings
  (`TreeOpened.forest = ForestGTP`), or a `Blake2bCollision` (through `joinFB` and the premise
  `VertexCollision → Blake2bCollision`).
* Instances: `ens13`/`opened13B` (depth 13, 2 slots) and `ens23`/`opened23B` (depth 23, 3 slots).
* K2's shape: `k2_opened` (a grid row at `T = 3` backs a `LeafCol`-shaped 1-slot pull) and its cells.

Witness generation (RC-2W): the grid table answers each pulled opening with a full honest row
(`gridInput`: the parents from the prover's hint, `MerkleGrid/GenInput.lean`, `Gen.lean`); the
reader here answers no demand (its rows come from the consumer's chunk; `Harness.lean` has a reader
table whose rows come from a hint).
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Lane.Head.RoundChannel (SlotsOK TreeOpened baOf cfgF omsg)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## The grid table -/

/-- A grid row's message cells only (configuration, roots, bits, leaf, path), the push multiplicity,
zeros elsewhere: the stage-2b stand-in, superseded by `gridInput` (RC-2W), which also fills the
parents (from the prover's hint), the selector and `en`. -/
def gridCells {a T d : ℕ} (m : Var (OMsgP 1 a T d) (F P)) : SlotRow 1 a T d (Cell (F P)) :=
  ⟨cl m.base.cfg, m.base.R.map cl,
    #v[⟨cl m.base.b[0], cl m.base.lf[0], m.paths[0].map cl, zc (ProvableVector (fields 32) d)⟩],
    zc _, zc _, zc _, 0, 0, #v[.multiplicity]⟩

/-- **The grid table** at any shape: one slot per row, `T` trees of depth `d`, positions of `a` bits
(`2^a < P`, `T < P`, `d ≤ a`). It pushes `slotChannelOf a T d`. Its rows answer the pullers'
1-slot openings (RC-2W): `gridInput` fills a row from the message and the prover's hint tables
`hintN a T d`, `hintRow a T d` (`MerkleGrid/GenInput.lean`; the rows are `Gen.gridHintRows`). -/
def gridCompT (a T d : ℕ) (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) : Component (F P) where
  circuit := rowC 1 a T d ha hT hd
  generation := .demand {
    trigger := .pull
    channel := slotChannelOf a T d
    input m := gridInput m
  }

/-- **The grid table** for tree reads: one slot per row, one tree of depth `a`. -/
def gridComp (a : ℕ) (ha : 2 ^ a < P) : Component (F P) := gridCompT a 1 a ha one_lt_P le_rfl

/-! ## The reader table -/

section Comps
variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

/-- **The reader table** (rows come from the consumer: it answers no demand). -/
def readerComp : Component (F P) where
  circuit := treeBC sh s8 key nb N sw cv h4 h64 ha
  generation := .demand {
    trigger := .push
    channel := slotChannelOf sh.a 1 sh.a
    guard _ := .false
    input _ := pure (zc _)
  }

end Comps

/-! ## Channel lists -/

/-- The grid row's only guarantee channel is the vertex channel. -/
theorem grid_guar (a T d : ℕ) (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) (c : RawChannel (F P))
    (h : c ∈ (gridCompT a T d ha hT hd).circuit.channelsWithGuarantees) :
    c = Slice.vertexChannel.toRaw := by
  revert h
  simp only [gridCompT, rowC, rowElaborated, slotElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- At one slot per row both of the grid row's pushes are on `slotChannelOf a 1 a`. -/
theorem grid_req (a T d : ℕ) (ha : 2 ^ a < P) (hT : T < P) (hd : d ≤ a) (c : RawChannel (F P))
    (h : c ∈ (gridCompT a T d ha hT hd).circuit.channelsWithRequirements) :
    c = (slotChannelOf a T d).toRaw := by
  rw [show (gridCompT a T d ha hT hd).circuit.channelsWithRequirements =
    [(slotChannelOf a T d).toRaw, (slotChannelOf a T d).toRaw] from rfl] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
  exact h

section Guar
variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

/-- The reader's guarantee channels: its one-slot pulls and FlashProve's hash chips. -/
theorem reader_guar (c : RawChannel (F P))
    (h : c ∈ (readerComp sh s8 key nb N sw cv h4 h64 ha).circuit.channelsWithGuarantees) :
    c = (slotChannelOf sh.a 1 sh.a).toRaw ∨ c = fChannel.toRaw ∨ c = xChannel.toRaw ∨
      c = gChannel.toRaw ∨ c = byteXor.channel.toRaw ∨ c = bytes.channel.toRaw := by
  simp only [readerComp, treeBC, treeBElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_append, List.mem_replicate, List.mem_cons,
    List.not_mem_nil] at h
  aesop

theorem reader_req :
    (readerComp sh s8 key nb N sw cv h4 h64 ha).circuit.channelsWithRequirements = [] := rfl

end Guar

/-! ## The ensemble -/

section Ens
variable (balance : Balance (F P))

theorem vertex_fresh : (Slice.vertexChannel (p := P)).toRaw.name ∉
    (ChipBase.base unit balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels]
  simp [Slice.vertexChannel, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel,
    gChannel]

/-- **Stage 1**: the chips and the BLAKE2b vertex table, `vertex` finished. -/
def ensV : SoundEnsemble (F P) unit balance :=
  ChipBase.base unit balance
  |>.addChannel Slice.vertexChannel.toRaw (vertex_fresh balance)
  |>.addTable Slice.vertexComponent
    (fun c hc => by
      show c ∈ (ChipBase.base unit balance).finished
      rw [ChipBase.base_finished]
      have hc' : c ∈ [bytes.channel.toRaw, byteXor.channel.toRaw] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc' ⊢
      tauto)
    (fun c hc => by
      rw [show (Slice.vertexComponent (p := P)).circuit.channelsWithRequirements =
        [Slice.vertexChannel.toRaw] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => vertex_fresh balance
        (List.mem_map.mpr ⟨_, (ChipBase.base unit balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (ChipBase.base unit balance).tables.map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor])
  |>.markFinished Slice.vertexChannel.toRaw (List.mem_cons_self ..)

theorem ensV_channels : (ensV balance).channels =
    Slice.vertexChannel.toRaw :: (ChipBase.base unit balance).channels := rfl
theorem ensV_finished : (ensV balance).finished =
    Slice.vertexChannel.toRaw :: (ChipBase.base unit balance).finished := rfl
theorem ensV_tables : (ensV balance).tables =
    Slice.vertexComponent :: (ChipBase.base unit balance).tables := rfl

variable (a : ℕ) (hpa : 2 ^ a < P)

theorem slot_fresh : (slotChannelOf a 1 a).toRaw.name ∉ (ensV balance).channels.map (·.name) := by
  rw [ensV_channels, ChipBase.base_channels]
  simp [slotChannelOf, forestChannelP, Slice.vertexChannel, bytes, byteXor, Channel.toRaw,
    Lookup.channel, xChannel, fChannel, gChannel]

/-- **Stage 2**: the grid table on top, `openP` (its 1-slot channel) finished. -/
def ensG : SoundEnsemble (F P) unit balance :=
  ensV balance
  |>.addChannel (slotChannelOf a 1 a).toRaw (slot_fresh balance a)
  |>.addTable (gridComp a hpa)
    (fun c hc => by
      show c ∈ (ensV balance).finished
      rw [grid_guar a 1 a hpa one_lt_P le_rfl c hc, ensV_finished]
      exact List.mem_cons_self ..)
    (fun c hc => by
      obtain rfl := grid_req a 1 a hpa one_lt_P le_rfl c hc
      refine ⟨List.mem_cons_self .., fun h => slot_fresh balance a
        (List.mem_map.mpr ⟨_, (ensV balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (ensV balance).tables.map _
      rw [ensV_tables]
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor, gridComp, gridCompT, rowC])
  |>.markFinished (slotChannelOf a 1 a).toRaw (List.mem_cons_self ..)

theorem ensG_finished : (ensG balance a hpa).finished =
    (slotChannelOf a 1 a).toRaw :: (ensV balance).finished := rfl
theorem ensG_tables : (ensG balance a hpa).tables =
    gridComp a hpa :: (ensV balance).tables := rfl

end Ens

section EnsR
variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
  (hpa : 2 ^ sh.a < P) (balance : Balance (F P))

/-- **The ensemble**: FlashProve's hash chips, the BLAKE2b vertex table, the grid table (one slot
per row, pushing `slotChannelOf sh.a 1 sh.a`) and the route-B tree reader (pulling it). -/
def ens : SoundEnsemble (F P) unit balance :=
  ensG balance sh.a hpa
  |>.addTable (readerComp sh s8 key nb N sw cv h4 h64 ha)
    (fun c hc => by
      show c ∈ (ensG balance sh.a hpa).finished
      rw [ensG_finished, ensV_finished, ChipBase.base_finished]
      rcases reader_guar sh s8 key nb N sw cv h4 h64 ha c hc with h | h | h | h | h | h <;>
        rw [h] <;> simp)
    (fun c hc => by rw [reader_req] at hc; simp at hc)
    (by
      show _ ∉ (ensG balance sh.a hpa).tables.map _
      rw [ensG_tables, ensV_tables]
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor, gridComp, gridCompT, rowC, readerComp,
        treeBC])

theorem ens_tables : (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).tables =
    [readerComp sh s8 key nb N sw cv h4 h64 ha, gridComp sh.a hpa, Slice.vertexComponent,
      fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- What a reader row gives: RC-1's `SlotsOK ∧ TreeOpened` for its joined message, or the
collision. -/
def Opened (Coll : Prop) (i : JIn sh.W s8 sh.a nb N (F P)) : Prop :=
  (SlotsOK key sh.a (i.t.dp.toList.map posOf) i.t.slots.toList ∧
    TreeOpened (baOf cv) (wordsBA sw.toList) (digestOf i.t.root) sh i.t.slots
      (fun j => wordsBA ((i.t.salts[j]).toList.map wordOf)) (omsg (cfgF cv) i.t)) ∨ Coll

/-- **Ensemble soundness (RC-2 2b).** For any balance check: in every witness the ensemble accepts
(constraints hold, interactions fit, every channel balances), every row of the reader table gives
`TreeOpened` with real Merkle openings (`ForestGTP` of the joined message: one valuation under the
vertex hash, backed by the grid rows' hashes, which the vertex table checks) and RC-1's `SlotsOK`, or
a `Blake2bCollision` (`joinFB`, from `hB : VertexCollision → Blake2bCollision`). -/
theorem ens_opened {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision) (hN : N < P) (han : sh.a ≤ nb)
    (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (witness : EnsembleWitness (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance)
    (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerComp sh s8 key nb N sw cv h4 h64 ha)
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh s8 key nb N sw cv Blake2bCollision
      ((readerComp sh s8 key nb N sw cv h4 h64 ha).rowInput (table.environment row)) := by
  have hts := Ensemble.tableSoundness_of_soundChannels (balance := balance)
    ⟨_, (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).finished_subset,
      (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).soundChannels⟩
  have hasm : witness.Assumptions := by
    refine Ensemble.assumptions_of_assumptionsConsistency (Assumptions := fun _ _ => True)
      (fun _ _ _ comp hc _ _ => ?_) witness trivial
    have hc' : comp ∈ (ens sh s8 key nb N sw cv h4 h64 ha hpa balance).tables := hc
    rw [ens_tables] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hspec := (hts witness hasm hcon hfit hbal).2 table ht row hrow
  rw [hcomp] at hspec
  exact treeB_sound hB hN han hnb hA hkey _ hspec

end EnsR

/-! ## Instances: depth 13 (2 slots) and depth 23 (3 slots), one slot per row -/

/-- **Depth 13, a 2-slot reader, one grid slot per row.** -/
def ens13 (sw : Vector UInt64 4) (cv : Vector UInt8 32) (balance : Balance (F P)) :
    SoundEnsemble (F P) unit balance :=
  ens sh13 2 0 13 2 sw cv (by decide) (by decide) (by decide) pow13 balance

theorem opened13B {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision)
    (sw : Vector UInt64 4) (cv : Vector UInt8 32) (balance : Balance (F P))
    (witness : EnsembleWitness (ens13 sw cv balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance) (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerComp sh13 2 0 13 2 sw cv (by decide) (by decide) (by decide))
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh13 2 0 13 2 sw cv Blake2bCollision
      ((readerComp sh13 2 0 13 2 sw cv (by decide) (by decide) (by decide)).rowInput
        (table.environment row)) :=
  ens_opened sh13 2 0 13 2 sw cv _ _ _ pow13 balance hB (by rw [RoundChannel.P_eq]; norm_num) le_rfl
    pow13 (by rw [RoundChannel.P_eq]; simp only [sh13]; norm_num) (by rw [RoundChannel.P_eq]; norm_num)
    witness hcon hfit hbal table ht hcomp row hrow

/-- **Depth 23, a 3-slot reader, one grid slot per row.** -/
def ens23 (sw : Vector UInt64 4) (cv : Vector UInt8 32) (balance : Balance (F P)) :
    SoundEnsemble (F P) unit balance :=
  ens sh23 2 0 23 3 sw cv (by decide) (by decide) (by decide) pow23 balance

theorem opened23B {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision)
    (sw : Vector UInt64 4) (cv : Vector UInt8 32) (balance : Balance (F P))
    (witness : EnsembleWitness (ens23 sw cv balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance) (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerComp sh23 2 0 23 3 sw cv (by decide) (by decide) (by decide))
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh23 2 0 23 3 sw cv Blake2bCollision
      ((readerComp sh23 2 0 23 3 sw cv (by decide) (by decide) (by decide)).rowInput
        (table.environment row)) :=
  ens_opened sh23 2 0 23 3 sw cv _ _ _ pow23 balance hB (by rw [RoundChannel.P_eq]; norm_num) le_rfl
    pow23 (by rw [RoundChannel.P_eq]; simp only [sh23]; norm_num) (by rw [RoundChannel.P_eq]; norm_num)
    witness hcon hfit hbal table ht hcomp row hrow

/-! ## K2's shape: `T = 3` roots in one message, a `LeafCol`-shaped puller

Enc-K12's `K2ChunkLeaf.LeafCol` pulls `forestChannelP 1 a T d` with the message
`⟨⟨cfg, #v[b], #v[lf], R⟩, #v[path]⟩` (its own cells; `R` the step's `T = 3` roots). A grid row
`SlotRow 1 a 3 d` pushes exactly that shape (`slotMsg 0`) on `slotChannelOf a 3 d`, the same
channel. So K2 plugs in by adding `gridComp`'s `T = 3` version: the pulled message gets `ForestGTP`
from the row (`k2_opened`), which is the forest half of `K2ChunkLeafG.Bound`. -/

/-- The grid's 1-slot channel at K2's shape is the channel `LeafCol` pulls. -/
theorem k2_channel (a d : ℕ) : slotChannelOf a 3 d = forestChannelP 1 a 3 d := rfl

/-- **A grid row backs a `LeafCol`-shaped pull** (K2's shape, `T = 3`): a gadget row whose spec holds
and which pushes its slot (`mults[0] ≠ 0`), with the puller's message (configuration, bits, leaf,
the 3 roots, path) equal to the row's `slotMsg 0`, gives that message `ForestGTP`. -/
theorem k2_opened (a d : ℕ) (hd : d ≤ a) (G : SlotRowGadget 1 a 3 d) (r : SlotRow 1 a 3 d (F P))
    (data : ProverData (F P)) (hG : G.circuit.Spec r () data) (hm : r.mults[0] ≠ 0)
    (cfg : Vector (F P) 32) (b : Vector (F P) a) (lf : Vector (F P) 32)
    (R : ProvableVector (fields 32) 3 (F P)) (path : ProvableVector (fields 32) d (F P))
    (hbal : (⟨⟨cfg, #v[b], #v[lf], R⟩, #v[path]⟩ : OMsgP 1 a 3 d (F P)) = r.slotMsg 0) :
    ForestGTP d (⟨⟨cfg, #v[b], #v[lf], R⟩, #v[path]⟩ : OMsgP 1 a 3 d (F P)) := by
  rw [hbal]
  exact pushOne 1 a 3 d r 0 hd (G.sound r () data hG) hm

/-- K2-like depth (`d = 20`, `a = 22`: tree number above bit 20, `T = 3`). -/
theorem pow22 : 2 ^ 22 < P := by rw [RoundChannel.P_eq]; norm_num
theorem three_lt_P : 3 < P := by rw [RoundChannel.P_eq]; norm_num

/-- The grid row's gadget at K2's shape: one slot, 3 trees, depth 20, 22 position bits. -/
def gK2 : SlotRowGadget 1 22 3 20 := gadget 1 22 3 20 pow22 three_lt_P (by decide)

/-- A one-slot row at K2's shape: 1512 cells (75.6 per level; 2847 with the cursor, before 2b). -/
theorem cellsK2 : ProvableType.size (SlotRow 1 22 3 20) = 1512 := rfl

end FlashVerify.Lane.Head.MerkleGrid
