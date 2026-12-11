import FlashVerify.Lane.Enc.K1ChunkStep
import FlashVerify.Lane.Enc.K1ChunkRound
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase
import FlashVerify.Lane.Prep.KindEntries

/-!
# K1-C: the K1 chunk ensemble at the stored instance `proof:c1:l0:p1` and `chunkSoundR`

The instance is the proof file's first K1 send (`fixtures/k1/payload.json`, the only stored K1
payload; variant C, first segment opening — the part-level sequence is the same for every variant):
* `SEND seed`: 64 message bytes (2 roots, 8 words), 31 drawn elements, one seed (`drawNZ = 1`), kind
  `seeds`, `(wordsAtMost e .seeds + 3) / 4 = 144` verifier blocks;
* `SEND answer`: 96 message bytes (4 answers, 12 words), nothing drawn, kind `nothing`, 0 blocks.
The entries are the proof plan's entry catalogue's first two (`e1_tie`, `e2_tie`, by `rfl`), and the
sizes are tied to them by `rfl`/`decide` (`sizes_tie`, `K1_tie`, `K2_tie`); nothing is unrolled.

The ensemble: the hash chips (`ChipBase.base`), the `SEND seed` round-fact row (`rowS`, kind
`seeds`), the `SEND answer` round-fact row (`RoundFactD.row`, kind `nothing`), and the kind's VM
(`K1Chunk.kind` with the BLAKE2b cut digest `CutDigest.blake2b`, `H = stateHashI`).

* `ensemble_soundness`: at every balance check, every public tuple meets `ChunkSpecR` for chunk 0.
* `chunkSoundR`: the ledger's `ChunkSoundR` entry.
Both hold for any decision `dec` and send circuit `SC` with `SendTie` (its soundness: `sendP … =
some`); `K1ChunkSend` instantiates them with `Send.circuit` (`ensemble_soundnessS`, `chunkSoundRS`).
-/

namespace FlashVerify.Lane.Enc.K1Chunk.Inst

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind entryComp stepComp exitComp
  entryRow stepRow exitRow chain)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## The instance's sizes, tied to the plan -/

/-- `SEND seed` at `proof:c1:l0:p1`. -/
abbrev e1 : Fmt.Entry := ⟨"SEND seed", 1, 0, 64, 2, 0, 31, 1, 0, 0, 0, 0⟩
/-- `SEND answer` at `proof:c1:l0:p1`. -/
abbrev e2 : Fmt.Entry := ⟨"SEND answer", 1, 0, 96, 0, 4, 0, 0, 0, 0, 0, 0⟩

theorem e1_tie : e1 = Lane.Prep.Kinds.proofEntryCatalogue[0]! := rfl
theorem e2_tie : e2 = Lane.Prep.Kinds.proofEntryCatalogue[1]! := rfl

/-- Root words, answers, answer words: the entries' byte and answer counts. -/
theorem sizes_tie : 8 * 8 = e1.msg ∧ 4 = e2.answers ∧ 12 * 8 = e2.msg ∧ 12 = 3 * 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The seed round's verifier blocks, as upstream's `Fmt.step` asks for them. -/
theorem K1_tie : (Fmt.wordsAtMost e1 .seeds + 3) / 4 = 144 := by decide
theorem K2_tie : (Fmt.wordsAtMost e2 .nothing + 3) / 4 = 0 := by decide

theorem size_eq : ProvableType.size (K1Cells 8 e1 12) = 142 := rfl

instance : NeZero (ProvableType.size (K1Cells 8 e1 12)) := ⟨by rw [size_eq]; norm_num⟩

theorem size2 : 2 ≤ ProvableType.size (K1Cells 8 e1 12) := by rw [size_eq]; norm_num
theorem sizeL : 8 * (ProvableType.size (K1Cells 8 e1 12) + 2) < 2 ^ 64 := by rw [size_eq]; norm_num

/-- The cut-digest gadget on the K1 cut cells, today's hash. -/
def gadget : CutDigest.Gadget stateHashI (K1Cells 8 e1 12) := CutDigest.blake2b (K1Cells 8 e1 12) size2 sizeL

/-- **The cut digest's guarantees**: only `bytes`, `xor64` and `blake2b_f`. -/
theorem gChans {ch : RawChannel (F P)} (h : ch ∈ (gadget).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadget, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadget_names : ∀ ch ∈ (gadget).circuit.channelsWithGuarantees ++ (gadget).circuit.channelsWithRequirements,
    ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-! ## The round-fact rows -/

variable (lab : ℕ) (hlab : lab < 2 ^ 48)

/-- `SEND seed`: 8 message words, kind `seeds`, 144 verifier blocks, 31 elements, the last not 0. -/
def rowSeed : GeneralFormalCircuit (F P) (RoundFactD.RowIn 8) unit :=
  rowS 8 lab 0 144 e1 (by norm_num) (Or.inl rfl) hlab rfl rfl rfl (by decide) (by decide)

/-- `SEND answer`: 12 message words, kind `nothing`, no blocks, nothing drawn. -/
def rowAns : GeneralFormalCircuit (F P) (RoundFactD.RowIn 12) unit :=
  RoundFactD.row 12 lab .nothing 0 0 e2 (by norm_num) (Or.inl rfl) hlab (Or.inr rfl) rfl rfl
    (by decide) (by decide) (by decide) (by decide)

theorem rowSeed_guar (c : RawChannel (F P)) (h : c ∈ (rowSeed lab hlab).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowSeed, rowS, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem rowAns_guar (c : RawChannel (F P)) (h : c ∈ (rowAns lab hlab).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowAns, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The round channels the step row pulls. -/
abbrev ch1 : Channel (F P) (RoundMsg 8 e1 false) := roundChannel 8 e1 false .seeds 0 144
abbrev ch2 : Channel (F P) (RoundMsg 12 e2 false) := roundChannel 12 e2 false .nothing 0 0

/-- A round row's cells, from the pulled round message. -/
def roundInputOf {n : ℕ} {e : Fmt.Entry} (m : Var (RoundMsg n e false) (F P)) :
    RoundFactD.RowIn n (Cell (F P)) :=
  ⟨Slice.cell m.r, m.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    m.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell m.nonce.lo, Slice.cell m.nonce.hi⟩, .multiplicity⟩

def compSeed : Component (F P) where
  circuit := rowSeed lab hlab
  generation := .demand { trigger := .pull, channel := ch1, input m := pure (roundInputOf m) }

def compAns : Component (F P) where
  circuit := rowAns lab hlab
  generation := .demand { trigger := .pull, channel := ch2, input m := pure (roundInputOf m) }

/-! ## The kind at the instance -/

theorem hE : 0 < e1.drawE := by decide

/-! ## The send circuit (a parameter standing for K1-1's `Send.circuit`)

`SC` takes the seed round's drawn elements and the answer words (`SendIn`); its soundness is
`SendTie` (⇒ `sendP … = some`). Its lookups must be on the chips (`hSCg`); it pushes nothing (`hSCr`).
The instance is `K1ChunkSend.adapt` (K1-1e's `Send.circuit` behind the limb adapter). -/

variable (r0 : ℕ) (hr : r0 + 1 < 2 ^ 48) (dec : Fmt.RoundView → Fmt.RoundView → Bool)
  (SC : GeneralFormalCircuit (F P) (SendIn e1 12) unit) (hSA : ∀ x d, SC.Assumptions x d)
  (hSC : SendTie e1 4 12 hE SC dec)
  (hSCg : ∀ c ∈ SC.channelsWithGuarantees, c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw)
  (hSCr : SC.channelsWithRequirements = []) (nP nO : ℕ)
  (stepPad : StepIn (K1Cells 8 e1 12) (SH 8 e1 e2 12) (F P)) (entryPad : EnIn (K1Cells 8 e1 12) (F P))
  (exitPad : ExIn (K1Cells 8 e1 12) unit (F P))

/-- **The K1 chunk kind at `proof:c1:l0:p1`.** -/
abbrev kindI : Kind nP nO (R1 8 e1 4 12).toR (cuts1 lab r0 8 e1 e2 144 4 dec) (sb1 8 e1 4 12)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K1Cells 8 e1 12) (R1 8 e1 4 12).toR.Rel 2 1
    chainName :=
  kind lab r0 8 e1 e2 144 4 12 hE SC hSA dec gadget rfl gadget_names hlab hr rfl rfl rfl rfl rfl rfl hSC
    (fun ch h => by
      rcases List.mem_append.mp h with h | h
      · rcases hSCg ch h with rfl | rfl | rfl <;>
          simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
      · rw [hSCr] at h; simp at h)
    stepPad entryPad exitPad

/-! ## The ensemble -/

variable (balance : Balance (F P))

abbrev rc1 : RawChannel (F P) := (ch1).toRaw
abbrev rc2 : RawChannel (F P) := (ch2).toRaw

theorem rc1_fresh : (rc1).name ∉ (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels]
  simp [rc1, ch1, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel,
    gChannel]

/-- The chips and the `SEND seed` round-fact row, `round:SEND seed` finished. -/
def below1 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  ChipBase.base (ChunkPub nP nO) balance
  |>.addChannel rc1 (rc1_fresh nP nO balance)
  |>.addTable (compSeed lab hlab)
    (fun c hc => by
      show c ∈ (ChipBase.base (ChunkPub nP nO) balance).finished
      rw [ChipBase.base_finished]
      rcases rowSeed_guar lab hlab c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (compSeed lab hlab).circuit.channelsWithRequirements = [rc1] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => rc1_fresh nP nO balance
        (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (ChipBase.base (ChunkPub nP nO) balance).tables.map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        compSeed, rowSeed, rowS, bytes, byteXor])
  |>.markFinished rc1 (List.mem_cons_self ..)

theorem below1_channels : (below1 lab hlab nP nO balance).channels =
    rc1 :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below1_finished : (below1 lab hlab nP nO balance).finished =
    rc1 :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below1_tables : (below1 lab hlab nP nO balance).tables =
    compSeed lab hlab :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

theorem rc2_fresh : (rc2).name ∉ (below1 lab hlab nP nO balance).channels.map (·.name) := by
  rw [below1_channels, ChipBase.base_channels]
  simp [rc1, rc2, ch1, ch2, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel,
    fChannel, gChannel]

/-- Plus the `SEND answer` round-fact row, `round:SEND answer` finished. -/
def below : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  below1 lab hlab nP nO balance
  |>.addChannel rc2 (rc2_fresh lab hlab nP nO balance)
  |>.addTable (compAns lab hlab)
    (fun c hc => by
      show c ∈ (below1 lab hlab nP nO balance).finished
      rw [below1_finished, ChipBase.base_finished]
      rcases rowAns_guar lab hlab c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (compAns lab hlab).circuit.channelsWithRequirements = [rc2] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => rc2_fresh lab hlab nP nO balance
        (List.mem_map.mpr ⟨_, (below1 lab hlab nP nO balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (below1 lab hlab nP nO balance).tables.map _
      rw [below1_tables]
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        compSeed, rowSeed, rowS, compAns, rowAns, RoundFactD.row, bytes, byteXor])
  |>.markFinished rc2 (List.mem_cons_self ..)

theorem below_channels : (below lab hlab nP nO balance).channels =
    rc2 :: rc1 :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below_finished : (below lab hlab nP nO balance).finished =
    rc2 :: rc1 :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below_tables : (below lab hlab nP nO balance).tables =
    compAns lab hlab :: compSeed lab hlab :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

theorem fresh : (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.channel.name ∉
    (below lab hlab nP nO balance).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, chain]
  simp [chainName, rc1, rc2, ch1, ch2, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel,
    xChannel, fChannel, gChannel]

theorem notFin : (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.channel.toRaw ∉
    (below lab hlab nP nO balance).finished :=
  fun h => fresh lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad balance
    (List.mem_map.mpr ⟨_, (below lab hlab nP nO balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (below lab hlab nP nO balance).finished := by
  rw [below_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.tables ++
    (below lab hlab nP nO balance).tables =
    [(kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).entryC,
      (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).stepC,
      (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).exitC, compAns lab hlab,
      compSeed lab hlab, fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- **The K1 chunk ensemble**: the chips, the two round-fact rows, the kind's VM (entry, step, exit,
chain `chain:k1`; the verifier pushes `(0, digIn)` and pulls `(3, digOut)`). -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab hlab nP nO balance).addVm (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm
    (fresh lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := k1Q lab r0 8 e1 e2 144 4 dec) (R1 8 e1 4 12).toR
              gadget).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab hlab nP nO balance (gChans (std_entry_guar (Q := k1Q lab r0 8 e1 e2 144 4 dec)
              (R1 8 e1 4 12).toR gadget ch h2)))
        · refine List.mem_cons_of_mem _ ?_
          rcases step_guar lab r0 8 e1 e2 144 12 hE SC hSA ch h with h' | h' | h'
          · rw [h', below_finished]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [h', below_finished]; exact List.mem_cons_self ..
          · exact gFin lab hlab nP nO balance (hSCg ch h')
        · have h2 : ch ∈ (ChunkVm.Std.exit (Q := k1Q lab r0 8 e1 e2 144 4 dec) (R1 8 e1 4 12).toR
              gadget).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab hlab nP nO balance (gChans (std_exit_guar (Q := k1Q lab r0 8 e1 e2 144 4 dec)
              (R1 8 e1 4 12).toR gadget ch h2))))
    (by
      have key : ∀ ch, ch = (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.channel.toRaw →
          ch ∈ (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.channel.toRaw ::
            (below lab hlab nP nO balance).channels ∧
          ch ∉ (below lab hlab nP nO balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · have h' : ch ∈ SC.channelsWithRequirements := h
        rw [hSCr] at h'; simp at h'
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        compSeed, rowSeed, rowS, compAns, rowAns, RoundFactD.row, chainName])

/-- **Ensemble soundness** at every balance check: each public tuple `(pub, digIn, digOut)` meets
`ChunkSpecR` for the K1 send part, chunk 0 of `cuts1`: every part state behind `digIn` reaches, by
the two rounds and the decision, a part state behind `digOut` (or a BLAKE2b collision). -/
theorem ensemble_soundness :
    (ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad balance).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (R1 8 e1 4 12).toR (cuts1 lab r0 8 e1 e2 144 4 dec) (sb1 8 e1 4 12)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kindI lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm.tables ++
      (below lab hlab nP nO balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- The tables, channels and verifier do not depend on the balance check. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad b).ensemble =
      (ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad b').ensemble := rfl

/-- **The K1 send part's `ChunkSoundR`** on the VM ensemble (built for any balance `b`). -/
theorem chunkSoundR (b : Balance (F P)) :
    Ledger.ChunkSoundR (R1 8 e1 4 12).toR
      (fun _ => (ensemble lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad b).ensemble)
      (cuts1 lab r0 8 e1 e2 144 4 dec) (sb1 8 e1 4 12) (fun _ _ => True) (fun _ _ => True) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indep lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad b balance']
  exact ensemble_soundness lab hlab r0 hr dec SC hSA hSC hSCg hSCr nP nO stepPad entryPad exitPad balance'

end FlashVerify.Lane.Enc.K1Chunk.Inst
