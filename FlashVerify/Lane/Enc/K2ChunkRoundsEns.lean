import FlashVerify.Lane.Enc.K2ChunkRoundsInst
import FlashVerify.Lane.Enc.RoundSeeds
import FlashVerify.Lane.Enc.RoundLoc
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C, part 7: the rounds chunk's ensemble and `chunkSoundR`

Chunk A's rounds chunk (position 0 of `seq`, chunk `i` with `cuts.pos i = 0`) as a whole ensemble
on `ChipBase.base`, as `K1ChunkEnsemble` does for K1:
* the hash chips (`ChipBase.base`: bytes, byte xor, `blake2b_g`, `xor64`, `blake2b_f`);
* the `SEND seed` round-fact row (`RoundSeeds.row`: kind `seeds`, any number `e1.drawNZ` of seeds),
  provider of `round:<e1.name>`;
* the `LOC` round-fact row (`RoundLoc.row`: kind `positions`), provider of `round:<e2.name>`;
* the kind's VM (`K2ChunkRoundsInst.kindRB`: the record-opening entry, the tied rounds row `stepT`,
  the standard exit; BLAKE2b everywhere, chain `k2a`).

* `ensemble_soundness`: at every balance check, every public tuple meets `ChunkSpecR` for chunk `i`.
* `chunkSoundR`: the same for the ensemble built at any balance (the tables do not depend on it).

The record's layout stays a parameter: `bf` (its serializer), `RV` (its validity gadget, whose
lookups must be on the chips, `hRVg`, and which pushes nothing, `hRVr`), `hi` (chunk `i` is not the run's first: the start clause is the front's, lead 4.7). So do the round shapes (`e1`, `e2`, `w1`, `K1`, `w2`, `K2`, `nR`) with their plan facts,
the hash (BLAKE2b here; `kindR` is the any-hash form) and the cap (`cuts`).
-/

namespace FlashVerify.Lane.Enc.K2ChunkRoundsEns

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg Kind entryComp stepComp exitComp
  entryRow stepRow exitRow chain)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRounds
open FlashVerify.Lane.Enc.K2ChunkRoundsInst
open FlashVerify.Lane.Enc.K2Chunk (sb)
open FlashVerify.Lane.Enc.K1Chunk.Inst (roundInputOf)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## Names -/

theorem round_ne (s t : String) (h : t.toList.head? ≠ some 'r') : "round:" ++ s ≠ t := by
  intro he
  apply h
  rw [← he, String.toList_append, show "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] from rfl]
  rfl

theorem round_ne2 {s t : String} (h : s ≠ t) : "round:" ++ s ≠ "round:" ++ t := by
  intro he
  exact h ((String.append_right_inj "round:").mp he)

theorem chip_names : (bytes.channel.toRaw : RawChannel (F P)).name = "bytes" ∧
    (byteXor.channel.toRaw : RawChannel (F P)).name = "byte_xor" ∧
    (gChannel.toRaw : RawChannel (F P)).name = "blake2b_g" ∧
    (xChannel.toRaw : RawChannel (F P)).name = "xor64" ∧
    (fChannel.toRaw : RawChannel (F P)).name = "blake2b_f" := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem table_names : (bytes.component : Component (F P)).circuit.name = "bytes" ∧
    (byteXor.component : Component (F P)).circuit.name = "byte_xor" := ⟨rfl, rfl⟩

/-- A round channel's name is none of the chips' channel names. -/
theorem round_chip (s : String) (c : RawChannel (F P))
    (hc : c ∈ [fChannel.toRaw, xChannel.toRaw, gChannel.toRaw, byteXor.channel.toRaw,
      bytes.channel.toRaw]) : "round:" ++ s ≠ c.name := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact round_ne _ _ (by rw [chip_names.2.2.2.2]; decide)
  · exact round_ne _ _ (by rw [chip_names.2.2.2.1]; decide)
  · exact round_ne _ _ (by rw [chip_names.2.2.1]; decide)
  · exact round_ne _ _ (by rw [chip_names.2.1]; decide)
  · exact round_ne _ _ (by rw [chip_names.1]; decide)

theorem base_tables (PublicIO : TypeMap) [ProvableType PublicIO] (balance : Balance (F P)) :
    (ChipBase.base PublicIO balance).tables =
      [fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- A round row's name is none of the chips' table names. -/
theorem not_chip_table (s : String)
    (h : "round:" ++ s ∈ ([fComponent, xComponent, gComponent, byteXor.component,
      bytes.component] : List (Component (F P))).map (·.circuit.name)) : False := by
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact round_ne _ _ (by rw [ChipBase.fName]; decide) h
  · exact round_ne _ _ (by rw [ChipBase.xName]; decide) h
  · exact round_ne _ _ (by rw [ChipBase.gName]; decide) h
  · exact round_ne _ _ (by rw [table_names.2]; decide) h
  · exact round_ne _ _ (by rw [table_names.1]; decide) h

/-! ## The parameters -/

variable (Pl : Send.SendPlan) (nr Lr : ℕ) (iR iS iG : Fin Lr) (grp eR : ℕ) (T iF : ℕ)
  (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (w1 K1 w2 K2 : ℕ) (he1 : e1.drawE = Pl.sd)
  (hnr : Pl.need + nr < 2 ^ 32) (heR : eR < 2 ^ 32)
  (RV : FormalAssertion (F P) (fields Lr))
  {S : Type} (bf : RecForm stateHashI S) [NeZero T] (hT : T < 2 ^ 50)
  -- the two round rows' plan facts
  (hn1 : 8 * nR + 32 < 2 ^ 64) (hw1 : w1 = 0 ∨ (16 ≤ w1 ∧ w1 ≤ 32)) (hlab : lab < 2 ^ 48)
  (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hle1 : e1.drawNZ ≤ e1.drawE) (hK1 : 3 * e1.drawE ≤ 4 * K1)
  (hn2 : 8 * (3 * (Pl.need + nr)) + 32 < 2 ^ 64) (hw2 : w2 = 0 ∨ (16 ≤ w2 ∧ w2 ≤ 32))
  (hk2 : e2.logN ≤ 32) (ht2 : e2.trits = 0) (hE2 : e2.drawE = 0) (hz2 : e2.drawNZ = 0)
  (hK2 : e2.poss ≤ 4 * K2) (hname : e1.name ≠ e2.name)
  -- the kind's
  {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  [NeZero (ProvableType.size (fields Lr))]
  [NeZero (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))]
  (h21 : 2 ≤ ProvableType.size (fields Lr)) (hL1 : 8 * (ProvableType.size (fields Lr) + 2) < 2 ^ 64)
  (h22 : 2 ≤ ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss))
  (hL2 : 8 * (ProvableType.size (OpenIn Lr Pl.sd Pl.need nr e2.poss) + 2) < 2 ^ 64)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
  (hRVA : ∀ r, RV.Assumptions r) (hi : i.val ≠ 0)
  (hRVg : ∀ c ∈ RV.channelsWithGuarantees,
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw)
  (hRVr : RV.channelsWithRequirements = [])
  (stepHint : Var (Msg Cut) (F P) → TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2 (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 Lr (Cell (F P)))
  (stepPad : StepIn Cut (TH Lr Pl.sd nR (3 * (Pl.need + nr)) e1 e2) (F P))
  (entryPad : EnIn (E0 Lr) (F P)) (exitPad : ExIn Cut unit (F P))
  (balance : Balance (F P))

/-! ## The round-fact rows -/

/-- `SEND seed`: kind `seeds`, `e1.drawNZ` seeds. -/
def rowSeed : GeneralFormalCircuit (F P) (RoundFactD.RowIn nR) unit :=
  RoundSeeds.row nR lab w1 K1 e1 hn1 hw1 hlab hp1 ht1 hle1 hK1

/-- `LOC`: kind `positions`, `e2.poss` positions. -/
def rowLoc : GeneralFormalCircuit (F P) (RoundFactD.RowIn (3 * (Pl.need + nr))) unit :=
  RoundLoc.row (3 * (Pl.need + nr)) lab w2 K2 e2 hn2 hw2 hlab hk2 ht2 hE2 hz2 hK2

theorem rowSeed_guar (c : RawChannel (F P))
    (h : c ∈ (rowSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowSeed, RoundSeeds.row, RoundSeeds.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem rowLoc_guar (c : RawChannel (F P))
    (h : c ∈ (rowLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowLoc, RoundLoc.row, RoundLoc.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  try simp only [Transcript.Positions.circuit, Transcript.Positions.elaborated, List.not_mem_nil,
    and_false, exists_false, false_or, or_false] at h
  aesop
  all_goals simp_all [Transcript.Positions.circuit, Transcript.Positions.elaborated]

/-- The round channels the tied row pulls. -/
abbrev ch1 : Channel (F P) (RoundMsg nR e1 false) := roundChannel nR e1 false .seeds w1 K1
abbrev ch2 : Channel (F P) (RoundMsg (3 * (Pl.need + nr)) e2 false) :=
  roundChannel (3 * (Pl.need + nr)) e2 false .positions w2 K2

def compSeed : Component (F P) where
  circuit := rowSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1
  generation := .demand { trigger := .pull, channel := ch1 nR e1 w1 K1, input m := pure (roundInputOf m) }

def compLoc : Component (F P) where
  circuit := rowLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2
  generation := .demand { trigger := .pull, channel := ch2 Pl nr e2 w2 K2, input m := pure (roundInputOf m) }

abbrev rc1 : RawChannel (F P) := (ch1 nR e1 w1 K1).toRaw
abbrev rc2 : RawChannel (F P) := (ch2 Pl nr e2 w2 K2).toRaw

theorem rc1_name : (rc1 nR e1 w1 K1).name = "round:" ++ e1.name := rfl
theorem rc2_name : (rc2 Pl nr e2 w2 K2).name = "round:" ++ e2.name := rfl

theorem rc1_fresh : (rc1 nR e1 w1 K1).name ∉ (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  rw [ChipBase.base_channels, rc1_name]
  intro h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  exact round_chip _ c hc he.symm

/-- The chips and the `SEND seed` round-fact row, `round:<e1.name>` finished. -/
def below1 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  ChipBase.base (ChunkPub nP nO) balance
  |>.addChannel (rc1 nR e1 w1 K1) (rc1_fresh nR e1 w1 K1 balance)
  |>.addTable (compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1)
    (fun c hc => by
      show c ∈ (ChipBase.base (ChunkPub nP nO) balance).finished
      rw [ChipBase.base_finished]
      rcases rowSeed_guar lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1).circuit.channelsWithRequirements =
        [rc1 nR e1 w1 K1] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => rc1_fresh nR e1 w1 K1 balance
        (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)⟩)
    (by
      show "round:" ++ e1.name ∉ (ChipBase.base (ChunkPub nP nO) balance).tables.map (·.circuit.name)
      intro h
      rw [base_tables] at h
      exact not_chip_table _ h)
  |>.markFinished (rc1 nR e1 w1 K1) (List.mem_cons_self ..)

theorem below1_channels : (below1 lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 balance (nP := nP) (nO := nO)).channels =
    rc1 nR e1 w1 K1 :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below1_finished : (below1 lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 balance (nP := nP) (nO := nO)).finished =
    rc1 nR e1 w1 K1 :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below1_tables : (below1 lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 balance (nP := nP) (nO := nO)).tables =
    compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

/-- `below1` with its arguments (local shorthand). -/
local notation "B1" => below1 lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 balance (nP := nP) (nO := nO)

include hname in
theorem rc2_fresh : (rc2 Pl nr e2 w2 K2).name ∉ (B1).channels.map (·.name) := by
  rw [below1_channels, ChipBase.base_channels, rc2_name]
  intro h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact round_ne2 hname he
  · exact round_chip _ c hc he.symm

/-- Plus the `LOC` round-fact row, `round:<e2.name>` finished. -/
def below : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  B1
  |>.addChannel (rc2 Pl nr e2 w2 K2) (rc2_fresh Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hname balance)
  |>.addTable (compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2)
    (fun c hc => by
      show c ∈ (B1).finished
      rw [below1_finished, ChipBase.base_finished]
      rcases rowLoc_guar Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2 c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2).circuit.channelsWithRequirements =
        [rc2 Pl nr e2 w2 K2] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨List.mem_cons_self .., fun h => rc2_fresh Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hname balance
        (List.mem_map.mpr ⟨_, (B1).finished_subset h, rfl⟩)⟩)
    (by
      show "round:" ++ e2.name ∉ (B1).tables.map (·.circuit.name)
      rw [below1_tables, base_tables]
      intro h
      rw [List.map_cons] at h
      rcases List.mem_cons.mp h with h | h
      · exact round_ne2 hname.symm h
      · exact not_chip_table _ h)
  |>.markFinished (rc2 Pl nr e2 w2 K2) (List.mem_cons_self ..)

local notation "B" => below Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
  hK2 hname balance (nP := nP) (nO := nO)

theorem below_channels : (B).channels =
    rc2 Pl nr e2 w2 K2 :: rc1 nR e1 w1 K1 :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below_finished : (B).finished =
    rc2 Pl nr e2 w2 K2 :: rc1 nR e1 w1 K1 :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below_tables : (B).tables =
    compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2 ::
      compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1 :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) : ch ∈ (B).finished := by
  rw [below_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

/-! ## The kind at the parameters -/

omit [NeZero (ProvableType.size (fields Lr))] in
include hRVg hRVr in
theorem hRVn : ∀ ch ∈ RV.channelsWithGuarantees ++ RV.channelsWithRequirements, ch.name ≠ "k2a" := by
  intro ch hch
  rcases List.mem_append.mp hch with h | h
  · exact K2Chunk.chan_name (hRVg ch h)
  · rw [hRVr] at h; simp at h

/-- **The rounds chunk kind** (`kindRB`, BLAKE2b, chain `k2a`) at the parameters. -/
abbrev kindE : Kind nP nO (K2ChunkCells.rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)
      stateHashI_inStatement (encS_binds bf) (encO_binds bf)) cuts sb (fun _ _ => True) (fun _ _ => True) i
      Cut (Rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)) 1 1 "k2a" :=
  kindRB Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT h21 hL1 h22 hL2 cuts i h0
    hlen hRVA hi (hRVn Lr RV hRVg hRVr) stepHint entryHint stepPad entryPad exitPad

local notation "KE" => kindE Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT h21 hL1
  h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint entryHint stepPad entryPad exitPad (nP := nP) (nO := nO)

theorem fresh : (KE).vm.channel.name ∉ (B).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, chain]
  intro h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  rcases List.mem_cons.mp hc with rfl | hc
  · exact K2ChunkRoundsInst.round_ne _ he
  rcases List.mem_cons.mp hc with rfl | hc
  · exact K2ChunkRoundsInst.round_ne _ he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [chip_names] at he

theorem notFin : (KE).vm.channel.toRaw ∉ (B).finished :=
  fun h => fresh Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab hp1 ht1 hle1
    hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint
    entryHint stepPad entryPad exitPad balance
    (List.mem_map.mpr ⟨_, (B).finished_subset h, rfl⟩)

theorem tables_eq : (KE).vm.tables ++ (B).tables =
    [(KE).entryC, (KE).stepC, (KE).exitC, compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2,
      compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1, fComponent, xComponent, gComponent,
      byteXor.component, bytes.component] := rfl

theorem names_nodup : (((KE).vm.tables ++ (B).tables).map (·.circuit.name)).Nodup := by
  rw [tables_eq]
  have e1n : ((KE).entryC).circuit.name = "k2a:entry" := rfl
  have e2n : ((KE).stepC).circuit.name = "k2a:step" := rfl
  have e3n : ((KE).exitC).circuit.name = "k2a:exit" := rfl
  have e4n : (compLoc Pl nr lab e2 w2 K2 hlab hn2 hw2 hk2 ht2 hE2 hz2 hK2).circuit.name = "round:" ++ e2.name := rfl
  have e5n : (compSeed lab nR e1 w1 K1 hn1 hw1 hlab hp1 ht1 hle1 hK1).circuit.name = "round:" ++ e1.name := rfl
  simp only [List.map_cons, List.map_nil, e1n, e2n, e3n, e4n, e5n, ChipBase.fName, ChipBase.xName,
    ChipBase.gName, table_names.1, table_names.2]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by decide, by decide, (round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨by decide, (round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨(round_ne _ _ (by decide)).symm, (round_ne _ _ (by decide)).symm,
      by decide, by decide, by decide, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨round_ne2 hname.symm, round_ne _ _ (by decide), round_ne _ _ (by decide),
      round_ne _ _ (by decide), round_ne _ _ (by decide), round_ne _ _ (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨round_ne _ _ (by decide), round_ne _ _ (by decide),
      round_ne _ _ (by decide), round_ne _ _ (by decide), round_ne _ _ (by decide)⟩
  · decide

/-! ## The ensemble -/

/-- **Chunk A's rounds-chunk ensemble**: the chips, the two round-fact rows, the kind's VM (entry,
step, exit, chain `k2a`; the verifier pushes `(0, digIn)` and pulls `(3, digOut)`). -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (B).addVm (KE).vm
    (fresh Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab hp1 ht1 hle1
      hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint
      entryHint stepPad entryPad exitPad balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · refine List.mem_cons_of_mem _ ?_
          have h2 : ch ∈ (entry Lr (CutDigest.blake2b (fields Lr) h21 hL1) RV K2Chunk.gc
              hRVA).channelsWithGuarantees := h
          rcases entry_guar Lr _ RV K2Chunk.gc hRVA ch h2 with h | h | h
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (hRVg ch h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
        · refine List.mem_cons_of_mem _ ?_
          have h2 : ch ∈ (stepT Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1
              (CutDigest.blake2b (fields Lr) h21 hL1) (CutDigest.blake2b _ h22 hL2) (K2Chunk.gr T hT) hnr
              heR).channelsWithGuarantees := h
          rcases stepT_guar Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 _ _ _ hnr heR ch h2
            with rfl | rfl | h | h | h
          · rw [below_finished]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [below_finished]; exact List.mem_cons_self ..
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans _ _ _ h)
          · exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
              hK2 hname balance (K2Chunk.gChans (ProvableVector (fields 32) T) _ _ h)
        · refine List.mem_cons_of_mem _ ?_
          exact gFin Pl nr lab nR e1 e2 w1 K1 w2 K2 hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2
            hK2 hname balance (K2Chunk.gChans Cut _ _ (std_exit_guar _ _ ch h)))
    (by
      have key : ∀ ch, ch = (KE).vm.channel.toRaw →
          ch ∈ (KE).vm.channel.toRaw :: (B).channels ∧ ch ∉ (B).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT
          hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA
          hi hRVg hRVr stepHint entryHint stepPad entryPad exitPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · have h' : ch ∈ RV.channelsWithRequirements ++ (CutDigest.blake2b (fields Lr) h21 hL1).circuit.channelsWithRequirements ++
            K2Chunk.gc.circuit.channelsWithRequirements := h
        rw [hRVr] at h'
        exact absurd h' (by simp [CutDigest.blake2b, CutDigest.circuit, K2Chunk.gc])
      · have h' : ch ∈ (CutDigest.blake2b (fields Lr) h21 hL1).circuit.channelsWithRequirements ++
            (CutDigest.blake2b _ h22 hL2).circuit.channelsWithRequirements := h
        exact absurd h' (by simp [CutDigest.blake2b, CutDigest.circuit])
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (names_nodup Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab hp1 ht1
      hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr stepHint
      entryHint stepPad entryPad exitPad balance)

local notation "EN" bb:max => ensemble Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT
  hn1 hw1 hlab hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi
  hRVg hRVr stepHint entryHint stepPad entryPad exitPad bb (nP := nP) (nO := nO)

/-- **K2-C: chunk A's rounds chunk is sound.** At every balance check, each public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for chunk `i` (`cuts.pos i = 0`): every state behind
`digIn` (by the entry: `pre s` of a record `s` whose cells `RV` accepts) goes, by `seq`'s position 0
(the rounds; the row ties them to the transcript's `SEND seed` and `LOC` round facts, which the two
round-fact rows push), to an opened state behind `digOut` — or a BLAKE2b collision. -/
theorem ensemble_soundness :
    (EN balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (K2ChunkCells.rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)
        stateHashI_inStatement (encS_binds bf) (encO_binds bf)) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  (KE).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (KE).vm.tables ++ (B).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- The tables, channels and verifier do not depend on the balance check. -/
theorem ensemble_indep (b b' : Balance (F P)) : (EN b).ensemble = (EN b').ensemble := rfl

/-- **The rounds chunk's `ChunkSoundR` entry** (chunk `i`) on the ensemble built for any balance
`b`: sound at every balance check. -/
theorem chunkSoundR (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (EN b).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (K2ChunkCells.rel stateHashI (encS bf) (encO bf Pl.sd Pl.need nr e2.poss) (frS bf T iF)
        stateHashI_inStatement (encS_binds bf) (encO_binds bf)) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro balance'
  rw [ensemble_indep Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab hp1
    ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr
    stepHint entryHint stepPad entryPad exitPad b balance']
  exact ensemble_soundness Pl nr Lr iR iS iG grp eR T iF lab r0 nR e1 e2 w1 K1 w2 K2 he1 hnr heR RV bf hT hn1 hw1 hlab
    hp1 ht1 hle1 hK1 hn2 hw2 hk2 ht2 hE2 hz2 hK2 hname h21 hL1 h22 hL2 cuts i h0 hlen hRVA hi hRVg hRVr
    stepHint entryHint stepPad entryPad exitPad balance'

end FlashVerify.Lane.Enc.K2ChunkRoundsEns
