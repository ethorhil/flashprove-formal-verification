import FlashVerify.Lane.Head.K11WireSound
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase
import FlashVerify.Pilot.RoundFactD

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
**RE-STATED on `firstRelHS` (head-6, 15 Nov; rulings 242/250/251).** K11's record is chain 1's one
form (`K11Chunk.rel R Inv H hH`, the erased core's handle plus the rest's log); `encS` is gone. The
relation's `Inv` is a parameter, kept by K11's decision under the named hypothesis
`K11Chunk.InvKept mp Inv`.

# K11-E: K11's chunk on its own ensemble (chips, five round-fact tables, the kind's VM)

`K11Wire.soundness_today_wired` binds `ens`, `hv` and `hA` as premises. Here they are built, on the
K7 pattern (`K7Chunk.ensemble`): `ensemble` is `below` (the hash chips, `ChipBase.base`, plus one
round-fact table per round shape the rounds gadget pulls) with the K11 kind's VM added (`addVm`);
`hv` is `rfl` and `hA` is proved. Then `ensemble_soundness` (at `balance`), `ensemble_indep`
(`rfl`) and `chunkSoundR` (at every `balance'`, ruling 172).

**The round-fact tables.** `wired`'s circuit (`roundsC`) pulls `roundChannelOf d k` for the five
declared rounds `dB` (`.elems`), `dE` (`.join`), `dP` (`.elems`, the `lk` plain rounds share it),
`dY` (`.elems`), `dV` (`.nothing`). Each is pushed by `Pilot.RoundFactD.row` (counter as a cell,
drawn field elements; existing and proved), wrapped as a demand component exactly as
`Enc.K2ChunkRoundsEns.compSeed` / `Lookup.K3Chunk.rcomp` do (`rcomp`), but at the round's own work
bits `d.entry.work` (K3's `rch` fixes work `0`). The row's side conditions are `ROk`; four of the
rounds carry `work := mp.work`, so the row needs `hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)`
(an INSTANTIATION OBLIGATION on the plan's `HeadMergeP`: public plan data), and the label must be
`< 2 ^ 48` (`hlab`, which gives `wired`'s `lab < P` by `lt_P`). The row pushes `roundChannel …
false …`; the reader pulls `roundChannelOf d k`, whose sealed flag is `sealedOf d`; they are the
same raw channel because `sealedOf d = false` for all five (`sB` … `sV`, `rch_eq`).

**DESIGN: the record premises' channels (`PremChans`).** The merge's channels are the tape link's,
the claim chain's (`Begin`, `Plain`, `EndRound`), the remainder's (`epsU`) — the tape link
guarantees only on the `bytes` chip (its `ElL` rows range-check words through `Narrow.DWord`;
`tl_guar`), the other four have no channel (`begin_nil`, `plain_nil`, `end_nil`, `eps_nil`) — and those of the three generic
premise circuits `RO.circuit`, `AD.circuit`, `LY.circuit` (no instances yet). `PremChans RO AD LY`
asks, for each: every guarantee channel is one of the five hash-chip channels `chips` (exactly
`ChipBase.base`'s finished list, stated as a closed list so the hypothesis does not mention a
balance and `ensemble_indep` stays `rfl`), and no requirement channel (`= []`). That is the weakest
form under which `addVm`'s two channel obligations hold with only the chips below the premises, and
a BLAKE2b-based record-blob circuit meets it (it pulls `bytes`/`xor64`/`blake2b_f`, as the cut
digest does, and pushes nothing). It is a hypothesis, not proved: it is discharged when the
record-form ruling gives the instances. `K11Merge`'s premise structures are unchanged.

**Names.** `name` stays a parameter (as in `soundness_today_wired`); `addVm` needs the chain name
and the VM tables' names (`name ++ ":entry"` …) fresh against `below`'s, which is `hnm : ∀ s, name
++ s ∉ names0`. `hnm_chain`: today's `K11Chunk.chainName` meets it. `hstepN` and `hG` stay
hypotheses, as in `soundness_today_wired`.

**Not `Ledger.ChunkSoundR`.** That form quantifies over every chunk `i : Fin 2` of `cuts2`; this
ensemble is K11's chunk `1` only (chunk `0` is the arm's part in front). So `chunkSoundR` is stated
in `Enc.K2ChunkRoundsEns.chunkSoundR`'s form: `∀ balance'`, soundness for chunk `1`.
-/

namespace FlashVerify.Lane.Head.K11Ensemble

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg Kind)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open FlashVerify.Lane.Head.RoundChannel (roundChannelOf msgWords sealedOf callsOf readerCircuit
  readerElaborated readerMain)
open FlashVerify.Lane.Head.K11Chunk (Cut SH Rounds Merge rounds step gadget cuts2 cuts2_pos cuts2_len
  kind rel sb Holds InvKept)
open FlashVerify.Lane.Head.K11Merge (RecOpen ADot Lay merge mergeC epsU)
open FlashVerify.Lane.Head.K11Wire (wired roundsC roundsElaborated tapeW tlC dB dE dP dY dV
  soundness_today_wired)
open FlashVerify.Lane.Head.HaLocal (Begin Plain EndRound)
open Johnson.Desc.First.ForkMerge (HeadMergeP)
open VerifiableInference.Desc.First (S)
open OnBytes.Model (WsUnit RoundName)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- The label bound the round-fact rows need gives `wired`'s `lab < P`. -/
theorem lt_P {lab : ℕ} (h : lab < 2 ^ 48) : lab < P :=
  lt_trans h (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num)

/-! ## 1. The hash chips and the names -/

/-- The hash chips' channels: `ChipBase.base`'s finished list (`ChipBase.base_finished`). -/
abbrev chips : List (RawChannel (F P)) :=
  [Narrow.fChannel.toRaw, Narrow.xChannel.toRaw, Narrow.gChannel.toRaw, byteXor.channel.toRaw,
    bytes.channel.toRaw]

theorem mem_chips {c : RawChannel (F P)}
    (h : c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨ c = Narrow.fChannel.toRaw) : c ∈ chips := by
  rcases h with rfl | rfl | rfl
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · exact List.mem_cons_self ..

/-- The channel names of `below` (and, the same strings, its table names): the five round
channels, then the chips. -/
def names0 : List String :=
  ["round:" ++ RoundName.pscValues.name, "round:" ++ RoundName.pscY.name,
    "round:" ++ RoundName.pscRound.name, "round:" ++ RoundName.pscEpsilon.name,
    "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]

theorem names0_nodup : names0.Nodup := by decide

/-- The VM's table names and `below`'s are all distinct, for a chain name `name` none of whose
extensions is one of `below`'s names. -/
theorem names_nodup (name : String) (hnm : ∀ s : String, name ++ s ∉ names0) :
    ((name ++ ":entry") :: (name ++ ":step") :: (name ++ ":exit") :: names0).Nodup := by
  have ne : ∀ {a b : String}, a ≠ b → name ++ a ≠ name ++ b :=
    fun hab he => hab ((String.append_right_inj name).mp he)
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hnm _, names0_nodup⟩⟩⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨ne (by decide), ne (by decide), hnm _⟩
  · simp only [List.mem_cons, not_or]
    exact ⟨ne (by decide), hnm _⟩

theorem chain_head (s : String) : (K11Chunk.chainName ++ s).toList.head? = some 'c' := by
  rw [String.toList_append]
  rfl

/-- **`hnm` is not vacuous**: today's chain name `chain:k11` meets it. -/
theorem hnm_chain : ∀ s : String, K11Chunk.chainName ++ s ∉ names0 := by
  intro s h
  have hh := chain_head s
  simp only [names0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hh <;> revert hh <;> decide

/-! ## 2. The round-fact rows at a declared round's own numbers -/

/-- What `RoundFactD.row` asks of a declared round `d` read at kind `k`. -/
structure ROk (d : Fmt.DeclaredRound) (k : Fmt.Kind) : Prop where
  hn : 8 * msgWords d + 32 < 2 ^ 64
  hw : d.entry.work = 0 ∨ (16 ≤ d.entry.work ∧ d.entry.work ≤ 32)
  hk : k ≠ .nothing ∨ d.entry.work = 0
  hp : d.entry.poss = 0
  ht : d.entry.trits = 0
  hs : k ≠ .seeds
  hd : k ≠ .sealed
  hle : d.entry.drawNZ ≤ d.entry.drawE
  hK : 3 * d.entry.drawE ≤ 4 * callsOf d k

/-- The round channel the row pushes (sealed flag `false`, the round's work bits). -/
abbrev rch (d : Fmt.DeclaredRound) (k : Fmt.Kind) : Channel (F P) (RoundMsg (msgWords d) d.entry false) :=
  roundChannel (msgWords d) d.entry false k d.entry.work (callsOf d k)

/-- The pulled channel is the pushed one when the round does not seal. -/
theorem rch_eq {d : Fmt.DeclaredRound} {k : Fmt.Kind} (h : sealedOf d = false) :
    (roundChannelOf d k).toRaw = (rch d k).toRaw :=
  congrArg (fun s : Bool => (roundChannel (msgWords d) d.entry s k d.entry.work (callsOf d k)).toRaw) h

/-- **The round-fact row** of `d` at `k` (`Pilot.RoundFactD.row`). -/
def rrow {lab : ℕ} (hlab : lab < 2 ^ 48) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (h : ROk d k) :
    GeneralFormalCircuit (F P) (RoundFactD.RowIn (msgWords d)) unit :=
  RoundFactD.row (msgWords d) lab k d.entry.work (callsOf d k) d.entry h.hn h.hw hlab h.hk h.hp h.ht h.hs
    h.hd h.hle h.hK

/-- A round row's cells, from the pulled round message (as `Pilot.K3Ensemble.roundInputOf`). -/
def roundInputOf {n : ℕ} {e : Fmt.Entry} (m : Var (RoundMsg n e false) (F P)) :
    RoundFactD.RowIn n (Cell (F P)) :=
  ⟨Slice.cell m.r, m.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    m.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell m.nonce.lo, Slice.cell m.nonce.hi⟩, .multiplicity⟩

/-- The row as a demand component on its channel. -/
def rcomp {lab : ℕ} (hlab : lab < 2 ^ 48) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (h : ROk d k) :
    Component (F P) where
  circuit := rrow hlab d k h
  generation := .demand { trigger := .pull, channel := rch d k, input m := pure (roundInputOf m) }
  circuit_assumptions_of_assumptions _ _ _ _ _ _ := trivial

/-- The row's guarantees are the chips' (as `Lookup.K3Chunk.rrow_guar`). -/
theorem rrow_guar {lab : ℕ} (hlab : lab < 2 ^ 48) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (h : ROk d k)
    (c : RawChannel (F P)) (hc : c ∈ (rrow hlab d k h).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨ c = Narrow.fChannel.toRaw := by
  revert hc
  simp only [rrow, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro hc
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hc
  try unfold ElaboratedCircuit.channelsWithGuarantees at hc
  try dsimp only at hc
  simp only [List.mem_flatten, List.mem_ofFn] at hc
  aesop

section AddR

variable {nP nO : ℕ} {balance : Balance (F P)}

/-- **A round-fact table on an ensemble whose chips are finished**: its channel, its table, the
channel finished. -/
def addR {lab : ℕ} (hlab : lab < 2 ^ 48) (ens : SoundEnsemble (F P) (ChunkPub nP nO) balance)
    (hc : ∀ c ∈ chips, c ∈ ens.finished) (d : Fmt.DeclaredRound) (k : Fmt.Kind) (hok : ROk d k)
    (hfresh : "round:" ++ d.entry.name ∉ ens.channels.map (·.name))
    (hname : "round:" ++ d.entry.name ∉ ens.tables.map (·.circuit.name)) :
    SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ens.addChannel (rch d k).toRaw hfresh).addTable (rcomp hlab d k hok)
    (fun c hc' => hc c (mem_chips (rrow_guar hlab d k hok c hc')))
    (fun c hc' => by
      have hc'' : c ∈ [(rch d k).toRaw] := hc'
      obtain rfl := List.mem_singleton.mp hc''
      exact ⟨List.mem_cons_self .., fun hf => hfresh (List.mem_map.mpr ⟨_, ens.finished_subset hf, rfl⟩)⟩)
    hname
  |>.markFinished (rch d k).toRaw (List.mem_cons_self ..)

theorem addR_chips {lab : ℕ} {hlab : lab < 2 ^ 48} {ens : SoundEnsemble (F P) (ChunkPub nP nO) balance}
    {hc : ∀ c ∈ chips, c ∈ ens.finished} {d : Fmt.DeclaredRound} {k : Fmt.Kind} {hok : ROk d k}
    {hfresh : "round:" ++ d.entry.name ∉ ens.channels.map (·.name)}
    {hname : "round:" ++ d.entry.name ∉ ens.tables.map (·.circuit.name)} :
    ∀ c ∈ chips, c ∈ (addR hlab ens hc d k hok hfresh hname).finished :=
  fun c h => List.mem_cons_of_mem _ (hc c h)

end AddR

/-! ## 3. K11's five round shapes -/

section Shapes

variable {mp : HeadMergeP}

theorem okB (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) : ROk (dB mp) .elems :=
  ⟨by norm_num [msgWords, dB], hwk, Or.inl (by decide), rfl, rfl, by decide, by decide, by simp [dB],
    by norm_num [callsOf, Fmt.wordsAtMost, dB] <;> decide⟩

theorem okE (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) : ROk (dE mp) .join :=
  ⟨by norm_num [msgWords, dE], hwk, Or.inl (by decide), rfl, rfl, by decide, by decide, by simp [dE],
    by norm_num [callsOf, Fmt.wordsAtMost, dE] <;> decide⟩

theorem okP (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) : ROk (dP mp) .elems :=
  ⟨by norm_num [msgWords, dP], hwk, Or.inl (by decide), rfl, rfl, by decide, by decide, by simp [dP],
    by norm_num [callsOf, Fmt.wordsAtMost, dP] <;> decide⟩

theorem okY (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) : ROk (dY mp) .elems :=
  ⟨by norm_num [msgWords, dY], hwk, Or.inl (by decide), rfl, rfl, by decide, by decide, by simp [dY],
    by norm_num [callsOf, Fmt.wordsAtMost, dY] <;> decide⟩

theorem okV : ROk dV .nothing :=
  ⟨by norm_num [msgWords, dV], Or.inl rfl, Or.inr rfl, rfl, rfl, by decide, by decide, by simp [dV],
    by simp [dV]⟩

theorem sB : sealedOf (dB mp) = false := by
  show decide (Fmt.kindOf RoundName.batSigma.name = some .sealed) = false; decide
theorem sE : sealedOf (dE mp) = false := by
  show decide (Fmt.kindOf RoundName.pscEpsilon.name = some .sealed) = false; decide
theorem sP : sealedOf (dP mp) = false := by
  show decide (Fmt.kindOf RoundName.pscRound.name = some .sealed) = false; decide
theorem sY : sealedOf (dY mp) = false := by
  show decide (Fmt.kindOf RoundName.pscY.name = some .sealed) = false; decide
theorem sV : sealedOf dV = false := by
  show decide (Fmt.kindOf RoundName.pscValues.name = some .sealed) = false; decide

end Shapes

/-! ## 4. `below`: the chips and the five round-fact tables -/

section Below

variable {nP nO : ℕ} {lab : ℕ} (hlab : lab < 2 ^ 48) {mp : HeadMergeP}
  (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) (balance : Balance (F P))

/-- The chips and the batching round's table. -/
def b1 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addR hlab (ChipBase.base (ChunkPub nP nO) balance) (fun _ h => h) (dB mp) .elems (okB hwk)
    (by
      show "round:" ++ RoundName.batSigma.name ∉ ["blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)
    (by
      show "round:" ++ RoundName.batSigma.name ∉ ["blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)

/-- Plus the epsilon round's table. -/
def b2 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addR hlab (b1 hlab hwk balance) addR_chips (dE mp) .join (okE hwk)
    (by
      show "round:" ++ RoundName.pscEpsilon.name ∉ ["round:" ++ RoundName.batSigma.name, "blake2b_f",
        "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)
    (by
      show "round:" ++ RoundName.pscEpsilon.name ∉ ["round:" ++ RoundName.batSigma.name, "blake2b_f",
        "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)

/-- Plus the plain rounds' table (one table serves all `lk`). -/
def b3 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addR hlab (b2 hlab hwk balance) addR_chips (dP mp) .elems (okP hwk)
    (by
      show "round:" ++ RoundName.pscRound.name ∉ ["round:" ++ RoundName.pscEpsilon.name,
        "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)
    (by
      show "round:" ++ RoundName.pscRound.name ∉ ["round:" ++ RoundName.pscEpsilon.name,
        "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)

/-- Plus the closing round's table. -/
def b4 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addR hlab (b3 hlab hwk balance) addR_chips (dY mp) .elems (okY hwk)
    (by
      show "round:" ++ RoundName.pscY.name ∉ ["round:" ++ RoundName.pscRound.name,
        "round:" ++ RoundName.pscEpsilon.name, "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64",
        "blake2b_g", "byte_xor", "bytes"]
      decide)
    (by
      show "round:" ++ RoundName.pscY.name ∉ ["round:" ++ RoundName.pscRound.name,
        "round:" ++ RoundName.pscEpsilon.name, "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64",
        "blake2b_g", "byte_xor", "bytes"]
      decide)

/-- **`below`**: plus the values round's table. -/
def below : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addR hlab (b4 hlab hwk balance) addR_chips dV .nothing okV
    (by
      show "round:" ++ RoundName.pscValues.name ∉ ["round:" ++ RoundName.pscY.name,
        "round:" ++ RoundName.pscRound.name, "round:" ++ RoundName.pscEpsilon.name,
        "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)
    (by
      show "round:" ++ RoundName.pscValues.name ∉ ["round:" ++ RoundName.pscY.name,
        "round:" ++ RoundName.pscRound.name, "round:" ++ RoundName.pscEpsilon.name,
        "round:" ++ RoundName.batSigma.name, "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]
      decide)

theorem below_finished : (below hlab hwk balance (nP := nP) (nO := nO)).finished =
    (rch dV .nothing).toRaw :: (rch (dY mp) .elems).toRaw :: (rch (dP mp) .elems).toRaw ::
      (rch (dE mp) .join).toRaw :: (rch (dB mp) .elems).toRaw :: chips := rfl

theorem below_names : (below hlab hwk balance (nP := nP) (nO := nO)).channels.map (·.name) = names0 := rfl

theorem below_tnames :
    (below hlab hwk balance (nP := nP) (nO := nO)).tables.map (·.circuit.name) = names0 := rfl

theorem chips_below {ch : RawChannel (F P)} (h : ch ∈ chips) :
    ch ∈ (below hlab hwk balance (nP := nP) (nO := nO)).finished := by
  rw [below_finished]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ h))))

/-- A chain name none of whose extensions is a `below` name is not a `below` channel's name. -/
theorem name_fresh (name : String) (hnm : ∀ s : String, name ++ s ∉ names0) :
    name ∉ (below hlab hwk balance (nP := nP) (nO := nO)).channels.map (·.name) := by
  rw [below_names]
  have h := hnm ""
  rwa [String.append_empty] at h

end Below

/-! ## 5. The step's channels -/

/-- The cut digest's guarantees (`Enc.K2Chunk.gChans`, generic in the cells). -/
theorem gChansM (M : TypeMap) [ProvableType M] [NeZero (ProvableType.size M)]
    (h2 : 2 ≤ ProvableType.size M) (hL : 8 * (ProvableType.size M + 2) < 2 ^ 64) {ch : RawChannel (F P)}
    (h : ch ∈ (CutDigest.blake2b M h2 hL).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw := by
  simp only [CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  rcases h with ⟨_, ⟨_, rfl⟩, hm⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
    subst hm
    exact Or.inl rfl
  · rcases h with rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | h
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (subst h; exact Or.inl rfl)

/-- K11's cut digest (`K11Chunk.gadget`) guarantees only on the chips. -/
theorem gChansK (R : ℕ) (h2 : 2 ≤ ProvableType.size (Cut R))
    (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64) {ch : RawChannel (F P)}
    (h : ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees) : ch ∈ chips := by
  haveI : NeZero (ProvableType.size (Cut R)) := ⟨by omega⟩
  exact mem_chips (gChansM (Cut R) h2 hL h)

/-- The step's guarantees are the rounds gadget's or the merge gadget's. -/
theorem step_guar_split {lab : ℕ} {mp : HeadMergeP} {H : CutHashI} (R : ℕ)
    (RG : Rounds lab (rounds mp)) (MG : Merge H mp RG) (ch : RawChannel (F P))
    (h : ch ∈ (step R RG MG).channelsWithGuarantees) :
    ch ∈ RG.circuit.channelsWithGuarantees ∨ ch ∈ MG.circuit.channelsWithGuarantees := by
  exact List.mem_append.mp h

/-- A round reader pulls only its round's channel. -/
theorem reader_guar (lab : ℕ) (d : Fmt.DeclaredRound) (k : Fmt.Kind) :
    (readerCircuit lab d k).channelsWithGuarantees = [(roundChannelOf d k).toRaw] := rfl

/-- **The rounds gadget's guarantees**: the five rounds' channels. -/
theorem rounds_guar (lab : ℕ) (mp : HeadMergeP) (hl : lab < P) (ch : RawChannel (F P))
    (h : ch ∈ (wired lab mp hl).circuit.channelsWithGuarantees) :
    ch = (roundChannelOf (dB mp) .elems).toRaw ∨ ch = (roundChannelOf (dE mp) .join).toRaw ∨
      ch = (roundChannelOf (dP mp) .elems).toRaw ∨ ch = (roundChannelOf (dY mp) .elems).toRaw ∨
      ch = (roundChannelOf dV .nothing).toRaw := by
  revert h
  simp only [wired, roundsC, roundsElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [reader_guar] at h
  try simp only [circuit_norm] at h
  try simp only [or_self_left, List.mem_flatten, List.mem_ofFn, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  aesop

/-! The merge's fixed parts: the tape link guarantees only on the chips (its `ElL` rows
range-check the message words through `Narrow.DWord`, i.e. the `bytes` lookup); the claim chain and
the remainder have no channel. -/

/-- The tape link's guarantees are chips (as `Layers.K4ChunkEnsemble.step_guar` for `DWord`). -/
theorem tl_guar (mp : HeadMergeP) (c : RawChannel (F P)) (h : c ∈ (tlC mp).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = Narrow.xChannel.toRaw ∨ c = Narrow.fChannel.toRaw := by
  revert h
  simp only [tlC, K11Wire.tlElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil, or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem begin_nil : Begin.channelsWithGuarantees = ([] : List (RawChannel (F P))) := rfl

theorem plain_nil (n : ℕ) [NeZero n] : (Plain n).channelsWithGuarantees = [] := rfl

theorem end_nil (n : ℕ) : (EndRound n).channelsWithGuarantees = [] := rfl

theorem eps_nil (lk : ℕ) [NeZero lk] (u : WsUnit) : (epsU lk u).channelsWithGuarantees = [] := rfl

/-- **The merge's guarantees** are chips or the record premises'. -/
theorem merge_guar {lab : ℕ} {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]
    (hl : lab < P) (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u)
    (LY : Lay stateHashI mp) (ch : RawChannel (F P))
    (h : ch ∈ (merge (tapeW mp lab hl) RO AD LY).circuit.channelsWithGuarantees) :
    ch ∈ chips ∨ ch ∈ RO.circuit.channelsWithGuarantees ∨ ch ∈ AD.circuit.channelsWithGuarantees ∨
      ch ∈ LY.circuit.channelsWithGuarantees := by
  have h' : ch ∈ (tlC mp).channelsWithGuarantees ++ RO.circuit.channelsWithGuarantees ++
      Begin.channelsWithGuarantees ++ (Plain mp.lay.lk).channelsWithGuarantees ++
      (EndRound 1).channelsWithGuarantees ++ AD.circuit.channelsWithGuarantees ++
      (epsU mp.lay.lk u).channelsWithGuarantees ++ LY.circuit.channelsWithGuarantees := h
  simp only [List.mem_append, or_assoc] at h'
  rcases h' with h | h | h | h | h | h | h | h
  · exact Or.inl (mem_chips (tl_guar mp ch h))
  · exact Or.inr (Or.inl h)
  · rw [begin_nil] at h; simp at h
  · rw [plain_nil] at h; simp at h
  · rw [end_nil] at h; simp at h
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [eps_nil] at h; simp at h
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The record premises' channels** (the hypothesis this ensemble asks of `RO`, `AD`, `LY`;
discharged when the record-form ruling gives instances): every guarantee is a hash-chip channel,
and no requirement. -/
structure PremChans {mp : HeadMergeP} {u : WsUnit}
    (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u) (LY : Lay stateHashI mp) :
    Prop where
  roG : ∀ ch ∈ RO.circuit.channelsWithGuarantees, ch ∈ chips
  roR : RO.circuit.channelsWithRequirements = []
  adG : ∀ ch ∈ AD.circuit.channelsWithGuarantees, ch ∈ chips
  adR : AD.circuit.channelsWithRequirements = []
  lyG : ∀ ch ∈ LY.circuit.channelsWithGuarantees, ch ∈ chips
  lyR : LY.circuit.channelsWithRequirements = []

/-- **The step's guarantees are finished in `below`**: the rounds' channels by the five tables, the
premises' by the chips. -/
theorem step_fin {nP nO lab : ℕ} {mp : HeadMergeP} {u : WsUnit}
    [NeZero mp.lay.lk] (hlab : lab < 2 ^ 48) (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32))
    (balance : Balance (F P)) (R : ℕ) {RO : RecOpen stateHashI mp u} {AD : ADot stateHashI mp u}
    {LY : Lay stateHashI mp} (hC : PremChans RO AD LY) (ch : RawChannel (F P))
    (h : ch ∈ (step R (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithGuarantees) :
    ch ∈ (below hlab hwk balance (nP := nP) (nO := nO)).finished := by
  rcases step_guar_split R _ _ ch h with h | h
  · rcases rounds_guar lab mp (lt_P hlab) ch h with rfl | rfl | rfl | rfl | rfl
    · rw [rch_eq sB, below_finished]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    · rw [rch_eq sE, below_finished]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · rw [rch_eq sP, below_finished]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · rw [rch_eq sY, below_finished]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · rw [rch_eq sV, below_finished]
      exact List.mem_cons_self ..
  · rcases merge_guar (lt_P hlab) RO AD LY ch h with h | h | h | h
    · exact chips_below hlab hwk balance h
    · exact chips_below hlab hwk balance (hC.roG ch h)
    · exact chips_below hlab hwk balance (hC.adG ch h)
    · exact chips_below hlab hwk balance (hC.lyG ch h)

/-- **The step pushes nothing**: the rounds gadget, the tape link and (by `PremChans`) the record
premises have no requirement. -/
theorem step_req {lab : ℕ} {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]
    (R : ℕ) (hl : lab < P) {RO : RecOpen stateHashI mp u} {AD : ADot stateHashI mp u}
    {LY : Lay stateHashI mp} (hC : PremChans RO AD LY) :
    (step R (wired lab mp hl) (merge (tapeW mp lab hl) RO AD LY)).channelsWithRequirements = [] := by
  show (roundsC lab mp).channelsWithRequirements ++ ((tlC mp).channelsWithRequirements ++
    RO.circuit.channelsWithRequirements ++ AD.circuit.channelsWithRequirements ++
    LY.circuit.channelsWithRequirements) = []
  rw [hC.roR, hC.adR, hC.lyR]
  rfl

/-! ## 6. The ensemble -/

section Ens

variable {lab : ℕ} (ft : ℕ) {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]
  (hlab : lab < 2 ^ 48) (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) (R : ℕ)
  (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u) (LY : Lay stateHashI mp)
  (hC : PremChans RO AD LY) (Inv : S → Prop) (hI : InvKept mp Inv)
  (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
  {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
  (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
  (hnm : ∀ s : String, name ++ s ∉ names0)
  (hstepN : ∀ ch ∈ (step R (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithGuarantees ++
      (step R (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithRequirements,
      ch.name ≠ name)
  (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
  (stepHint : Var (Msg (Cut R)) (F P) →
      SH (wired lab mp (lt_P hlab)).Hr (merge (tapeW mp lab (lt_P hlab)) RO AD LY).Hm (Cell (F P)))
  (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
  (stepPad : StepIn (Cut R) (SH (wired lab mp (lt_P hlab)).Hr (merge (tapeW mp lab (lt_P hlab)) RO AD LY).Hm) (F P))
  (entryPad : EnIn (Cut R) (F P)) (exitPad : ExIn (Cut R) unit (F P))
  (balance : Balance (F P))

/-- **The K11 kind at today's instance** (as `soundness_today_wired`'s `hv`): hash `stateHashI`,
its BLAKE2b cut digest, chunk `1` of `cuts2`, `RG := wired`, `MG := merge (tapeW …) RO AD LY`. -/
abbrev kindK : Kind nP nO (rel R Inv stateHashI stateHashI_inStatement) (cuts2 (lab := lab) (ft := ft) (mp := mp))
    (sb R) Start Finish 1 (Cut R) (Holds R Inv stateHashI stateHashI_inStatement) 1 1 name :=
  kind R Inv (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY) stateHashI_inStatement hI rfl
    (gadget R h2 hL) (cuts2 (lab := lab) (ft := ft) (mp := mp)) 1 (by decide)
    (cuts2_pos (lab := lab) (ft := ft) (mp := mp)) (cuts2_len (lab := lab) (ft := ft) (mp := mp))
    Start Finish hfin name hstepN hG stepHint entryHint stepPad entryPad exitPad

local notation "KK" => kindK ft hlab R RO AD LY Inv hI h2 hL Start Finish hfin name hstepN hG stepHint entryHint
  stepPad entryPad exitPad

local notation "BB" => below hlab hwk balance (nP := nP) (nO := nO)

/-- **The K11 chunk ensemble**: the chips, the five round-fact tables, the kind's VM (entry, step,
exit, chain `name`; the verifier pushes `(0, digIn)` and pulls `(3, digOut)`). -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (BB).addVm (KK).vm (name_fresh hlab hwk balance name hnm)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (chips_below hlab hwk balance (gChansK R h2 hL (std_entry_guar _ _ ch h)))
        · exact List.mem_cons_of_mem _ (step_fin hlab hwk balance R hC ch h)
        · exact List.mem_cons_of_mem _ (chips_below hlab hwk balance (gChansK R h2 hL (std_exit_guar _ _ ch h))))
    (by
      have hfr : name ∉ (BB).channels.map (·.name) := name_fresh hlab hwk balance name hnm
      have hnf : (KK).vm.channel.toRaw ∉ (BB).finished :=
        fun h => hfr (List.mem_map.mpr ⟨_, (BB).finished_subset h, rfl⟩)
      have key : ∀ ch, ch = (KK).vm.channel.toRaw →
          ch ∈ (KK).vm.channel.toRaw :: (BB).channels ∧ ch ∉ (BB).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., hnf⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · have h' : ch ∈ (step R (wired lab mp (lt_P hlab))
            (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithRequirements := h
        rw [step_req R (lt_P hlab) hC] at h'
        exact absurd h' (by simp)
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      show ((name ++ ":entry") :: (name ++ ":step") :: (name ++ ":exit") ::
        (BB).tables.map (·.circuit.name)).Nodup
      rw [below_tnames]
      exact names_nodup name hnm)

local notation "EN" bb:max => ensemble ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG
  stepHint entryHint stepPad entryPad exitPad bb

/-- **Ensemble soundness** (at `balance`): `soundness_today_wired` at this ensemble, `hv := rfl`,
`hA` by cases on the thirteen tables. -/
theorem ensemble_soundness :
    (EN balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) :=
  soundness_today_wired (ft := ft) (lt_P hlab) R Inv RO AD LY hI h2 hL Start Finish hfin name hstepN hG
    stepHint entryHint stepPad entryPad exitPad (EN balance) rfl (by
      intro c hc _ _
      have hc' : c ∈ [(KK).entryC, (KK).stepC, (KK).exitC, rcomp hlab dV .nothing okV,
          rcomp hlab (dY mp) .elems (okY hwk), rcomp hlab (dP mp) .elems (okP hwk),
          rcomp hlab (dE mp) .join (okE hwk), rcomp hlab (dB mp) .elems (okB hwk),
          Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component,
          bytes.component] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        trivial)

/-- The tables, channels and verifier do not depend on the balance check the ensemble was built
for. -/
theorem ensemble_indep (b b' : Balance (F P)) : (EN b).ensemble = (EN b').ensemble := rfl

/-- **K11's chunk soundness at every balance check** on the ensemble built for any balance `b`
(ruling 172; not `Ledger.ChunkSoundR`, which needs every chunk of `cuts2`). -/
theorem chunkSoundR (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (EN b).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) := by
  intro balance'
  rw [ensemble_indep ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG stepHint
    entryHint stepPad entryPad exitPad b balance']
  exact ensemble_soundness ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG
    stepHint entryHint stepPad entryPad exitPad balance'

end Ens

end FlashVerify.Lane.Head.K11Ensemble
