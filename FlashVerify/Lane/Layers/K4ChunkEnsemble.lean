import FlashVerify.Lane.Layers.K4ChunkStep
import FlashVerify.Pilot.RoundFactD
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase

/-!
# K4-C: the K4 PSC-round chunk kind, its ensemble and `chunkSoundR`

* `kind`: the standard many-row kind (`ChunkVm.Std.kind`) of `k4Q` with the step row
  `K4ChunkStep.step`, chunk 0 of `cuts4`, `n` steps of one position, chain `chain:k4`; the cut
  digests go through a gadget `G : CutDigest.Gadget H` (the hash a parameter, CS-0).
* The ensemble (instance: BLAKE2b, `CutDigest.blake2b`, `H = stateHashI`): the hash chips
  (`ChipBase.base`), the "PSC round" round-fact row (`RoundFactD.row`, counter as a cell, kind
  `elems`, no work, `Kb` blocks), and the kind's VM.
* `ensemble_soundness`: at every balance check, every public tuple meets `ChunkSpecR` for the run.
* `chunkSoundR`: the ledger's `ChunkSoundR` entry.

Parameters: label `lab`, first chain round `r0` (with `r0 + n < P`), entry `e` (one element drawn,
no positions/trits; at the stored instance `RoundFactD.K3.ePSC`), blocks `Kb` (`3 ≤ 4 Kb`), the
weight's kind `atPt`, the cap `n`, the point length `m > 0`.
-/

namespace FlashVerify.Lane.Layers.K4C

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.E3 (Ext)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind entryComp stepComp exitComp
  entryRow stepRow exitRow chain)
open FlashVerify.Pilot.ChunkVmEx (ver_guar ver_req tables_guar tables_req std_entry_guar std_exit_guar)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- The chain's name. -/
def chainName : String := "chain:k4"

theorem round_ne (s : String) : "round:" ++ s ≠ chainName := by
  intro h
  have h2 := congrArg String.toList h
  rw [String.toList_append] at h2
  have h3 : "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] := by first | rfl | decide | simp
  have h4 : chainName.toList = ['c', 'h', 'a', 'i', 'n', ':', 'k', '4'] := by
    first | rfl | decide | simp [chainName]
  rw [h3, h4] at h2
  simp at h2

theorem round_ne_of (s t : String) (ht : t.toList.head? ≠ some 'r') : "round:" ++ s ≠ t := by
  intro h
  apply ht
  rw [← h, String.toList_append]
  rfl

theorem hd_ne (t : String) (c : Char) (hc : c ≠ 'r') (h : t.toList.head? = some c) :
    t.toList.head? ≠ some 'r' := by
  rw [h]; intro h'; exact hc (Option.some.inj h')

/-- A round channel's name is none of the chips' names. -/
theorem rname_ok (s : String) :
    ¬"round:" ++ s = "blake2b_f" ∧ ¬"round:" ++ s = "xor64" ∧ ¬"round:" ++ s = "blake2b_g" ∧
      ¬"round:" ++ s = "byte_xor" ∧ ¬"round:" ++ s = "bytes" :=
  ⟨round_ne_of _ _ (hd_ne _ 'b' (by decide) rfl), round_ne_of _ _ (hd_ne _ 'x' (by decide) rfl),
    round_ne_of _ _ (hd_ne _ 'b' (by decide) rfl), round_ne_of _ _ (hd_ne _ 'b' (by decide) rfl),
    round_ne_of _ _ (hd_ne _ 'b' (by decide) rfl)⟩

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (atPt : Bool) (n m : ℕ) (hm : 0 < m)
  (hE : e.drawE = 1)

/-- The step's guarantees: the round channel and the `bytes` lookup (the words' range checks). -/
theorem step_guar (c : RawChannel (F P))
    (h : c ∈ (step lab r0 e Kb atPt m hm hE).channelsWithGuarantees) :
    c = (roundChannel 6 e false .elems 0 Kb).toRaw ∨ c = bytes.channel.toRaw := by
  revert h
  simp only [step, stepElaborated, ElemW.circuit, ElemW.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

theorem step_req (c : RawChannel (F P))
    (h : c ∈ (step lab r0 e Kb atPt m hm hE).channelsWithRequirements) : False := by
  simp [step] at h

theorem stepN : ∀ ch ∈ (step lab r0 e Kb atPt m hm hE).channelsWithGuarantees ++
    (step lab r0 e Kb atPt m hm hE).channelsWithRequirements, ch.name ≠ chainName := by
  intro ch h
  rcases List.mem_append.mp h with h | h
  · rcases step_guar lab r0 e Kb atPt m hm hE ch h with rfl | rfl
    · exact round_ne _
    · simp [chainName, bytes, Channel.toRaw, Lookup.channel]
  · exact (step_req lab r0 e Kb atPt m hm hE ch h).elim

/-! ## Hints -/

abbrev shW : ℕ := ProvableType.size (SH e)
abbrev cutW : ℕ := ProvableType.size (K4Cut m)

/-- The entry row's hint cells: the chunk's first cut cells (hint table `k4in`, one row). -/
def entryHint (_ : Var (Msg (K4Cut m)) (F P)) : K4Cut m (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k4in" (cutW m) (.const 0) j))

/-- A step row's hint cells: row `k` of the hint table `k4step` (row 0 unused), the round's
message words, nonce, next chain value and drawn element. -/
def stepHint (msg : Var (Msg (K4Cut m)) (F P)) : SH e (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k4step" (shW e) (.val (.expr msg.k)) j))

/-! ## The kind -/

theorem hsb : ∀ y, (sb4 m).enc y =
    Ledger.stateBytesCanon (CutDigest.rel (R4 m).toR.Cells) y := fun _ => rfl

variable {H : CutHashI} (G : CutDigest.Gadget H (K4Cut m)) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ chainName)
  {nP nO : ℕ} (hlab : lab < 2 ^ 48) (hr : r0 + n < P) (hn : n + 2 < P)
  (stepPad : StepIn (K4Cut m) (SH e) (F P)) (entryPad : EnIn (K4Cut m) (F P))
  (exitPad : ExIn (K4Cut m) unit (F P))

/-- **The K4 PSC-round chunk kind**: chunk 0 of `cuts4`, `n` steps of one position, chain
`chain:k4`, cut digests through the gadget `G` (hash `H`, a parameter). -/
def kind : Kind nP nO (R4 m).toR (cuts4 lab r0 e Kb atPt n) (sb4 m)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K4Cut m) (R4 m).toR.Rel 1 n chainName :=
  ChunkVm.Std.kind (R4 m).toR G (cuts4 lab r0 e Kb atPt n) (sb4 m)
    (fun _ _ => True) (fun _ _ => True) 0 (hsb m) hH (fun _ _ x => ⟨_, trivial, rfl⟩)
    (fun _ _ _ => trivial) 1 n chainName hn (by simp [cuts4]) (step lab r0 e Kb atPt m hm hE)
    (fun _ _ => trivial)
    (step_ok lab r0 e Kb atPt n m hm hE hlab hr)
    (stepN lab r0 e Kb atPt m hm hE) hG (stepHint e m) (entryHint m)
    stepPad entryPad exitPad

/-! ## The instance: BLAKE2b cut digests, the round-fact row, the ensemble -/

section Inst

variable (hmL : m < 2 ^ 32)

theorem size_ne : ProvableType.size (K4Cut m) ≠ 0 := by rw [k4Cut_size]; omega

theorem size2 : 2 ≤ ProvableType.size (K4Cut m) := by rw [k4Cut_size]; omega

include hmL in
theorem sizeL : 8 * (ProvableType.size (K4Cut m) + 2) < 2 ^ 64 := by rw [k4Cut_size]; omega

/-- The cut-digest gadget on the K4 cut cells, today's hash. -/
def gadget : CutDigest.Gadget stateHashI (K4Cut m) :=
  @CutDigest.blake2b (K4Cut m) _ ⟨size_ne m⟩ (size2 m) (sizeL m hmL)

/-- **The cut digest's guarantees**: only `bytes`, `xor64` and `blake2b_f`. -/
theorem gChans {ch : RawChannel (F P)} (h : ch ∈ (gadget m hmL).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadget, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadget_names : ∀ ch ∈ (gadget m hmL).circuit.channelsWithGuarantees ++
    (gadget m hmL).circuit.channelsWithRequirements, ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans m hmL h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

variable (hp : e.poss = 0) (ht : e.trits = 0) (hNZ : e.drawNZ = 0) (hK : 3 ≤ 4 * Kb)

include hE hK in
theorem hK' : 3 * e.drawE ≤ 4 * Kb := by rw [hE]; omega

include hE hNZ in
theorem hle : e.drawNZ ≤ e.drawE := by omega

/-- "PSC round": 6 message words, kind `elems`, no work, `Kb` verifier blocks, one element drawn. -/
def rowR : GeneralFormalCircuit (F P) (RoundFactD.RowIn 6) unit :=
  RoundFactD.row 6 lab .elems 0 Kb e (by norm_num) (Or.inl rfl) hlab (Or.inl (by decide)) hp ht
    (by decide) (by decide) (hle e hE hNZ) (hK' e Kb hE hK)

theorem rowR_guar (c : RawChannel (F P)) (h : c ∈ (rowR lab e Kb hE hlab hp ht hNZ hK).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowR, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The round channel the step row pulls. -/
abbrev chR : Channel (F P) (RoundMsg 6 e false) := roundChannel 6 e false .elems 0 Kb

/-- A round row's cells, from the pulled round message. -/
def roundInputOf {k : ℕ} {e' : Fmt.Entry} (msg : Var (RoundMsg k e' false) (F P)) :
    RoundFactD.RowIn k (Cell (F P)) :=
  ⟨Slice.cell msg.r, msg.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    msg.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell msg.nonce.lo, Slice.cell msg.nonce.hi⟩, .multiplicity⟩

def compR : Component (F P) where
  circuit := rowR lab e Kb hE hlab hp ht hNZ hK
  generation := .demand { trigger := .pull, channel := chR e Kb, input msg := pure (roundInputOf msg) }

variable (balance : Balance (F P))

abbrev rcR : RawChannel (F P) := (chR e Kb).toRaw

theorem rcR_fresh : (rcR e Kb).name ∉ (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels]
  simp [rcR, chR, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel,
    gChannel] <;> first | exact rname_ok e.name | exact rname_ok _ | exact fun h => round_ne e.name h.symm | exact round_ne e.name

/-- The chips and the "PSC round" round-fact row, its channel finished. -/
def below : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  ChipBase.base (ChunkPub nP nO) balance
  |>.addChannel (rcR e Kb) (rcR_fresh e Kb balance)
  |>.addTable (compR lab e Kb hE hlab hp ht hNZ hK)
    (fun c hc => by
      show c ∈ (ChipBase.base (ChunkPub nP nO) balance).finished
      rw [ChipBase.base_finished]
      rcases rowR_guar lab e Kb hE hlab hp ht hNZ hK c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (compR lab e Kb hE hlab hp ht hNZ hK).circuit.channelsWithRequirements = [rcR e Kb] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => rcR_fresh e Kb balance
        (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (ChipBase.base (ChunkPub nP nO) balance).tables.map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        compR, rowR, RoundFactD.row, bytes, byteXor] <;> first | exact rname_ok e.name | exact rname_ok _ | exact fun h => round_ne e.name h.symm | exact round_ne e.name)
  |>.markFinished (rcR e Kb) (List.mem_cons_self ..)

theorem below_channels : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels =
    rcR e Kb :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below_finished : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished =
    rcR e Kb :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below_tables : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables =
    compR lab e Kb hE hlab hp ht hNZ hK :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

/-- **The K4 chunk kind at the BLAKE2b instance.** -/
abbrev kindI : Kind nP nO (R4 m).toR (cuts4 lab r0 e Kb atPt n) (sb4 m)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K4Cut m) (R4 m).toR.Rel 1 n chainName :=
  kind lab r0 e Kb atPt n m hm hE (gadget m hmL) rfl (gadget_names m hmL) hlab hr hn stepPad entryPad exitPad

theorem fresh : (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.channel.name ∉ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, chain]
  simp [chainName, rcR, chR, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel,
    xChannel, fChannel, gChannel] <;> first | exact rname_ok e.name | exact rname_ok _ | exact fun h => round_ne e.name h.symm | exact round_ne e.name

theorem notFin : (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.channel.toRaw ∉ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished :=
  fun h => fresh lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance
    (List.mem_map.mpr ⟨_, (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished := by
  rw [below_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.tables ++ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables =
    [(kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).entryC, (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).stepC, (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).exitC, compR lab e Kb hE hlab hp ht hNZ hK,
      fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- **The K4 chunk ensemble**: the chips, the "PSC round" round-fact row, the kind's VM (entry,
step, exit on chain `chain:k4`; the verifier pushes `(0, digIn)` and pulls `(n + 2, digOut)`). -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).addVm (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm
    (fresh lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht' ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht' ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := k4Q lab r0 e Kb atPt n) (R4 m).toR
              (gadget m hmL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab e Kb hE hlab hp ht hNZ hK balance (gChans m hmL (std_entry_guar (Q := k4Q lab r0 e Kb atPt n)
              (R4 m).toR (gadget m hmL) ch h2)))
        · refine List.mem_cons_of_mem _ ?_
          rcases step_guar lab r0 e Kb atPt m hm hE ch h with h' | h'
          · rw [h', below_finished]; exact List.mem_cons_self ..
          · exact gFin lab e Kb hE hlab hp ht hNZ hK balance (Or.inl h')
        · have h2 : ch ∈ (ChunkVm.Std.exit (Q := k4Q lab r0 e Kb atPt n) (R4 m).toR
              (gadget m hmL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab e Kb hE hlab hp ht hNZ hK balance (gChans m hmL (std_exit_guar (Q := k4Q lab r0 e Kb atPt n)
              (R4 m).toR (gadget m hmL) ch h2))))
    (by
      have key : ∀ ch, ch = (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.channel.toRaw →
          ch ∈ (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.channel.toRaw :: (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels ∧ ch ∉ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad
          exitPad hmL hp ht hNZ hK balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht' ch hch => key ch ?_⟩
      rcases tables_req _ t ht' ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · exact (step_req lab r0 e Kb atPt m hm hE ch h).elim
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        compR, rowR, RoundFactD.row, chainName] <;>
        exact ⟨fun h => round_ne_of _ _ (hd_ne _ 'c' (by decide) rfl) h.symm,
          fun h => round_ne_of _ _ (hd_ne _ 'c' (by decide) rfl) h.symm,
          fun h => round_ne_of _ _ (hd_ne _ 'c' (by decide) rfl) h.symm, rname_ok e.name⟩)

/-- **Ensemble soundness** at every balance check: each public tuple `(pub, digIn, digOut)` meets
`ChunkSpecR` for the run of K4 "PSC round" rounds, chunk 0 of `cuts4`: every part state behind
`digIn` reaches, by `n` rounds (upstream's query, draw and flat round), a part state behind
`digOut` (or a BLAKE2b collision). -/
theorem ensemble_soundness :
    (ensemble lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK
      (nP := nP) (nO := nO) balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (R4 m).toR (cuts4 lab r0 e Kb atPt n) (sb4 m)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kindI lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm.tables ++ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- The tables, channels and verifier do not depend on the balance check. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK
      (nP := nP) (nO := nO) b).ensemble =
    (ensemble lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK
      (nP := nP) (nO := nO) b').ensemble := rfl

/-- **The K4 PSC-round run's `ChunkSoundR`** on the VM ensemble (built for any balance `b`). -/
theorem chunkSoundR (b : Balance (F P)) :
    Ledger.ChunkSoundR (R4 m).toR
      (fun _ => (ensemble lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK
        (nP := nP) (nO := nO) b).ensemble)
      (cuts4 lab r0 e Kb atPt n) (sb4 m) (fun _ _ => True) (fun _ _ => True) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indep lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad
    exitPad hmL hp ht hNZ hK b balance']
  exact ensemble_soundness lab r0 e Kb atPt n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht
    hNZ hK balance'

end Inst

end FlashVerify.Lane.Layers.K4C
