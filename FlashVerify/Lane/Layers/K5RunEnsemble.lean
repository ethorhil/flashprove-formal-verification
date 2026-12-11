import FlashVerify.Lane.Layers.K5RunStep
import FlashVerify.Pilot.RoundFactD
import FlashVerify.Pilot.ChunkVmEx
import FlashVerify.Pilot.ChipBase

/-!
# K5-C: the K5 PSC-round chunk kind, its ensemble and soundness

* `kind`: the standard many-row kind (`ChunkVm.Std.kind`) of `k5Q` with the step row
  `K5RunStep.step`, chunk 0 of `cuts5`, `n` steps of one position, chain `chain:k5`; the cut
  digests go through a gadget `G : CutDigest.Gadget H` (the hash a parameter, CS-0).
* The ensemble (instance: BLAKE2b, `CutDigest.blake2b`, `H = stateHashI`): the hash chips
  (`ChipBase.base`), the "PSC round" round-fact row (`RoundFactD.row`, 9 message words, counter as
  a cell, kind `elems`, no work, `Kb` blocks), and the kind's VM.
* **`ensemble_soundness`**: at every balance check, every public tuple meets `Compose.ChunkSpecR`
  for the run (the ledger's `ChunkSoundR` entry for this chunk).

Parameters: label `lab`, first chain round `r0` (with `r0 + n < P`), entry `e` (one element drawn,
no positions/trits/non-zero draws), blocks `Kb` (`3 ≤ 4 Kb`), the cap `n`, the number `m > 0` of
challenges kept. The same layout as K4-C's (`K4ChunkEnsemble`), at 9 words.
-/

namespace FlashVerify.Lane.Layers.K5C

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
def chainName : String := "chain:k5"

theorem round_ne (s : String) : "round:" ++ s ≠ chainName := by
  intro h
  have h2 := congrArg String.toList h
  rw [String.toList_append] at h2
  have h3 : "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] := by first | rfl | decide | simp
  have h4 : chainName.toList = ['c', 'h', 'a', 'i', 'n', ':', 'k', '5'] := by
    first | rfl | decide | simp [chainName]
  rw [h3, h4] at h2
  simp at h2


/-- A name not starting with `round:` is no round channel's (lean-pitfalls: `simp` does not decide
`"round:" ++ e.name = "bytes"` at a generic entry; the literal's characters by `rfl`). -/
theorem round_ne_of (s t : String) (l : List Char) (hl : t.toList = l)
    (ht : l.take 6 ≠ ['r', 'o', 'u', 'n', 'd', ':']) : "round:" ++ s ≠ t := by
  have h3 : "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] := by first | rfl | decide | simp
  intro h
  apply ht
  rw [← hl, ← h, String.toList_append, h3]
  try rfl

theorem rn_bf (s : String) : ¬("round:" ++ s = "blake2b_f") :=
  round_ne_of s _ ['b', 'l', 'a', 'k', 'e', '2', 'b', '_', 'f'] (by first | rfl | decide | simp) (by decide)
theorem nr_bf (s : String) : ¬("blake2b_f" = "round:" ++ s) := fun h => rn_bf s h.symm
theorem rn_xor (s : String) : ¬("round:" ++ s = "xor64") :=
  round_ne_of s _ ['x', 'o', 'r', '6', '4'] (by first | rfl | decide | simp) (by decide)
theorem nr_xor (s : String) : ¬("xor64" = "round:" ++ s) := fun h => rn_xor s h.symm
theorem rn_bg (s : String) : ¬("round:" ++ s = "blake2b_g") :=
  round_ne_of s _ ['b', 'l', 'a', 'k', 'e', '2', 'b', '_', 'g'] (by first | rfl | decide | simp) (by decide)
theorem nr_bg (s : String) : ¬("blake2b_g" = "round:" ++ s) := fun h => rn_bg s h.symm
theorem rn_bx (s : String) : ¬("round:" ++ s = "byte_xor") :=
  round_ne_of s _ ['b', 'y', 't', 'e', '_', 'x', 'o', 'r'] (by first | rfl | decide | simp) (by decide)
theorem nr_bx (s : String) : ¬("byte_xor" = "round:" ++ s) := fun h => rn_bx s h.symm
theorem rn_by (s : String) : ¬("round:" ++ s = "bytes") :=
  round_ne_of s _ ['b', 'y', 't', 'e', 's'] (by first | rfl | decide | simp) (by decide)
theorem nr_by (s : String) : ¬("bytes" = "round:" ++ s) := fun h => rn_by s h.symm
theorem rn_ck (s : String) : ¬("round:" ++ s = "chain:k5") :=
  round_ne_of s _ ['c', 'h', 'a', 'i', 'n', ':', 'k', '5'] (by first | rfl | decide | simp) (by decide)
theorem nr_ck (s : String) : ¬("chain:k5" = "round:" ++ s) := fun h => rn_ck s h.symm
theorem rn_cke (s : String) : ¬("round:" ++ s = "chain:k5:entry") :=
  round_ne_of s _ ['c', 'h', 'a', 'i', 'n', ':', 'k', '5', ':', 'e', 'n', 't', 'r', 'y'] (by first | rfl | decide | simp) (by decide)
theorem nr_cke (s : String) : ¬("chain:k5:entry" = "round:" ++ s) := fun h => rn_cke s h.symm
theorem rn_cks (s : String) : ¬("round:" ++ s = "chain:k5:step") :=
  round_ne_of s _ ['c', 'h', 'a', 'i', 'n', ':', 'k', '5', ':', 's', 't', 'e', 'p'] (by first | rfl | decide | simp) (by decide)
theorem nr_cks (s : String) : ¬("chain:k5:step" = "round:" ++ s) := fun h => rn_cks s h.symm
theorem rn_ckx (s : String) : ¬("round:" ++ s = "chain:k5:exit") :=
  round_ne_of s _ ['c', 'h', 'a', 'i', 'n', ':', 'k', '5', ':', 'e', 'x', 'i', 't'] (by first | rfl | decide | simp) (by decide)
theorem nr_ckx (s : String) : ¬("chain:k5:exit" = "round:" ++ s) := fun h => rn_ckx s h.symm

variable (lab r0 : ℕ) (e : Fmt.Entry) (Kb : ℕ) (n m : ℕ) (hm : 0 < m) (hE : e.drawE = 1)

/-- The step's guarantees: the round channel and the `bytes` lookup (the words' range checks). -/
theorem step_guar (c : RawChannel (F P))
    (h : c ∈ (step lab r0 e Kb m hE).channelsWithGuarantees) :
    c = (roundChannel 9 e false .elems 0 Kb).toRaw ∨ c = bytes.channel.toRaw := by
  revert h
  simp only [step, stepElaborated, Rnd3.circuit, Rnd3.elaborated, ElemW.circuit, ElemW.elaborated,
    circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

theorem step_req (c : RawChannel (F P))
    (h : c ∈ (step lab r0 e Kb m hE).channelsWithRequirements) : False := by
  simp [step] at h

theorem stepN : ∀ ch ∈ (step lab r0 e Kb m hE).channelsWithGuarantees ++
    (step lab r0 e Kb m hE).channelsWithRequirements, ch.name ≠ chainName := by
  intro ch h
  rcases List.mem_append.mp h with h | h
  · rcases step_guar lab r0 e Kb m hE ch h with rfl | rfl
    · exact round_ne _
    · simp [chainName, bytes, Channel.toRaw, Lookup.channel]
  · exact (step_req lab r0 e Kb m hE ch h).elim

/-! ## Hints -/

abbrev shW : ℕ := ProvableType.size (SH e)
abbrev cutW : ℕ := ProvableType.size (K5Cut m)

/-- The entry row's hint cells: the chunk's first cut cells (hint table `k5in`, one row). -/
def entryHint (_ : Var (Msg (K5Cut m)) (F P)) : K5Cut m (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k5in" (cutW m) (.const 0) j))

/-- A step row's hint cells: row `k` of the hint table `k5step` (row 0 unused), the round's
message words, nonce, next chain value and drawn element. -/
def stepHint (msg : Var (Msg (K5Cut m)) (F P)) : SH e (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k5step" (shW e) (.val (.expr msg.k)) j))

/-! ## The kind -/

theorem hsb : ∀ y, (sb5 m).enc y =
    Ledger.stateBytesCanon (CutDigest.rel (R5 m).toR.Cells) y := fun _ => rfl

variable {H : CutHashI} (G : CutDigest.Gadget H (K5Cut m)) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ chainName)
  {nP nO : ℕ} (hlab : lab < 2 ^ 48) (hr : r0 + n < P) (hn : n + 2 < P)
  (stepPad : StepIn (K5Cut m) (SH e) (F P)) (entryPad : EnIn (K5Cut m) (F P))
  (exitPad : ExIn (K5Cut m) unit (F P))

/-- **The K5 PSC-round chunk kind**: chunk 0 of `cuts5`, `n` steps of one position, chain
`chain:k5`, cut digests through the gadget `G` (hash `H`, a parameter). -/
def kind : Kind nP nO (R5 m).toR (cuts5 lab r0 e Kb n) (sb5 m)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K5Cut m) (R5 m).toR.Rel 1 n chainName :=
  ChunkVm.Std.kind (R5 m).toR G (cuts5 lab r0 e Kb n) (sb5 m)
    (fun _ _ => True) (fun _ _ => True) 0 (hsb m) hH (fun _ _ x => ⟨_, trivial, rfl⟩)
    (fun _ _ _ => trivial) 1 n chainName hn (by simp [cuts5]) (step lab r0 e Kb m hE)
    (fun _ _ => trivial)
    (step_ok lab r0 e Kb n m hm hE hlab hr)
    (stepN lab r0 e Kb m hE) hG (stepHint e m) (entryHint m)
    stepPad entryPad exitPad

/-! ## The instance: BLAKE2b cut digests, the round-fact row, the ensemble -/

section Inst

variable (hmL : m < 2 ^ 32)

/-- Passed by hand to `CutDigest.blake2b`: instance search does not find it at a generic `m`
(lean-pitfalls). -/
theorem neZ : NeZero (ProvableType.size (K5Cut m)) := ⟨by rw [k5Cut_size]; omega⟩

theorem size2 : 2 ≤ ProvableType.size (K5Cut m) := by rw [k5Cut_size]; omega

include hmL in
theorem sizeL : 8 * (ProvableType.size (K5Cut m) + 2) < 2 ^ 64 := by rw [k5Cut_size]; omega

/-- The cut-digest gadget on the K5 cut cells, today's hash. -/
def gadget : CutDigest.Gadget stateHashI (K5Cut m) := @CutDigest.blake2b (K5Cut m) _ (neZ m) (size2 m) (sizeL m hmL)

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

/-- "PSC round": 9 message words, kind `elems`, no work, `Kb` verifier blocks, one element drawn. -/
def rowR : GeneralFormalCircuit (F P) (RoundFactD.RowIn 9) unit :=
  RoundFactD.row 9 lab .elems 0 Kb e (by norm_num) (Or.inl rfl) hlab (Or.inl (by decide)) hp ht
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
abbrev chR : Channel (F P) (RoundMsg 9 e false) := roundChannel 9 e false .elems 0 Kb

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
    gChannel, rn_bf, nr_bf, rn_xor, nr_xor, rn_bg, nr_bg, rn_bx, nr_bx, rn_by, nr_by, rn_ck, nr_ck, rn_cke, nr_cke, rn_cks, nr_cks, rn_ckx, nr_ckx]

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
        compR, rowR, RoundFactD.row, bytes, byteXor, rn_bf, nr_bf, rn_xor, nr_xor, rn_bg, nr_bg, rn_bx, nr_bx, rn_by, nr_by, rn_ck, nr_ck, rn_cke, nr_cke, rn_cks, nr_cks, rn_ckx, nr_ckx])
  |>.markFinished (rcR e Kb) (List.mem_cons_self ..)

theorem below_channels : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels =
    rcR e Kb :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below_finished : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished =
    rcR e Kb :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below_tables : (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables =
    compR lab e Kb hE hlab hp ht hNZ hK :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

/-- **The K5 chunk kind at the BLAKE2b instance.** -/
abbrev kindI : Kind nP nO (R5 m).toR (cuts5 lab r0 e Kb n) (sb5 m)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K5Cut m) (R5 m).toR.Rel 1 n chainName :=
  kind lab r0 e Kb n m hm hE (gadget m hmL) rfl (gadget_names m hmL) hlab hr hn stepPad entryPad exitPad

/-! ## The ensemble -/

/-- The chain's name is new below. -/
theorem fresh : (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP)
      (nO := nO)).vm.channel.name ∉
    (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels.map (·.name) := by
  rw [below_channels]
  simp only [ChipBase.base_channels, Kind.vm, chain, List.map_cons, List.mem_cons, not_or]
  refine ⟨fun h => round_ne e.name h.symm, ?_⟩
  simp [chainName, bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel,
    Narrow.gChannel, rn_bf, nr_bf, rn_xor, nr_xor, rn_bg, nr_bg, rn_bx, nr_bx, rn_by, nr_by, rn_ck, nr_ck, rn_cke, nr_cke, rn_cks, nr_cks, rn_ckx, nr_ckx]

theorem notFin : (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP)
      (nO := nO)).vm.channel.toRaw ∉
    (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished :=
  fun h => fresh lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance
    (List.mem_map.mpr ⟨_, (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw) :
    ch ∈ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished := by
  rw [below_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP)
      (nO := nO)).vm.tables ++ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables =
    [(kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).entryC,
      (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).stepC,
      (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).exitC,
      compR lab e Kb hE hlab hp ht hNZ hK, Narrow.fComponent, Narrow.xComponent, Narrow.gComponent,
      byteXor.component, bytes.component] := rfl

/-- **The K5 PSC-round chunk ensemble**: the chips, the round-fact row, the kind's VM. -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).addVm
    (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).vm
    (fresh lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht' ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht' ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := k5Q lab r0 e Kb n) (R5 m).toR
              (gadget m hmL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _ (gFin lab e Kb hE hlab hp ht hNZ hK balance
            (gChans m hmL (std_entry_guar (Q := k5Q lab r0 e Kb n) (R5 m).toR (gadget m hmL) ch h2)))
        · rcases step_guar lab r0 e Kb m hE ch h with rfl | rfl
          · exact List.mem_cons_of_mem _ (by rw [below_finished]; exact List.mem_cons_self ..)
          · exact List.mem_cons_of_mem _ (gFin lab e Kb hE hlab hp ht hNZ hK balance (Or.inl rfl))
        · have h2 : ch ∈ (ChunkVm.Std.exit (Q := k5Q lab r0 e Kb n) (R5 m).toR
              (gadget m hmL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _ (gFin lab e Kb hE hlab hp ht hNZ hK balance
            (gChans m hmL (std_exit_guar (Q := k5Q lab r0 e Kb n) (R5 m).toR (gadget m hmL) ch h2))))
    (by
      have key : ∀ ch, ch = (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL
            (nP := nP) (nO := nO)).vm.channel.toRaw →
          ch ∈ (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP)
            (nO := nO)).vm.channel.toRaw ::
            (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).channels ∧
          ch ∉ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad
          hmL hp ht hNZ hK balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht' ch hch => key ch ?_⟩
      rcases tables_req _ t ht' ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, compR, rowR,
        RoundFactD.row, circuit_norm, chainName, rn_bf, nr_bf, rn_xor, nr_xor, rn_bg, nr_bg, rn_bx, nr_bx, rn_by, nr_by, rn_ck, nr_ck, rn_cke, nr_cke, rn_cks, nr_cks, rn_ckx, nr_ckx])

/-- **Ensemble soundness of the K5 PSC-round chunk.** At every balance check, the public tuple
`(pub, digIn, digOut)` meets `Compose.ChunkSpecR` for the run: every state behind `digIn` reaches,
by the run's `n` rounds (upstream's `queryW`, `drawRound` and the masked round), a state behind
`digOut`, or a BLAKE2b collision. -/
theorem ensemble_soundness :
    (ensemble lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance
      (nP := nP) (nO := nO)).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (R5 m).toR (cuts5 lab r0 e Kb n) (sb5 m) (fun _ _ => True) (fun _ _ => True) 0) :=
  (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP) (nO := nO)).soundness
    (ensemble lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK balance)
    rfl (by
      intro c hc _ _
      have hc' : c ∈ (kindI lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL (nP := nP)
          (nO := nO)).vm.tables ++ (below lab e Kb hE hlab hp ht hNZ hK (nP := nP) (nO := nO) balance).tables := hc
      rw [tables_eq] at hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- The tables, channels and verifier of the K5 PSC-round chunk do not depend on the balance check. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK b
      (nP := nP) (nO := nO)).ensemble =
    (ensemble lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK b'
      (nP := nP) (nO := nO)).ensemble := rfl

/-- **`ensemble_soundness` at every balance check** for the ensemble built at one `b`. -/
theorem ensemble_soundness' (b : Balance (F P)) :
    ∀ balance' : Balance (F P),
    (ensemble lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK b
      (nP := nP) (nO := nO)).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR (R5 m).toR (cuts5 lab r0 e Kb n) (sb5 m) (fun _ _ => True) (fun _ _ => True) 0) := by
  intro balance'
  rw [ensemble_indep lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK b balance']
  exact ensemble_soundness lab r0 e Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL hp ht hNZ hK
    balance'

end Inst

end FlashVerify.Lane.Layers.K5C
