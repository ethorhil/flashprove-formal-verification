import FlashVerify.Lane.Layers.K5GroupEns
import FlashVerify.Pilot.ChunkVmFrameKind

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5 group Duty, piece P1: the FRAMED K5 group kind, its ensemble and soundness (ruling 260)

**Layer: the chunk (CLean ensemble) layer.** Everything here is about one K5 group chunk's ensemble
and what its balance check gives about the public tuple; nothing here is about the run `Q`, the
chain-1 cut, or the converters (P2-P5).

The K5 group kind `kindG` (`K5GroupMK.lean`) sits at chunk `1` of `cutsG` (chunk `0` empty). The
frame wrapper `MKind.frame` (`Pilot/ChunkVmFrameKind.lean`) needs a kind at chunk `i.succ` of
`Join.shiftCuts cuts`, with progress-form ends `E : ProgEnds` and `K.ends = E.toEnds`.

* `cuts1`: the group's ONE-chunk local cut schedule (`0 … 162`). `cutsG_eq_shift`:
  `cutsG = shiftCuts cuts1` (an equation, not a definitional one: `cutsG.pos` is an `if`,
  `shiftCuts`'s a `match`).
* `endsP`: the standard ends (`Ends.progStd`'s arguments, unfolded) as a `ProgEnds` at chunk
  `(0 : Fin 1).succ` of `shiftCuts cuts1`; `kindS`: `kindG` re-stated there. Only `ends` and `mono`
  mention the cuts (`MKind`, ChunkVmM.lean:1368-1369); every other field is `kindG`'s, so the
  step circuits, their duties (`stepS`) and the plan check are literally K5's proved ones
  (`kindS_step`, `kindS_check`: `rfl`). This is the "redefinition" option of the P1 brief: a cast of
  `kindG` along `cutsG_eq_shift` would block the `rfl`/`simp` table lemmas below.
* `kindF`: `MKind.frame bf kindS endsP rfl frameG_names hintHG`, at chunk `(0 : Fin 1).succ` of
  `frameCuts cuts1` over `withFrame (Q5G …) Fr`. `Fr` and its `BlobFor` stay PARAMETERS: the run
  frame K5 carries is `lensProof .one`'s, whose handle `fhB .one` is a `QFrameData` field
  (QFrame.lean:125) with no concrete instance yet; P2 instantiates them.
* `ensembleF`: K5's chips, plan table, round-fact rows and log table (`baseG2`, unchanged) plus
  `kindF`'s VM. `ensembleF_soundness`, `ensembleF_indep`, `ensembleF_soundness'` (ruling 172).

Static parameters `lab r0 wk n0` stay parameters (instance values: P4/P7, instantiation
obligations per ruling 260 Q4).
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open FlashVerify.Contract
open FlashVerify.Contract.Join
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg EnIn ExIn name_ok)
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Pilot.ChunkVmFrame
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## 1. The one-chunk local cuts and the shifted kind -/

section Shift

variable (lab r0 wk n0 : ℕ)

/-- The group's one-chunk local cut schedule: chunk `0` is the group's 162 rounds. -/
def cuts1 : Cuts (Q5G lab r0 wk n0) 1 where
  pos i := if i = 0 then 0 else 162
  zero := rfl
  last := rfl
  mono i hi := by
    interval_cases i <;> simp

theorem cuts_ext {Q : SeqSpec} {N : ℕ} {c c' : Cuts Q N} (h : c.pos = c'.pos) : c = c' := by
  cases c; cases c'; cases h; rfl

/-- **`cutsG` is the shift of `cuts1`** (as positions: `0, 0, 162, …`). -/
theorem cutsG_eq_shift : cutsG lab r0 wk n0 = shiftCuts (cuts1 lab r0 wk n0) := by
  apply cuts_ext
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    show (if j + 1 ≤ 1 then 0 else 162) = (if j = 0 then 0 else 162)
    by_cases h : j = 0
    · subst h; rfl
    · rw [if_neg (by omega), if_neg h]

/-- The framed chunk's index: `1 = (0 : Fin 1).succ`. -/
abbrev i1 : Fin 1 := 0

theorem start_vacS (nP nO : ℕ) : i1.succ.val = 0 →
    ∀ (pub : PubIn nP nO (F P)) (x : R5G.Cells (F P)), ∃ s, True ∧ R5G.Rel x s :=
  fun h => absurd h (by decide)

/-- **The standard ends at chunk `1` of `shiftCuts cuts1`**, as a `ProgEnds`: exactly the arguments
`Ends.progStd` passes to `Ends.prog` (chain `k5g`, BLAKE2b cut digests `gadG`, no start test, no
finish test), so `endsP.toEnds` is `endsG` at the shifted cuts. -/
def endsP (nP nO : ℕ) : ProgEnds nP nO R5G (shiftCuts (cuts1 lab r0 wk n0)) sbG (fun _ _ => True)
    (fun _ _ => True) i1.succ GCut R5G.Rel (fun j => j) 162 "k5g" where
  hP := pBig
  h0 := rfl
  hn := rfl
  HE := R5G.Cells
  HX := unit
  entry := ChunkVm.Std.entry (Q := Q5G lab r0 wk n0) R5G gadG
  exit := ChunkVm.Std.exit (Q := Q5G lab r0 wk n0) R5G gadG
  entryA _ _ := trivial
  entryS := ChunkVm.Std.entryOK (Q := Q5G lab r0 wk n0) R5G gadG sbG hsbG rfl (fun _ _ => True) i1.succ (start_vacS nP nO)
  entryN := name_ok (ChunkVm.Std.entry (Q := Q5G lab r0 wk n0) R5G gadG) "k5g"
    (by simpa [ChunkVm.Std.entry, ChunkVm.Std.entryMain, circuit_norm] using gadG_names)
  exitA _ _ := trivial
  exitS := ChunkVm.Std.exitOK (Q := Q5G lab r0 wk n0) R5G gadG sbG hsbG rfl (fun _ _ => True) i1.succ (fun _ _ _ => trivial)
  exitN := name_ok (ChunkVm.Std.exit (Q := Q5G lab r0 wk n0) R5G gadG) "k5g"
    (by simpa [ChunkVm.Std.exit, ChunkVm.Std.exitMain, circuit_norm] using gadG_names)
  entryHint := entryHintG
  exitHint _ := ()
  entryPad := padEn
  exitPad := padEx

variable (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P) (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P)

/-- **`kindG` at chunk `1` of `shiftCuts cuts1`**: ends `endsP.toEnds`; every other field (plan
check, steps, step duties, hints) is `kindG`'s. -/
def kindS (nP nO : ℕ) : MKind nP nO R5G (shiftCuts (cuts1 lab r0 wk n0)) sbG (fun _ _ => True)
    (fun _ _ => True) i1.succ GCut R5G.Rel (fun j => j) 162 "k5g" NC 2 where
  ends := (endsP lab r0 wk n0 nP nO).toEnds
  mono j _ := ⟨Nat.zero_le j, Nat.le_succ j⟩
  check := (kindG lab r0 wk n0 hlab hr hA nP nO).check
  off := (kindG lab r0 wk n0 hlab hr hA nP nO).off
  hP := pBig
  hpos := (kindG lab r0 wk n0 hlab hr hA nP nO).hpos
  H := HK
  tag := tagC
  hnames := by
    have e : (List.ofFn fun s : Fin NC => "k5g" ++ ":step:" ++ tagC s) = ["k5g:step:a", "k5g:step:b",
        "k5g:step:c", "k5g:step:d", "k5g:step:e", "k5g:step:f", "k5g:step:g", "k5g:step:h", "k5g:step:i",
        "k5g:step:j", "k5g:step:k", "k5g:step:l", "k5g:step:m", "k5g:step:n", "k5g:step:o", "k5g:step:p",
        "k5g:step:q"] := by decide
    simp only [ProgEnds.toEnds, endsP, Ends.prog, entryCompG, entryRowR, exitCompG, exitRowR, e]
    decide
  step := (kindG lab r0 wk n0 hlab hr hA nP nO).step
  stepA := (kindG lab r0 wk n0 hlab hr hA nP nO).stepA
  stepS := (kindG lab r0 wk n0 hlab hr hA nP nO).stepS
  stepN := (kindG lab r0 wk n0 hlab hr hA nP nO).stepN
  checkN := (kindG lab r0 wk n0 hlab hr hA nP nO).checkN
  stepHint := stepHintG
  stepPad := stepPadG

/-- The shifted kind's steps are K5's (`stepK`). -/
theorem kindS_step (nP nO : ℕ) :
    (kindS lab r0 wk n0 hlab hr hA nP nO).step = (kindG lab r0 wk n0 hlab hr hA nP nO).step := rfl

/-- The shifted kind's plan check is K5's (`k5g:plan` on `planG n0`). -/
theorem kindS_check (nP nO : ℕ) :
    (kindS lab r0 wk n0 hlab hr hA nP nO).check = (kindG lab r0 wk n0 hlab hr hA nP nO).check := rfl

end Shift

/-! ## 2. The framed kind -/

theorem frameG_chans {ch : RawChannel (F P)} (h : ch ∈ frameG.circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [frameG, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- The frame's cut-digest gadget uses no channel named `k5g` (`MKind.frame`'s `hG`). -/
theorem frameG_names : ∀ ch ∈ frameG.circuit.channelsWithGuarantees ++
    frameG.circuit.channelsWithRequirements, ch.name ≠ "k5g" := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases frameG_chans h with rfl | rfl | rfl <;>
      simp [bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- The hint for the framed entry's handle cells (witness generation only; hint table `k5gh`,
one row): the frame handle the prover supplies. Soundness does not read it. -/
def hintHG (_ : Var (Msg (FrC GCut)) (F P)) : Digest32 (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k5gh" (ProvableType.size Digest32) (.const 0) j))

section Framed

variable (lab r0 wk n0 : ℕ) (hlab : lab < 2 ^ 48) (hr : r0 + 163 < P)
  (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P) {Fr : Type} (bf : Ledger.BlobFor Fr)

/-- **The framed K5 group kind**: `MKind.frame` of `kindS` (ends `endsP`, `hE := rfl`), at chunk
`1` of `frameCuts cuts1`, over `withFrame (Q5G …) Fr`. Cut cells `FrameCells` (the K5 cut digest
and the frame handle), carried cells `FrC GCut` (K5's cells and the handle cells). -/
def kindF (nP nO : ℕ) : MKind nP nO (frameRel (L := Q5G lab r0 wk n0) R5G sbG bf) (frameCuts (Fr := Fr) (cuts1 lab r0 wk n0))
    frameSb StartW (FinishW (L := Q5G lab r0 wk n0) (R := R5G) (sb := sbG) (Finish := fun _ _ => True)) i1.succ (FrC GCut) (frameRC (L := Q5G lab r0 wk n0) R5G.Rel bf)
    (fun j => j) 162 "k5g" NC 2 :=
  MKind.frame bf (kindS lab r0 wk n0 hlab hr hA nP nO) (endsP lab r0 wk n0 nP nO) rfl frameG_names
    hintHG

end Framed

/-! ## 3. The framed ensemble -/

section Ens

/-- The wrapped entry's guarantees: the inner entry's and the frame gadget's. -/
theorem frameEntry_guar {C HE : TypeMap} [ProvableType C] [ProvableType HE]
    (entry : GeneralFormalCircuit (F P) HE (ChunkVm.EOut C)) (ch : RawChannel (F P))
    (h : ch ∈ (frameEntry entry).channelsWithGuarantees) :
    ch ∈ entry.channelsWithGuarantees ∨ ch ∈ frameG.circuit.channelsWithGuarantees := by
  simpa [frameEntry, frameEntryMain, frameEntryElaborated, circuit_norm] using h

/-- The wrapped exit's guarantees: the inner exit's and the frame gadget's. -/
theorem frameExit_guar {C HX : TypeMap} [ProvableType C] [ProvableType HX]
    (exit : GeneralFormalCircuit (F P) (ChunkVm.XH C HX) Digest32) (ch : RawChannel (F P))
    (h : ch ∈ (frameExit exit).channelsWithGuarantees) :
    ch ∈ exit.channelsWithGuarantees ∨ ch ∈ frameG.circuit.channelsWithGuarantees := by
  simpa [frameExit, frameExitMain, frameExitElaborated, circuit_norm] using h

/-- The wrapped step's guarantees are the lane step's. -/
theorem frameStep_guar {C H : TypeMap} [ProvableType C] [ProvableType H] {q : ℕ}
    (step : GeneralFormalCircuit (F P) (StepA C H q) C) (ch : RawChannel (F P))
    (h : ch ∈ (frameStep step).channelsWithGuarantees) : ch ∈ step.channelsWithGuarantees := by
  simpa [frameStep, frameMain, frameElaborated, circuit_norm] using h

variable (lab r0 wk n0 : ℕ) (hwk : wk = 0 ∨ (16 ≤ wk ∧ wk ≤ 32)) (hlab : lab < 2 ^ 48)
variable {nP nO : ℕ} (balance : Balance (F P))
variable (hr : r0 + 163 < P) (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P)
  {Fr : Type} (bf : Ledger.BlobFor Fr)

/-- The framed kind at this instance. -/
abbrev kindFI := kindF lab r0 wk n0 hlab hr hA bf nP nO

theorem frameG_fin {ch : RawChannel (F P)} (h : ch ∈ frameG.circuit.channelsWithGuarantees) :
    ch ∈ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
  apply fin_of_base
  rw [baseG1_finished, ChipBase.base_finished]
  rcases frameG_chans h with rfl | rfl | rfl <;> simp

theorem vm_nameF : (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.name = "k5g" :=
  rfl

theorem freshF : (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.name ∉
    (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).channels.map (·.name) := by
  rw [vm_nameF]
  have h := freshG lab r0 wk n0 hwk hlab balance hr hA (nP := nP) (nO := nO)
  rwa [vm_name] at h

theorem notFinF : (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw ∉
    (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := fun h =>
  freshF lab r0 wk n0 hwk hlab balance hr hA bf
    (List.mem_map.mpr ⟨_, (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished_subset h,
      rfl⟩)

open FlashVerify.Pilot.ChunkVmEx (std_entry_guar std_exit_guar)

theorem tables_guarF (t : Component (F P))
    (ht : t ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw ::
      (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · simp only [kindF, MKind.frame, ProgEnds.frame, ProgEnds.toEnds, Ends.prog, entryCompG,
      entryRowR, entryElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    have key : ∀ c, c ∈ (frameEntry (endsP lab r0 wk n0 nP nO).entry).channelsWithGuarantees →
        c ∈ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := fun c hc => by
      rcases frameEntry_guar _ c hc with hc | hc
      · exact gadG_fin lab wk n0 hwk hlab balance
          (std_entry_guar (Q := Q5G lab r0 wk n0) R5G gadG c hc)
      · exact frameG_fin lab wk n0 hwk hlab balance hc
    rcases h with h | h <;>
      first
        | exact h ▸ List.mem_cons_self ..
        | exact List.mem_cons_of_mem _ (key ch h)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_guar _ s ch h with h | h | h
    · exact h ▸ List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (fin_of_base lab wk n0 hwk hlab balance ?_)
      rw [planL_ch n0 s ch h, baseG1_finished]
      exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ ?_
      have h' := frameStep_guar _ ch h
      rcases stepK_guar lab r0 wk s ch h' with rfl | rfl | rfl
      · exact fin_of_aux lab wk n0 hwk hlab balance
          ⟨auxRF lab wk hwk hlab s, List.mem_append_left _ (List.mem_ofFn.mpr ⟨s, rfl⟩), rfl⟩
      · obtain ⟨a, ha, he⟩ := logCh_mem s
        exact fin_of_aux lab wk n0 hwk hlab balance ⟨a, List.mem_append_right _ ha, he⟩
      · apply fin_of_base
        rw [baseG1_finished, ChipBase.base_finished]
        simp
  · simp only [kindF, MKind.frame, ProgEnds.frame, ProgEnds.toEnds, Ends.prog, exitCompG,
      exitRowR, exitElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · exact h ▸ List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ ?_
      rcases frameExit_guar _ ch h with h | h
      · exact gadG_fin lab wk n0 hwk hlab balance
          (std_exit_guar (Q := Q5G lab r0 wk n0) R5G gadG ch h)
      · exact frameG_fin lab wk n0 hwk hlab balance h

theorem tables_reqF (t : Component (F P))
    (ht : t ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · have h' : ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw ::
        ((ChunkVm.Std.entry (Q := Q5G lab r0 wk n0) R5G gadG).channelsWithRequirements ++
          frameG.circuit.channelsWithRequirements) := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) ++ [] from h') (by simp)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_req _ s ch h with h | h | h
    · exact h
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
    · rw [show ((kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).step s).channelsWithRequirements
        = [] from stepK_req lab r0 wk s] at h
      simp at h
  · have h' : ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw ::
        ((ChunkVm.Std.exit (Q := Q5G lab r0 wk n0) R5G gadG).channelsWithRequirements ++
          frameG.circuit.channelsWithRequirements) := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) ++ [] from h') (by simp)

theorem ver_guarF (ch : RawChannel (F P))
    (h : ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.verifier.channelsWithGuarantees) :
    ch = (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindFI, kindF, MKind.frame, ProgEnds.frame, ProgEnds.toEnds, Ends.prog, verifierR,
    circuit_norm] at h ⊢
  exact h

theorem ver_reqF (ch : RawChannel (F P))
    (h : ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.verifier.channelsWithRequirements) :
    ch = (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindFI, kindF, MKind.frame, ProgEnds.frame, ProgEnds.toEnds, Ends.prog, verifierR,
    circuit_norm] at h ⊢
  exact h

theorem namesF : (((kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.tables ++
    (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).tables).map (·.circuit.name)).Nodup := by
  rw [List.map_append, MKind.vm_tables, MKind.names_eq, baseG2, addAux_tables_eq, List.map_append,
    List.map_reverse, List.map_map]
  rw [show ((·.circuit.name) ∘ (·.comp) : AuxT → String) = (·.comp.circuit.name) from rfl,
    auxG_comp_names, baseTNames]
  show (["k5g" ++ ":entry", "k5g:step:a", "k5g:step:b", "k5g:step:c", "k5g:step:d", "k5g:step:e",
      "k5g:step:f", "k5g:step:g", "k5g:step:h", "k5g:step:i", "k5g:step:j", "k5g:step:k", "k5g:step:l",
      "k5g:step:m", "k5g:step:n", "k5g:step:o", "k5g:step:p", "k5g:step:q", "k5g" ++ ":exit"] ++
      (auxNames.reverse ++ ["k5g:plan", "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"])).Nodup
  decide

/-- **The framed K5 group chunk's ensemble**: K5's chips, plan table, round-fact rows and log table
(`baseG2`, as in `ensembleG`), and the framed kind's VM. -/
def ensembleF : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (baseG2 lab wk n0 hwk hlab balance).addVm (kindFI lab r0 wk n0 hlab hr hA bf).vm
    (freshF lab r0 wk n0 hwk hlab balance hr hA bf)
    ⟨fun ch hch => by rw [ver_guarF lab r0 wk n0 hlab hr hA bf ch hch]; exact List.mem_cons_self ..,
      fun t ht ch hch => tables_guarF lab r0 wk n0 hwk hlab balance hr hA bf t ht ch hch⟩
    (by
      have key : ∀ ch, ch = (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw →
          ch ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.channel.toRaw ::
            (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).channels ∧
          ch ∉ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFinF lab r0 wk n0 hwk hlab balance hr hA bf⟩
      exact ⟨fun ch hch => key ch (ver_reqF lab r0 wk n0 hlab hr hA bf ch hch),
        fun t ht ch hch => key ch (tables_reqF lab r0 wk n0 hlab hr hA bf t ht ch hch)⟩)
    (namesF lab r0 wk n0 hwk hlab balance hr hA bf)

/-- **Ensemble soundness of the framed K5 group chunk** (chunk layer). At every balance check the
public tuple `(pub, digIn, digOut)` meets `ChunkSpecR` at chunk `1` of `frameCuts cuts1` over
`withFrame (Q5G …) Fr`: every framed state `(t, f)` whose wrapped cut cells (K5 cut digest, frame
handle) are behind `digIn` reaches, by the group's 162 rounds of `Q5G` with the frame `f` kept, a
framed state `(t', f)` behind `digOut` (whose inner digest stands for K5 cells of `t'` and whose
handle is `f`'s), or a BLAKE2b / handle-hash collision.

**Non-vacuity test.** If this were false, a balanced ensemble could carry a frame handle into a
different frame, or a K5 record to a state no 162-round `Q5G` run reaches, and still pass: P2's
`MidFrame` adapter would then take a mid cut at local `0` to a mid cut at local `162` with no run
between them. The spec is not trivially true: `frameRel`'s handle clause pins `f` by
`bf.handle stateHashI`, and `ChunkSpecR` requires the `Q5G` segment `0 … 162`. -/
theorem ensembleF_soundness :
    (ensembleF lab r0 wk n0 hwk hlab balance hr hA bf (nP := nP) (nO := nO)).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (frameRel (L := Q5G lab r0 wk n0) R5G sbG bf) (frameCuts (Fr := Fr) (cuts1 lab r0 wk n0)) frameSb StartW
        (FinishW (L := Q5G lab r0 wk n0) (R := R5G) (sb := sbG) (Finish := fun _ _ => True)) i1.succ) :=
  MKind.frame_soundness bf (kindS lab r0 wk n0 hlab hr hA nP nO) (endsP lab r0 wk n0 nP nO) rfl
    frameG_names hintHG (ensembleF lab r0 wk n0 hwk hlab balance hr hA bf) rfl (by
      intro c hc
      have hc' : c ∈ (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm.tables ++
          (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).tables := hc
      rcases List.mem_append.mp hc' with h | h
      · exact (kindFI lab r0 wk n0 hlab hr hA bf (nP := nP) (nO := nO)).vm_assumptions c h
      · rcases (addAux_tables _ _ _ _ _ _ _ c).mp h with h | ⟨a, ha, rfl⟩
        · rw [show (baseG1 n0 (nP := nP) (nO := nO) balance).tables = [(planL "k5g:plan" (planG n0)).component,
              Narrow.fComponent, Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component]
              from rfl] at h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> trivial
        · simp only [auxG, List.mem_append, List.mem_ofFn, logsG, List.mem_cons, List.not_mem_nil,
            or_false] at ha
          rcases ha with ⟨s, rfl⟩ | ha
          · intros; trivial
          · rcases ha with rfl <;> intros <;> trivial)

/-- The tables, channels and verifier of the framed ensemble do not depend on the balance check
(ruling 172). -/
theorem ensembleF_indep (b b' : Balance (F P)) :
    (ensembleF lab r0 wk n0 hwk hlab b hr hA bf (nP := nP) (nO := nO)).ensemble =
      (ensembleF lab r0 wk n0 hwk hlab b' hr hA bf (nP := nP) (nO := nO)).ensemble := rfl

/-- **`ensembleF_soundness` at every balance check** for the ensemble built at one `b` (ruling 172;
chunk layer). Non-vacuity as for `ensembleF_soundness`. -/
theorem ensembleF_soundness' (b : Balance (F P)) :
    ∀ balance' : Balance (F P),
    (ensembleF lab r0 wk n0 hwk hlab b hr hA bf (nP := nP) (nO := nO)).ensemble.Soundness balance'
      (fun _ _ => True)
      (ChunkSpecR (frameRel (L := Q5G lab r0 wk n0) R5G sbG bf) (frameCuts (Fr := Fr) (cuts1 lab r0 wk n0)) frameSb StartW
        (FinishW (L := Q5G lab r0 wk n0) (R := R5G) (sb := sbG) (Finish := fun _ _ => True)) i1.succ) := by
  intro balance'
  rw [ensembleF_indep lab r0 wk n0 hwk hlab hr hA bf b balance']
  exact ensembleF_soundness lab r0 wk n0 hwk hlab balance' hr hA bf

end Ens

end FlashVerify.Lane.Layers.K5G
