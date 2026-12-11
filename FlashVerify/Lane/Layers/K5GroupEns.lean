import FlashVerify.Lane.Layers.K5GroupMK
import FlashVerify.Lane.Layers.K5GroupAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K5-C: the K5 group step's ensemble and its soundness

The hash chips (`ChipBase.base`), the plan table `k5g:plan`, the 17 round-fact rows (one per code,
`RoundFactD.row` at the code's entry) and the log table `log:0:10` (`LogTable.component 0 10`; every
update is pulled one block at a time), added by `addAux`; then the kind's VM. **`ensemble_soundness`**: at every balance check the
public tuple meets `ChunkSpecR` for the group's 162 rounds.
-/

namespace FlashVerify.Lane.Layers.K5G

open OnBytes (E zeroE oneE)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVmM
open Air.Flat

theorem nW_ok : ∀ s : Fin NC, 8 * nWC s + 32 < 2 ^ 64 := by decide
theorem kind_ok : ∀ s : Fin NC, kindC s ≠ .seeds ∧ kindC s ≠ .sealed := by decide
theorem nz_ok : ∀ s : Fin NC, (entC s).drawNZ ≤ (entC s).drawE ∧ 3 * (entC s).drawE ≤ 4 * KbC s := by
  decide
theorem nothing_ok : ∀ s : Fin NC, kindC s ≠ .nothing ∨ (opC s).drawn = 0 := by decide

variable (lab r0 wk n0 : ℕ) (hwk : wk = 0 ∨ (16 ≤ wk ∧ wk ≤ 32)) (hlab : lab < 2 ^ 48)

include hwk in
theorem work_ok (s : Fin NC) : workC wk s = 0 ∨ (16 ≤ workC wk s ∧ workC wk s ≤ 32) := by
  unfold workC
  split_ifs
  · exact Or.inl rfl
  · exact hwk

theorem k_ok (s : Fin NC) : kindC s ≠ .nothing ∨ workC wk s = 0 := by
  rcases nothing_ok s with h | h
  · exact Or.inl h
  · exact Or.inr (by simp [workC, h])

/-- A round row's cells, from the pulled round message (as `K5RunEnsemble.roundInputOf`). -/
def rInputOf {k : ℕ} {e' : Fmt.Entry} (msg : Var (RoundMsg k e' false) (F P)) :
    RoundFactD.RowIn k (Air.Flat.WitnessGeneration.Cell (F P)) :=
  ⟨Slice.cell msg.r, msg.rho.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    msg.msg.map fun w => ⟨Slice.cell w.lo, Slice.cell w.hi⟩,
    ⟨Slice.cell msg.nonce.lo, Slice.cell msg.nonce.hi⟩, .multiplicity⟩

/-- Code `s`'s round-fact row. -/
def rowRF (s : Fin NC) : GeneralFormalCircuit (F P) (RoundFactD.RowIn (nWC s)) unit :=
  RoundFactD.row (nWC s) lab (kindC s) (workC wk s) (KbC s) (entC s) (nW_ok s) (work_ok wk hwk s) hlab
    (k_ok wk s) rfl rfl (kind_ok s).1 (kind_ok s).2 (nz_ok s).1 (nz_ok s).2

def compRF (s : Fin NC) : Component (F P) where
  circuit := rowRF lab wk hwk hlab s
  generation := .demand { trigger := .pull, channel := roundChannel (nWC s) (entC s) false (kindC s) (workC wk s) (KbC s), input msg := pure (rInputOf msg) }

def auxRF (s : Fin NC) : AuxT where
  ch := rndCh wk s
  cons := inferInstance
  comp := compRF lab wk hwk hlab s
  hreq := rfl
  hguar c h := rf_guar lab (entC s) (workC wk s) (KbC s) (nWC s) (kindC s) (nW_ok s) (work_ok wk hwk s)
    hlab (k_ok wk s) rfl rfl (kind_ok s).1 (kind_ok s).2 (nz_ok s).1 (nz_ok s).2 c h

/-- A log table of `L` cells per update. -/
def auxL (L : ℕ) (h : 10 ≤ 0 + L) : AuxT where
  ch := (LogTable.logChannel 0 L).toRaw
  cons := inferInstance
  comp := LogTable.component 0 L (by norm_num) h
  hreq := rfl
  hguar c hc := lt_guar L (by norm_num) h c hc

/-- The one log table: every code pulls `log:0:10` once per block of its update (`HA.PullN` for
the multi-block codes `a d e f h i j k p`). -/
def logsG : List AuxT :=
  [auxL 10 (by norm_num)]

theorem logCh_mem (s : Fin NC) : ∃ a ∈ logsG, logChK s = a.ch := by
  rw [logChK_eq]
  fin_cases s
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩
  · exact ⟨auxL 10 (by norm_num), by simp [logsG], rfl⟩

/-- All side tables. -/
def auxG : List AuxT := List.ofFn (auxRF lab wk hwk hlab) ++ logsG

variable {nP nO : ℕ} (balance : Balance (F P))

/-- The hash chips and the plan table. -/
def baseG1 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addLookup (planL "k5g:plan" (planG n0))
    (by
      rw [show (ChipBase.base (ChunkPub nP nO) balance).tables = [Narrow.fComponent, Narrow.xComponent,
        Narrow.gComponent, byteXor.component, bytes.component] from rfl]
      simp [planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])
    (by simp [ChipBase.base_channels, planL, bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel,
      Narrow.fChannel, Narrow.gChannel])

theorem baseG1_finished : (baseG1 n0 (nP := nP) (nO := nO) balance).finished =
    (planL "k5g:plan" (planG n0)).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl

theorem baseG1_channels : (baseG1 n0 (nP := nP) (nO := nO) balance).channels =
    (planL "k5g:plan" (planG n0)).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl

theorem chipsG1 : ChipsFin (baseG1 n0 (nP := nP) (nO := nO) balance) := by
  rw [ChipsFin, baseG1_finished, ChipBase.base_finished]
  simp

/-! ## Names -/

/-- The side tables' channel names (closed form). -/
def auxNames : List String :=
  (List.ofFn fun s : Fin NC => "round:" ++ (opC s).name ++ "#" ++ tagC s) ++
    ["log:0:10"]

theorem auxG_ch_names : (auxG lab wk hwk hlab).map (·.ch.name) = auxNames := by
  simp only [auxG, List.map_append, List.map_ofFn]
  rfl

theorem auxG_comp_names : (auxG lab wk hwk hlab).map (·.comp.circuit.name) = auxNames := by
  simp only [auxG, List.map_append, List.map_ofFn]
  rfl

theorem auxNames_nodup : auxNames.Nodup := by decide

theorem baseNames : (baseG1 n0 (nP := nP) (nO := nO) balance).channels.map (·.name) =
    ["k5g:plan", "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"] := by
  rw [baseG1_channels, ChipBase.base_channels]
  rfl

theorem baseTNames : (baseG1 n0 (nP := nP) (nO := nO) balance).tables.map (·.circuit.name) =
    ["k5g:plan", "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"] := by
  rfl

theorem aux_fresh : ∀ x ∈ auxNames, x ∉ ["k5g:plan", "blake2b_f", "xor64", "blake2b_g", "byte_xor",
    "bytes"] := by decide

/-- The chips, the plan table and the side tables. -/
def baseG2 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addAux (baseG1 n0 balance) (chipsG1 n0 balance) (auxG lab wk hwk hlab)
    (fun a ha => by
      rw [baseNames]
      exact aux_fresh _ (by rw [← auxG_ch_names lab wk hwk hlab]; exact List.mem_map.mpr ⟨a, ha, rfl⟩))
    (by rw [auxG_ch_names]; exact auxNames_nodup)
    (fun a ha => by
      rw [baseTNames]
      exact aux_fresh _ (by rw [← auxG_comp_names lab wk hwk hlab]; exact List.mem_map.mpr ⟨a, ha, rfl⟩))
    (by rw [auxG_comp_names]; exact auxNames_nodup)

theorem fin_of_aux {c : RawChannel (F P)} (h : ∃ a ∈ auxG lab wk hwk hlab, c = a.ch) :
    c ∈ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished :=
  (addAux_finished _ _ _ _ _ _ _ c).mpr (Or.inr h)

theorem fin_of_base {c : RawChannel (F P)} (h : c ∈ (baseG1 n0 (nP := nP) (nO := nO) balance).finished) :
    c ∈ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished :=
  (addAux_finished _ _ _ _ _ _ _ c).mpr (Or.inl h)

variable (hr : r0 + 163 < P) (hA : ∀ e ∈ planG n0, e.2[0] + e.2[1] + 300 < P)

/-- The kind at this instance. -/
abbrev kindI := kindG lab r0 wk n0 hlab hr hA nP nO

theorem gadG_fin {ch : RawChannel (F P)} (h : ch ∈ gadG.circuit.channelsWithGuarantees) :
    ch ∈ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
  apply fin_of_base
  rw [baseG1_finished, ChipBase.base_finished]
  rcases gadG_chans h with rfl | rfl | rfl <;> simp

theorem vm_name : (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.name = "k5g" := rfl

theorem notFinG : (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw ∉
    (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
  intro h
  rcases (addAux_finished _ _ _ _ _ _ _ _).mp h with h | ⟨a, ha, he⟩
  · rw [baseG1_finished, ChipBase.base_finished] at h
    simp [MKind.vm, vmL, chainOf, kindG, endsG, Ends.progStd, Ends.prog, planL, bytes, byteXor, Channel.toRaw,
      Lookup.channel, Narrow.xChannel, Narrow.fChannel, Narrow.gChannel] at h
  · have hn : a.ch.name ∈ auxNames := by
      rw [← auxG_ch_names lab wk hwk hlab]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
    have e2 := congrArg RawChannel.name he
    rw [show (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw.name = "k5g" from rfl]
      at e2
    rw [← e2] at hn
    revert hn
    decide

theorem freshG : (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.name ∉
    (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).channels.map (·.name) := by
  rw [vm_name]
  intro h
  obtain ⟨c, hc, hn⟩ := List.mem_map.mp h
  rcases (addAux_channels _ _ _ _ _ _ _ c).mp hc with h1 | ⟨a, ha, rfl⟩
  · have : c.name ∈ (baseG1 n0 (nP := nP) (nO := nO) balance).channels.map (·.name) :=
      List.mem_map.mpr ⟨c, h1, rfl⟩
    rw [baseNames, hn] at this
    revert this
    decide
  · have : a.ch.name ∈ auxNames := by
      rw [← auxG_ch_names lab wk hwk hlab]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hn] at this
    revert this
    decide

open FlashVerify.Pilot.ChunkVmEx (std_entry_guar std_exit_guar)

theorem tables_guarG (t : Component (F P)) (ht : t ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw ::
      (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · simp only [kindI, kindG, endsG, Ends.progStd, Ends.prog, entryCompG, entryRowR, entryElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact h ▸ List.mem_cons_self ..
        | exact List.mem_cons_of_mem _ (gadG_fin lab wk n0 hwk hlab balance
            (std_entry_guar (Q := Q5G lab r0 wk n0) R5G gadG ch h))
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_guar _ s ch h with h | h | h
    · exact h ▸ List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ (fin_of_base lab wk n0 hwk hlab balance ?_)
      rw [planL_ch n0 s ch h, baseG1_finished]
      exact List.mem_cons_self ..
    · refine List.mem_cons_of_mem _ ?_
      rcases stepK_guar lab r0 wk s ch h with rfl | rfl | rfl
      · exact fin_of_aux lab wk n0 hwk hlab balance
          ⟨auxRF lab wk hwk hlab s, List.mem_append_left _ (List.mem_ofFn.mpr ⟨s, rfl⟩), rfl⟩
      · obtain ⟨a, ha, he⟩ := logCh_mem s
        exact fin_of_aux lab wk n0 hwk hlab balance ⟨a, List.mem_append_right _ ha, he⟩
      · apply fin_of_base
        rw [baseG1_finished, ChipBase.base_finished]
        simp
  · simp only [kindI, kindG, endsG, Ends.progStd, Ends.prog, exitCompG, exitRowR, exitElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact h ▸ List.mem_cons_self ..
        | exact List.mem_cons_of_mem _ (gadG_fin lab wk n0 hwk hlab balance
            (std_exit_guar (Q := Q5G lab r0 wk n0) R5G gadG ch h))

theorem tables_reqG (t : Component (F P)) (ht : t ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · have h' : ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw ::
        (ChunkVm.Std.entry (Q := Q5G lab r0 wk n0) R5G gadG).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_req _ s ch h with h | h | h
    · exact h
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
    · rw [show ((kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).step s).channelsWithRequirements = []
        from stepK_req lab r0 wk s] at h
      simp at h
  · have h' : ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw ::
        (ChunkVm.Std.exit (Q := Q5G lab r0 wk n0) R5G gadG).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)

theorem ver_guarG (ch : RawChannel (F P))
    (h : ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.verifier.channelsWithGuarantees) :
    ch = (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindI, kindG, endsG, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem ver_reqG (ch : RawChannel (F P))
    (h : ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.verifier.channelsWithRequirements) :
    ch = (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindI, kindG, endsG, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem namesG : (((kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.tables ++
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

/-- **The K5 group step's chunk ensemble**: chips, plan table, round-fact rows, log tables, VM. -/
def ensembleG : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (baseG2 lab wk n0 hwk hlab balance).addVm (kindI lab r0 wk n0 hlab hr hA).vm
    (freshG lab r0 wk n0 hwk hlab balance hr hA)
    ⟨fun ch hch => by rw [ver_guarG lab r0 wk n0 hlab hr hA ch hch]; exact List.mem_cons_self ..,
      fun t ht ch hch => tables_guarG lab r0 wk n0 hwk hlab balance hr hA t ht ch hch⟩
    (by
      have key : ∀ ch, ch = (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw →
          ch ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.channel.toRaw ::
            (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).channels ∧
          ch ∉ (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFinG lab r0 wk n0 hwk hlab balance hr hA⟩
      exact ⟨fun ch hch => key ch (ver_reqG lab r0 wk n0 hlab hr hA ch hch),
        fun t ht ch hch => key ch (tables_reqG lab r0 wk n0 hlab hr hA t ht ch hch)⟩)
    (namesG lab r0 wk n0 hwk hlab balance hr hA)

/-- **Ensemble soundness of the K5 group step.** At every balance check the public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for the group: every state behind `digIn` reaches, by the
group's 162 rounds of `Q5G` (the chain rounds and the small-step `hear`), a state behind `digOut`,
or a BLAKE2b collision. -/
theorem ensemble_soundness :
    (ensembleG lab r0 wk n0 hwk hlab balance hr hA (nP := nP) (nO := nO)).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR R5G (cutsG lab r0 wk n0) sbG (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩) :=
  (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).soundness
    (ensembleG lab r0 wk n0 hwk hlab balance hr hA) rfl (by
      intro c hc
      have hc' : c ∈ (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm.tables ++
          (baseG2 lab wk n0 hwk hlab (nP := nP) (nO := nO) balance).tables := hc
      rcases List.mem_append.mp hc' with h | h
      · exact (kindI lab r0 wk n0 hlab hr hA (nP := nP) (nO := nO)).vm_assumptions c h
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

/-- The tables, channels and verifier of the K5 group step's ensemble do not depend on the balance check. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensembleG lab r0 wk n0 hwk hlab b hr hA (nP := nP) (nO := nO)).ensemble =
      (ensembleG lab r0 wk n0 hwk hlab b' hr hA (nP := nP) (nO := nO)).ensemble := rfl

/-- **`ensemble_soundness` at every balance check** for the ensemble built at one `b`. -/
theorem ensemble_soundness' (b : Balance (F P)) :
    ∀ balance' : Balance (F P),
    (ensembleG lab r0 wk n0 hwk hlab b hr hA (nP := nP) (nO := nO)).ensemble.Soundness balance'
      (fun _ _ => True)
      (ChunkSpecR R5G (cutsG lab r0 wk n0) sbG (fun _ _ => True) (fun _ _ => True) ⟨1, by decide⟩) := by
  intro balance'
  rw [ensemble_indep lab r0 wk n0 hwk hlab hr hA b balance']
  exact ensemble_soundness lab r0 wk n0 hwk hlab balance' hr hA

end FlashVerify.Lane.Layers.K5G
