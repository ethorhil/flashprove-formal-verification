import FlashVerify.Lane.Enc.K1RStep
import FlashVerify.Lane.Enc.K1ChunkEnsemble

/-!
# K1-Cr: the K1 chunk ensemble with its sample rows, at `proof:c1:l0:p1`

As `K1ChunkEnsemble` (the chips, the `SEND seed` / `SEND answer` round-fact rows, reused), with the
kind `kindR`: cut cells `K1CellsR 8 e1 12 nr` (K1-C's 142 cells plus `nr` row cells), relation `RR`
(rows bound by `Bd`), the send circuit `SC` with `SendTieR`.

* `ensemble_soundnessR`: every public tuple meets `ChunkSpecR (RR …)` for chunk 0.
* `chunkSoundRR`: the ledger's `ChunkSoundR` entry.
Both for any `decR`, `SC`, `Bd` with `SendTieR` and `hBd`; `K1RSend` instantiates them with
`Send.circuitRows` (`ensemble_soundnessRS`, `chunkSoundRRS`).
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

variable (nr : ℕ) [NeZero (ProvableType.size (K1CellsR 8 e1 12 nr))]
  (h2 : 2 ≤ ProvableType.size (K1CellsR 8 e1 12 nr))
  (hL : 8 * (ProvableType.size (K1CellsR 8 e1 12 nr) + 2) < 2 ^ 64)

/-- The cut-digest gadget on the K1 cut cells with rows, today's hash. -/
def gadgetR : CutDigest.Gadget stateHashI (K1CellsR 8 e1 12 nr) := CutDigest.blake2b (K1CellsR 8 e1 12 nr) h2 hL

theorem gChansR {ch : RawChannel (F P)} (h : ch ∈ (gadgetR nr h2 hL).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadgetR, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadgetR_names : ∀ ch ∈ (gadgetR nr h2 hL).circuit.channelsWithGuarantees ++
    (gadgetR nr h2 hL).circuit.channelsWithRequirements, ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChansR nr h2 hL h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

variable (lab : ℕ) (hlab : lab < 2 ^ 48) (r0 : ℕ) (hr : r0 + 1 < 2 ^ 48)
  (decR : Fmt.RoundView → Fmt.RoundView → Option RowsK)
  (SC : GeneralFormalCircuit (F P) (SendInR e1 12 nr) unit) (hSA : ∀ x d, SC.Assumptions x d)
  (Bd : SendInR e1 12 nr (F P) → RowsK → Prop) (hBd : ∀ y r r', Bd y r → Bd y r' → r = r')
  (hSC : SendTieR e1 4 12 nr hE SC Bd decR)
  (hSCg : ∀ c ∈ SC.channelsWithGuarantees, c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw)
  (hSCr : SC.channelsWithRequirements = []) (nP nO : ℕ)
  (stepPad : StepIn (K1CellsR 8 e1 12 nr) (SHR 8 e1 e2 12 nr) (F P))
  (entryPad : EnIn (K1CellsR 8 e1 12 nr) (F P)) (exitPad : ExIn (K1CellsR 8 e1 12 nr) unit (F P))

/-- **The K1 chunk kind with rows at `proof:c1:l0:p1`.** -/
abbrev kindIR : Kind nP nO (RR 8 e1 4 12 nr Bd hBd) (cuts1R lab r0 8 e1 e2 144 4 decR) (sb1R 8 e1 12 nr)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K1CellsR 8 e1 12 nr) (RR 8 e1 4 12 nr Bd hBd).Rel 2 1
    chainName :=
  kindR lab r0 8 e1 e2 144 4 12 nr hE SC Bd hBd hSA decR (gadgetR nr h2 hL) rfl (gadgetR_names nr h2 hL)
    hlab hr rfl rfl rfl rfl rfl rfl hSC
    (fun ch h => by
      rcases List.mem_append.mp h with h | h
      · rcases hSCg ch h with rfl | rfl | rfl <;>
          simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
      · rw [hSCr] at h; simp at h)
    stepPad entryPad exitPad

variable (balance : Balance (F P))

theorem freshR : (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
    exitPad).vm.channel.name ∉ (below lab hlab nP nO balance).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, chain]
  simp [chainName, rc1, rc2, ch1, ch2, roundChannel, bytes, byteXor, Channel.toRaw, Lookup.channel,
    xChannel, fChannel, gChannel]

theorem notFinR : (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
    exitPad).vm.channel.toRaw ∉ (below lab hlab nP nO balance).finished :=
  fun h => freshR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad
    balance (List.mem_map.mpr ⟨_, (below lab hlab nP nO balance).finished_subset h, rfl⟩)

theorem tables_eqR : (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
    exitPad).vm.tables ++ (below lab hlab nP nO balance).tables =
    [(kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad).entryC,
      (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad).stepC,
      (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad).exitC,
      compAns lab hlab, compSeed lab hlab, fComponent, xComponent, gComponent, byteXor.component,
      bytes.component] := rfl

/-- **The K1 chunk ensemble with rows.** -/
def ensembleR : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab hlab nP nO balance).addVm
    (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad).vm
    (freshR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2' : ch ∈ (ChunkVm.Std.entry (Q := k1QR lab r0 8 e1 e2 144 4 decR) (RR 8 e1 4 12 nr Bd hBd)
              (gadgetR nr h2 hL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab hlab nP nO balance (gChansR nr h2 hL (std_entry_guar (Q := k1QR lab r0 8 e1 e2 144 4 decR)
              (RR 8 e1 4 12 nr Bd hBd) (gadgetR nr h2 hL) ch h2')))
        · refine List.mem_cons_of_mem _ ?_
          rcases step_guarR lab r0 8 e1 e2 144 12 nr hE SC hSA ch h with h' | h' | h'
          · rw [h', below_finished]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [h', below_finished]; exact List.mem_cons_self ..
          · exact gFin lab hlab nP nO balance (hSCg ch h')
        · have h2' : ch ∈ (ChunkVm.Std.exit (Q := k1QR lab r0 8 e1 e2 144 4 decR) (RR 8 e1 4 12 nr Bd hBd)
              (gadgetR nr h2 hL)).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab hlab nP nO balance (gChansR nr h2 hL (std_exit_guar (Q := k1QR lab r0 8 e1 e2 144 4 decR)
              (RR 8 e1 4 12 nr Bd hBd) (gadgetR nr h2 hL) ch h2'))))
    (by
      have key : ∀ ch, ch = (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad
          entryPad exitPad).vm.channel.toRaw →
          ch ∈ (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
            exitPad).vm.channel.toRaw :: (below lab hlab nP nO balance).channels ∧
          ch ∉ (below lab hlab nP nO balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFinR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO
          stepPad entryPad exitPad balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
      · have h' : ch ∈ SC.channelsWithRequirements := h
        rw [hSCr] at h'; simp at h'
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eqR]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        compSeed, rowSeed, rowS, compAns, rowAns, RoundFactD.row, chainName])

/-- **Ensemble soundness with rows**: each public tuple meets `ChunkSpecR (RR …)` for chunk 0: every
state behind `digIn` reaches, by the two rounds and the decision, a state behind `digOut` whose rows
are the decision's rows, bound to the cut cells (or a BLAKE2b collision). -/
theorem ensemble_soundnessR :
    (ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad
      balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (RR 8 e1 4 12 nr Bd hBd) (cuts1R lab r0 8 e1 e2 144 4 decR) (sb1R 8 e1 12 nr)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad).soundness
    _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kindIR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
      exitPad).vm.tables ++ (below lab hlab nP nO balance).tables := hc
    rw [tables_eqR] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

theorem ensemble_indepR (b b' : Balance (F P)) :
    (ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad
      b).ensemble =
    (ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad exitPad
      b').ensemble := rfl

/-- **The K1 send part's `ChunkSoundR`** with rows. -/
theorem chunkSoundRR (b : Balance (F P)) :
    Ledger.ChunkSoundR (RR 8 e1 4 12 nr Bd hBd)
      (fun _ => (ensembleR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
        exitPad b).ensemble)
      (cuts1R lab r0 8 e1 e2 144 4 decR) (sb1R 8 e1 12 nr) (fun _ _ => True) (fun _ _ => True) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indepR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO
    stepPad entryPad exitPad b balance']
  exact ensemble_soundnessR nr h2 hL lab hlab r0 hr decR SC hSA Bd hBd hSC hSCg hSCr nP nO stepPad entryPad
    exitPad balance'

end FlashVerify.Lane.Enc.K1Chunk.Inst
