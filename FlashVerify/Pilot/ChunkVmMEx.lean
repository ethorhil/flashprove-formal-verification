import FlashVerify.Pilot.ChunkVmM
import FlashVerify.Pilot.ChunkVmEx

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MS-1 worked example: a two-shape counter chunk with variable progress

`ChunkVmEx`'s counter, as a multi-shape kind (`ChunkVmM.MKind`, `m = 2`, `q = 1`):
* the sequence `cntQ L`: each position adds one;
* the plan: a list of rows `(s, #v[a])`. Shape 0 covers one position (adds 1); shape 1 covers `a`
  positions (adds `a`, `a` read from the row's plan constant cell, pinned by the plan table). So a
  row covers 0, 1, 2, … positions: the progress is `ρ = progOf wid plan 0 0` (K12's variable
  progress);
* the plan check: `PlanCheck.table` on the plan (one chunk, `lo = off = 0`);
* the ends: `Ends.progStd` with the BLAKE2b cut digest;
* the ensemble: the hash chips, the plan table (`addLookup`), the chunk's VM (`addVm`).
`ensemble_soundness`: every balance check gives `ChunkSpecR` for the chunk.
-/

namespace FlashVerify.Pilot.ChunkVmMEx

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVm
open FlashVerify.Pilot.ChunkVmM
open FlashVerify.Pilot.ChunkVmEx (Cnt size_cnt p32 hL gChans gFin std_entry_guar std_exit_guar entryHint
  cntQ hsb sb)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## The plan and the progress -/

/-- Positions a row covers: shape 0 one, shape 1 its constant. -/
def wid (e : PlanE 2 1) : ℕ := if e.1 = 0 then 1 else e.2[0]

variable (plan : List (PlanE 2 1))

/-- The progress: positions after `j` rows. -/
def ρ : ℕ → ℕ := progOf wid plan 0 0

/-- The positions the whole plan covers. -/
def total : ℕ := ρ plan plan.length

/-- The counter runs `d` positions from any position, adding `d`. -/
theorem runN (L : ℕ) (ws : ∀ j, (cntQ L).ω j) : ∀ (d p s : ℕ), (cntQ L).runFrom ws p d s = some (s + d)
  | 0, _, _ => rfl
  | d + 1, p, s => by
    show (cntQ L).runFrom ws (p + 1) d (s + 1) = some (s + (d + 1))
    rw [runN L ws d (p + 1) (s + 1)]
    congr 1
    omega

theorem segN (L p d s : ℕ) : (cntQ L).Segment p (p + d) s (s + d) :=
  ⟨fun _ => (), by rw [Nat.add_sub_cancel_left]; exact runN L _ d p s⟩

/-! ## The two step circuits -/

abbrev SA := StepA Cnt unit 1

def step0Main (a : Var SA (F P)) : Circuit (F P) (Var Cnt (F P)) := do
  Gadgets.ToBits.rangeCheck 32 p32 a.x.v
  return ⟨a.x.v + 1, a.x.z⟩

instance step0Elaborated : ElaboratedCircuit (F P) SA Cnt step0Main := by
  elaborate_circuit

/-- Shape 0: one position, adds one. -/
def step0 : GeneralFormalCircuit (F P) SA Cnt where
  main := step0Main
  elaborated := step0Elaborated
  Spec a o _ := a.x.v.val < 2 ^ 32 ∧ o = ⟨a.x.v + 1, a.x.z⟩
  ProverAssumptions a _ _ := a.x.v.val < 2 ^ 32
  soundness := by
    circuit_proof_start [step0Main, Gadgets.ToBits.rangeCheck]
    exact h_holds
  completeness := by
    circuit_proof_start [step0Main, Gadgets.ToBits.rangeCheck]
    exact h_assumptions

def step1Main (a : Var SA (F P)) : Circuit (F P) (Var Cnt (F P)) := do
  Gadgets.ToBits.rangeCheck 32 p32 a.x.v
  return ⟨a.x.v + a.aux[0], a.x.z⟩

instance step1Elaborated : ElaboratedCircuit (F P) SA Cnt step1Main := by
  elaborate_circuit

/-- Shape 1: as many positions as its plan constant, adds it. -/
def step1 : GeneralFormalCircuit (F P) SA Cnt where
  main := step1Main
  elaborated := step1Elaborated
  Spec a o _ := a.x.v.val < 2 ^ 32 ∧ o = ⟨a.x.v + a.aux[0], a.x.z⟩
  ProverAssumptions a _ _ := a.x.v.val < 2 ^ 32
  soundness := by
    circuit_proof_start [step1Main, Gadgets.ToBits.rangeCheck]
    exact ⟨h_holds, by rw [← h_input.2.2.2, Vector.getElem_map]⟩
  completeness := by
    circuit_proof_start [step1Main, Gadgets.ToBits.rangeCheck]
    exact h_assumptions

/-! ## Their duties (one row of the planned sequence) -/

/-- The plan rows are read at `0 + (k - 1)`. -/
theorem get_at {k : ℕ} {s : Fin 2} {e : Vector ℕ 1} (hk : 1 ≤ k)
    (h : plan[0 + (k - 1) - 0]? = some (s, e)) :
    ρ plan k = ρ plan (k - 1) + wid (s, e) := by
  have h' : plan[0 + (k - 1)]? = some (s, e) := by simpa using h
  have := progOf_succ wid plan 0 0 (k - 1) (s, e) h'
  rw [Nat.sub_add_cancel hk] at this
  exact this

theorem duty0 (L : ℕ) :
    PosDuty (cntQ L) (ChunkVmEx.R L).Rel (tableAt 0 plan 0) 0 (ρ plan) plan.length step0 := by
  rintro a o d ⟨hv, rfl⟩ _ hk1 _ ⟨-, e, hget, -⟩ s hs
  have hρ := get_at plan hk1 hget
  refine Or.inl ⟨s + 1, ?_, ?_⟩
  · change s + 1 = (a.x.v + 1).val
    change s = a.x.v.val at hs
    rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; have := p32; omega), ZMod.val_one, hs]
  · rw [hρ, show wid ((0 : Fin 2), e) = 1 from rfl]
    exact segN L _ 1 s

theorem duty1 (L : ℕ) (hA : ∀ e ∈ plan, e.2[0] < 2 ^ 32) :
    PosDuty (cntQ L) (ChunkVmEx.R L).Rel (tableAt 0 plan 1) 0 (ρ plan) plan.length step1 := by
  rintro a o d ⟨hv, rfl⟩ _ hk1 _ ⟨-, e, hget, haux⟩ s hs
  have hρ := get_at plan hk1 hget
  have he : e[0] < 2 ^ 32 :=
    hA _ (List.mem_of_getElem? (show plan[0 + (a.k.val - 1) - 0]? = some (1, e) from hget))
  have ha0 : a.aux[0] = ((e[0] : ℕ) : F P) := by rw [haux]; simp [auxOf]
  have h33 : 2 ^ 33 < P := by rw [show P = 18446744069414584321 from Code.pGold_eq]; norm_num
  have hev : ((e[0] : ℕ) : F P).val = e[0] := ZMod.val_cast_of_lt (by omega)
  refine Or.inl ⟨s + e[0], ?_, ?_⟩
  · change s + e[0] = (a.x.v + a.aux[0]).val
    change s = a.x.v.val at hs
    rw [ha0, ZMod.val_add_of_lt (by rw [hev]; omega), hev, hs]
  · rw [hρ, show wid ((1 : Fin 2), e) = e[0] from rfl]
    exact segN L _ _ s

/-! ## The chunk kind -/

abbrev L := total plan

/-- The cut digest. -/
abbrev gad : CutDigest.Gadget stateHashI Cnt := CutDigest.blake2b Cnt (by rw [size_cnt]) hL

theorem h0 : ρ plan 0 = (ChunkVmEx.cuts (L plan)).pos (0 : Fin 1).val := by
  simp [ρ, progOf_zero, ChunkVmEx.cuts]

theorem hn : ρ plan plan.length = (ChunkVmEx.cuts (L plan)).pos ((0 : Fin 1).val + 1) := by
  simp [ChunkVmEx.cuts, L, total]

theorem hG : ∀ ch ∈ (gad).circuit.channelsWithGuarantees ++ (gad).circuit.channelsWithRequirements,
    ch.name ≠ "mex" := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans h with rfl | rfl | rfl <;>
      simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

theorem step0_guar (ch : RawChannel (F P)) (h : ch ∈ step0.channelsWithGuarantees) : False := by
  simp only [step0, step0Elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h

theorem step1_guar (ch : RawChannel (F P)) (h : ch ∈ step1.channelsWithGuarantees) : False := by
  simp only [step1, step1Elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h

theorem step_guar (s : Fin 2) (ch : RawChannel (F P))
    (h : ch ∈ (![step0, step1] s).channelsWithGuarantees) : False := by
  fin_cases s
  · exact step0_guar ch h
  · exact step1_guar ch h

theorem step_req (s : Fin 2) : (![step0, step1] s).channelsWithRequirements = [] := by
  fin_cases s <;> rfl

theorem tab_guar (s : Fin 2) (ch : RawChannel (F P))
    (h : ch ∈ (tableCirc "mex:plan" 0 plan s).channelsWithGuarantees) :
    ch = (planL "mex:plan" plan).channel.toRaw := by
  simp only [tableCirc, tableElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h
  exact h

theorem h2 : 2 < P := lt_trans (by norm_num) p32

/-- **The two-shape counter kind.** `hl`: rows below `P`; `hA`: constants below `2^32`. -/
def kind (nP nO : ℕ) (hl : plan.length + 2 < P) (hA : ∀ e ∈ plan, e.2[0] < 2 ^ 32) :
    MKind nP nO (ChunkVmEx.R (L plan)) (ChunkVmEx.cuts (L plan)) sb (fun _ _ => True) (fun _ _ => True)
      0 Cnt (ChunkVmEx.R (L plan)).Rel (ρ plan) plan.length "mex" 2 1 where
  ends := Ends.progStd (ChunkVmEx.R (L plan)) gad hsb rfl (fun _ _ x => ⟨x.v.val, trivial, rfl⟩)
    (fun _ _ _ => trivial) (ρ plan) plan.length "mex" hl (h0 plan) (hn plan) hG entryHint
    ⟨0, ⟨0, 0⟩⟩ ⟨0, ⟨0, 0⟩, ()⟩
  mono j _ := by
    simp only [ChunkVmEx.cuts, Fin.val_zero, if_true]
    exact ⟨Nat.zero_le _, (progOf_le wid plan 0 0 j).2⟩
  check := PlanCheck.table "mex:plan" 0 plan (by omega) h2
  off := 0
  hP := hl
  hpos := by omega
  H _ := unit
  tag := !["a", "b"]
  hnames := by
    show ["mex" ++ ":entry", "mex" ++ ":step:" ++ "a", "mex" ++ ":step:" ++ "b", "mex" ++ ":exit"].Nodup
    decide
  step := ![step0, step1]
  stepA s _ _ := by fin_cases s <;> trivial
  stepS s := by
    fin_cases s
    · exact duty0 plan (L plan)
    · exact duty1 plan (L plan) hA
  stepN s := name_ok _ "mex" fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · exact (step_guar s ch h).elim
    · rw [step_req] at h; simp at h
  checkN s := name_ok _ "mex" fun ch hch => by
    rcases List.mem_append.mp hch with h | h
    · rw [tab_guar plan s ch h]
      simp [planL, Lookup.channel, Channel.toRaw]
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
  stepHint _ _ := ()
  stepPad _ := ⟨0, 0, ⟨0, 0⟩, (), #v[0]⟩

/-! ## The ensemble: the hash chips, the plan table and the chunk's VM -/

variable (nP nO : ℕ) (hl : plan.length + 2 < P) (hA : ∀ e ∈ plan, e.2[0] < 2 ^ 32)
  (balance : Balance (F P))

/-- The hash chips and the plan table. -/
def base1 : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addLookup (planL "mex:plan" plan)
    (by
      rw [show (ChipBase.base (ChunkPub nP nO) balance).tables = [Narrow.fComponent, Narrow.xComponent,
        Narrow.gComponent, byteXor.component, bytes.component] from rfl]
      simp [planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])
    (by simp [ChipBase.base_channels, planL, bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel,
      Narrow.fChannel, Narrow.gChannel])

theorem base1_finished : (base1 plan nP nO balance).finished =
    (planL "mex:plan" plan).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl

theorem base1_channels : (base1 plan nP nO balance).channels =
    (planL "mex:plan" plan).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl

/-- The VM's channel is new. -/
theorem fresh : (kind plan nP nO hl hA).vm.channel.name ∉ (base1 plan nP nO balance).channels.map (·.name) := by
  rw [base1_channels, ChipBase.base_channels]
  simp [MKind.vm, vmL, chainOf, kind, Ends.progStd, Ends.prog, planL, bytes, byteXor, Channel.toRaw,
    Lookup.channel, Narrow.xChannel, Narrow.fChannel, Narrow.gChannel]

theorem notFin : (kind plan nP nO hl hA).vm.channel.toRaw ∉ (base1 plan nP nO balance).finished :=
  fun h => fresh plan nP nO hl hA balance
    (List.mem_map.mpr ⟨_, (base1 plan nP nO balance).finished_subset h, rfl⟩)

/-- The VM tables' guarantees: the chain, the cut-digest gadget's, or the plan table's. -/
theorem tables_guar (t : Component (F P)) (ht : t ∈ (kind plan nP nO hl hA).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch = (kind plan nP nO hl hA).vm.channel.toRaw ∨ ch ∈ (gad).circuit.channelsWithGuarantees ∨
      ch = (planL "mex:plan" plan).channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · simp only [kind, Ends.progStd, Ends.prog, entryCompG, entryRowR, entryElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact Or.inl h
        | exact Or.inr (Or.inl (std_entry_guar (ChunkVmEx.R (L plan)) _ ch h))
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_guar _ s ch h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (tab_guar plan s ch h))
    · exact (step_guar s ch h).elim
  · simp only [kind, Ends.progStd, Ends.prog, exitCompG, exitRowR, exitElaboratedR, circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | exact Or.inl h
        | exact Or.inr (Or.inl (std_exit_guar (ChunkVmEx.R (L plan)) _ ch h))

/-- The VM tables' requirements: only the chain. -/
theorem tables_req (t : Component (F P)) (ht : t ∈ (kind plan nP nO hl hA).vm.tables)
    (ch : RawChannel (F P)) (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = (kind plan nP nO hl hA).vm.channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · have h' : ch ∈ (kind plan nP nO hl hA).vm.channel.toRaw ::
        (ChunkVm.Std.entry (ChunkVmEx.R (L plan)) gad).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_req _ s ch h with h | h | h
    · exact h
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
    · rw [show ((kind plan nP nO hl hA).step s).channelsWithRequirements = [] from step_req s] at h
      simp at h
  · have h' : ch ∈ (kind plan nP nO hl hA).vm.channel.toRaw ::
        (ChunkVm.Std.exit (ChunkVmEx.R (L plan)) gad).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)

theorem ver_guar (ch : RawChannel (F P)) (h : ch ∈ (kind plan nP nO hl hA).vm.verifier.channelsWithGuarantees) :
    ch = (kind plan nP nO hl hA).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem ver_req (ch : RawChannel (F P)) (h : ch ∈ (kind plan nP nO hl hA).vm.verifier.channelsWithRequirements) :
    ch = (kind plan nP nO hl hA).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem gFin1 {ch : RawChannel (F P)} (h : ch ∈ (gad).circuit.channelsWithGuarantees) :
    ch ∈ (base1 plan nP nO balance).finished := by
  rw [base1_finished]
  exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans h))

theorem tables_eq : (kind plan nP nO hl hA).vm.tables ++ (base1 plan nP nO balance).tables =
    [(kind plan nP nO hl hA).ends.entryC, (kind plan nP nO hl hA).stepC 0, (kind plan nP nO hl hA).stepC 1,
      (kind plan nP nO hl hA).ends.exitC, (planL "mex:plan" plan).component, Narrow.fComponent,
      Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (base1 plan nP nO balance).addVm (kind plan nP nO hl hA).vm (fresh plan nP nO hl hA balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar plan nP nO hl hA ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar plan nP nO hl hA t ht ch hch with h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (gFin1 plan nP nO balance h)
        · rw [h, base1_finished]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by
      have key : ∀ ch, ch = (kind plan nP nO hl hA).vm.channel.toRaw →
          ch ∈ (kind plan nP nO hl hA).vm.channel.toRaw :: (base1 plan nP nO balance).channels ∧
          ch ∉ (base1 plan nP nO balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin plan nP nO hl hA balance⟩
      exact ⟨fun ch hch => key ch (ver_req plan nP nO hl hA ch hch),
        fun t ht ch hch => key ch (tables_req plan nP nO hl hA t ht ch hch)⟩)
    (by
      rw [tables_eq]
      simp [MKind.stepC, MKind.row, stepCompM, stepRowM, kind, Ends.progStd, Ends.prog, entryCompG,
        exitCompG, entryRowR, exitRowR, planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes,
        byteXor, circuit_norm])

/-- **MS-1 worked example: ensemble soundness.** At every balance check, the public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for the two-shape chunk: every value behind `digIn`
reaches, along the plan (rows of `+1` and of `+a`, `a` the row's plan constant), a value behind
`digOut` (or a BLAKE2b collision). -/
theorem ensemble_soundness :
    (ensemble plan nP nO hl hA balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (ChunkVmEx.R (L plan)) (ChunkVmEx.cuts (L plan)) sb (fun _ _ => True)
        (fun _ _ => True) 0) :=
  (kind plan nP nO hl hA).soundness (ensemble plan nP nO hl hA balance) rfl (by
    intro c hc
    have hc' : c ∈ (kind plan nP nO hl hA).vm.tables ++ (base1 plan nP nO balance).tables := hc
    rcases List.mem_append.mp hc' with h | h
    · exact (kind plan nP nO hl hA).vm_assumptions c h
    · rw [show (base1 plan nP nO balance).tables = [(planL "mex:plan" plan).component, Narrow.fComponent,
          Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] from rfl] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> trivial)

/-- A concrete plan: `+1`, then a row covering 3 positions, then a row covering none, then `+1`. -/
def demo : List (PlanE 2 1) := [(0, #v[0]), (1, #v[3]), (1, #v[0]), (0, #v[0])]

theorem demo_total : total demo = 5 := by decide

end FlashVerify.Pilot.ChunkVmMEx
