import FlashVerify.Lane.Layers.K4LayerKind

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the ensemble and its soundness

* `rowF s`: shape `s`'s round-fact row (`RoundFactD.row` at the shape's renamed entry, counter as a
  cell), `compF s` its table (demand chip on the shape's round channel).
* `addRs`: the 21 round channels and tables added to an ensemble one by one, each channel finished
  (the list builder MS-1 section 9.1 asks for, here for round-fact tables): one recursion, the
  names' distinctness by one `decide`.
* `ensemble`: the hash chips, the plan table `k4l:plan`, the 21 round-fact tables, the kind's VM.
* **`ensemble_soundness`**: at every balance check each public tuple meets `ChunkSpecR` for the
  layer step's sequence `lq` over the table `ds`.
-/

namespace FlashVerify.Lane.Layers.K4L

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (Msg)
open FlashVerify.Pilot.ChunkVmM
open OnBytes.Desc.First.K4 (Rd)
open Air.Flat

/-! ## 1. The round-fact tables -/

theorem sh_n : ∀ s : Fin mS, 8 * (3 * (shapeF s).sent) + 32 < 2 ^ 64 := by decide
theorem sh_seeds : ∀ s : Fin mS, kdS (shapeF s) ≠ .seeds := by decide +kernel
theorem sh_sealed : ∀ s : Fin mS, kdS (shapeF s) ≠ .sealed := by decide +kernel
theorem sh_le : ∀ s : Fin mS, (entS (tagF s) (shapeF s)).drawNZ ≤ (entS (tagF s) (shapeF s)).drawE := by
  decide
theorem sh_K : ∀ s : Fin mS, 3 * (entS (tagF s) (shapeF s)).drawE ≤ 4 * kS (tagF s) (shapeF s) := by
  decide +kernel

variable (lab : ℕ) (hlab : lab < 2 ^ 48)

/-- Shape `s`'s round-fact row. -/
def rowF (s : Fin mS) : GeneralFormalCircuit (F P) (RoundFactD.RowIn (3 * (shapeF s).sent)) unit :=
  RoundFactD.row (3 * (shapeF s).sent) lab (kdS (shapeF s)) 0 (kS (tagF s) (shapeF s))
    (entS (tagF s) (shapeF s)) (sh_n s) (Or.inl rfl) hlab (Or.inr rfl) rfl rfl (sh_seeds s)
    (sh_sealed s) (sh_le s) (sh_K s)

theorem rowF_guar (s : Fin mS) (c : RawChannel (F P)) (h : c ∈ (rowF lab hlab s).channelsWithGuarantees) :
    c = bytes.channel.toRaw ∨ c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [rowF, RoundFactD.row, RoundFactD.elaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [List.mem_flatten, List.mem_ofFn] at h
  aesop

/-- Shape `s`'s round channel. -/
abbrev rcF (s : Fin mS) : RawChannel (F P) := (chS (tagF s) (shapeF s)).toRaw

/-- Shape `s`'s round-fact table. -/
def compF (s : Fin mS) : Component (F P) where
  circuit := rowF lab hlab s
  generation := .demand { trigger := .pull, channel := chS (tagF s) (shapeF s), input msg := pure (K4C.roundInputOf msg) }

theorem compF_req (s : Fin mS) : (compF lab hlab s).circuit.channelsWithRequirements = [rcF s] := rfl

theorem compF_name (s : Fin mS) : (compF lab hlab s).circuit.name = (rcF s).name := rfl

/-- The chips' channels. -/
def Chips (l : List (RawChannel (F P))) : Prop :=
  bytes.channel.toRaw ∈ l ∧ xChannel.toRaw ∈ l ∧ fChannel.toRaw ∈ l

variable {nP nO : ℕ} {balance : Balance (F P)}

/-- One round channel and its table, the channel finished. -/
def addR (E : SoundEnsemble (F P) (ChunkPub nP nO) balance) (s : Fin mS) (hb : Chips E.finished)
    (hf : (rcF s).name ∉ E.channels.map (·.name))
    (ht : (rcF s).name ∉ E.tables.map (·.circuit.name)) :
    SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (E.addChannel (rcF s) hf).addTable (compF lab hlab s)
    (fun c hc => by
      show c ∈ E.finished
      rcases rowF_guar lab hlab s c hc with rfl | rfl | rfl
      · exact hb.1
      · exact hb.2.1
      · exact hb.2.2)
    (fun c hc => by
      rw [compF_req] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨List.mem_cons_self .., fun h => hf (List.mem_map.mpr ⟨_, E.finished_subset h, rfl⟩)⟩)
    (by rw [compF_name]; exact ht)
  |>.markFinished (rcF s) (List.mem_cons_self ..)

/-- **The round channels and tables of the shapes `l`**, added one by one. -/
def addRs : (l : List (Fin mS)) → (E : SoundEnsemble (F P) (ChunkPub nP nO) balance) →
    Chips E.finished →
    (∀ s ∈ l, (rcF s).name ∉ E.channels.map (·.name) ∧ (rcF s).name ∉ E.tables.map (·.circuit.name)) →
    (l.map fun s => (rcF s).name).Nodup → SoundEnsemble (F P) (ChunkPub nP nO) balance
  | [], E, _, _, _ => E
  | s :: l, E, hb, hn, hd =>
    addRs l (addR lab hlab E s hb (hn s List.mem_cons_self).1 (hn s List.mem_cons_self).2)
      ⟨List.mem_cons_of_mem _ hb.1, List.mem_cons_of_mem _ hb.2.1, List.mem_cons_of_mem _ hb.2.2⟩
      (fun t ht => by
        have hne : (rcF t).name ≠ (rcF s).name := by
          intro he
          have := (List.nodup_cons.mp hd).1
          exact this (List.mem_map.mpr ⟨t, ht, he⟩)
        refine ⟨?_, ?_⟩
        · show (rcF t).name ∉ ((rcF s) :: E.channels).map (·.name)
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hne, (hn t (List.mem_cons_of_mem _ ht)).1⟩
        · show (rcF t).name ∉ ((compF lab hlab s) :: E.tables).map (·.circuit.name)
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨by rw [compF_name]; exact hne, (hn t (List.mem_cons_of_mem _ ht)).2⟩)
      (List.nodup_cons.mp hd).2

theorem addRs_lists : ∀ (l : List (Fin mS)) (E : SoundEnsemble (F P) (ChunkPub nP nO) balance) hb hn hd,
    (addRs lab hlab l E hb hn hd).channels = (l.map rcF).reverse ++ E.channels ∧
    (addRs lab hlab l E hb hn hd).finished = (l.map rcF).reverse ++ E.finished ∧
    (addRs lab hlab l E hb hn hd).tables = (l.map (compF lab hlab)).reverse ++ E.tables ∧
    (addRs lab hlab l E hb hn hd).verifier = E.verifier
  | [], _, _, _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | s :: l, E, hb, hn, hd => by
    obtain ⟨h1, h2, h3, h4⟩ := addRs_lists l _ _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show addRs lab hlab (s :: l) E hb hn hd = addRs lab hlab l _ _ _ _ from rfl, h1]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
    · rw [show addRs lab hlab (s :: l) E hb hn hd = addRs lab hlab l _ _ _ _ from rfl, h2]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
    · rw [show addRs lab hlab (s :: l) E hb hn hd = addRs lab hlab l _ _ _ _ from rfl, h3]
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rfl
    · rw [show addRs lab hlab (s :: l) E hb hn hd = addRs lab hlab l _ _ _ _ from rfl, h4]
      rfl

/-- One round step does not look at the balance check: only the ensemble data matters. -/
theorem addR_ensemble {b₁ b₂ : Balance (F P)} (E₁ : SoundEnsemble (F P) (ChunkPub nP nO) b₁)
    (E₂ : SoundEnsemble (F P) (ChunkPub nP nO) b₂) (h : E₁.ensemble = E₂.ensemble) (s : Fin mS)
    (hb₁ : Chips E₁.finished) (hb₂ : Chips E₂.finished)
    (hf₁ : (rcF s).name ∉ E₁.channels.map (·.name)) (ht₁ : (rcF s).name ∉ E₁.tables.map (·.circuit.name))
    (hf₂ : (rcF s).name ∉ E₂.channels.map (·.name)) (ht₂ : (rcF s).name ∉ E₂.tables.map (·.circuit.name)) :
    (addR lab hlab E₁ s hb₁ hf₁ ht₁).ensemble = (addR lab hlab E₂ s hb₂ hf₂ ht₂).ensemble := by
  cases E₁; cases E₂
  dsimp only at h
  subst h
  rfl

/-- The round tables' induction: `addRs` over the same list gives the same data from the same data. -/
theorem addRs_ensemble {b₁ b₂ : Balance (F P)} :
    ∀ (l : List (Fin mS)) (E₁ : SoundEnsemble (F P) (ChunkPub nP nO) b₁)
      (E₂ : SoundEnsemble (F P) (ChunkPub nP nO) b₂), E₁.ensemble = E₂.ensemble →
    ∀ (hb₁ : Chips E₁.finished) (hb₂ : Chips E₂.finished) hn₁ hn₂ hd,
      (addRs lab hlab l E₁ hb₁ hn₁ hd).ensemble = (addRs lab hlab l E₂ hb₂ hn₂ hd).ensemble
  | [], _, _, h, _, _, _, _, _ => h
  | s :: l, E₁, E₂, h, hb₁, hb₂, hn₁, hn₂, hd =>
    addRs_ensemble l _ _
      (addR_ensemble lab hlab E₁ E₂ h s hb₁ hb₂ _ _ _ _) _ _ _ _ _

/-! ## 2. The ensemble -/

/-- All shapes. -/
abbrev allS : List (Fin mS) := List.finRange mS

/-- The round channels' names: `round:<name>#<tag>`. -/
theorem rc_names : allS.map (fun s => (rcF s).name) =
    allS.map fun s => "round:" ++ ((shapeF s).nm ++ "#" ++ tagF s) := rfl

theorem rc_nodup : (allS.map fun s => (rcF s).name).Nodup := by
  rw [rc_names]
  decide +kernel

/-- The chips and the plan table. -/
def base1 (nP nO : ℕ) (balance : Balance (F P)) : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addLookup (planL "k4l:plan" planE)
    (by
      rw [show (ChipBase.base (ChunkPub nP nO) balance).tables = [fComponent, xComponent,
        gComponent, byteXor.component, bytes.component] from rfl]
      simp [planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])
    (by simp [ChipBase.base_channels, planL, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel,
      fChannel, gChannel])

theorem base1_channels (nP nO : ℕ) (balance : Balance (F P)) : (base1 nP nO balance).channels =
    (planL "k4l:plan" planE).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl

theorem base1_finished (nP nO : ℕ) (balance : Balance (F P)) : (base1 nP nO balance).finished =
    (planL "k4l:plan" planE).channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl

theorem base1_tables (nP nO : ℕ) (balance : Balance (F P)) : (base1 nP nO balance).tables =
    (planL "k4l:plan" planE).component :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

theorem base1_chips (nP nO : ℕ) (balance : Balance (F P)) : Chips (base1 nP nO balance).finished := by
  rw [base1_finished, ChipBase.base_finished]
  simp [Chips]

/-- The base's channel and table names, in closed form. -/
def baseNames : List String := ["k4l:plan", "blake2b_f", "xor64", "blake2b_g", "byte_xor", "bytes"]

theorem base1_cnames (nP nO : ℕ) (balance : Balance (F P)) :
    (base1 nP nO balance).channels.map (·.name) = baseNames := by
  rw [base1_channels, ChipBase.base_channels]
  simp [baseNames, planL, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel, gChannel]

theorem base1_tnames (nP nO : ℕ) (balance : Balance (F P)) :
    (base1 nP nO balance).tables.map (·.circuit.name) = baseNames := by
  rw [base1_tables, show (ChipBase.base (ChunkPub nP nO) balance).tables = [fComponent, xComponent,
    gComponent, byteXor.component, bytes.component] from rfl]
  simp [baseNames, planL, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm]

theorem rc_fresh (nP nO : ℕ) (balance : Balance (F P)) : ∀ s ∈ allS,
    (rcF s).name ∉ (base1 nP nO balance).channels.map (·.name) ∧
    (rcF s).name ∉ (base1 nP nO balance).tables.map (·.circuit.name) := by
  intro s _
  rw [base1_cnames, base1_tnames]
  have : ∀ s : Fin mS, "round:" ++ ((shapeF s).nm ++ "#" ++ tagF s) ∉ baseNames := by decide +kernel
  exact ⟨this s, this s⟩

/-- The chips, the plan table and the 21 round-fact tables. -/
def below (nP nO : ℕ) (balance : Balance (F P)) : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  addRs lab hlab allS (base1 nP nO balance) (base1_chips nP nO balance) (rc_fresh nP nO balance) rc_nodup

theorem below_lists (nP nO : ℕ) (balance : Balance (F P)) :
    (below lab hlab nP nO balance).channels = (allS.map rcF).reverse ++ (base1 nP nO balance).channels ∧
    (below lab hlab nP nO balance).finished = (allS.map rcF).reverse ++ (base1 nP nO balance).finished ∧
    (below lab hlab nP nO balance).tables =
      (allS.map (compF lab hlab)).reverse ++ (base1 nP nO balance).tables :=
  let h := addRs_lists lab hlab allS (base1 nP nO balance) (base1_chips nP nO balance)
    (rc_fresh nP nO balance) rc_nodup
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## 3. The VM and ensemble soundness -/

variable (r0 : ℕ) (ds : List Rd) (hs : shapesFrom 49 0 ds = planF.map shapeF) (hr : r0 + 171 < P)
  (hlen : ds.length = 170)

/-- The kind at its parameters. -/
abbrev kindI (nP nO : ℕ) := kind lab r0 ds nP nO hs hlab hr hlen

theorem rc_names_rev : ((allS.map rcF).reverse.map (·.name) : List String) =
    (allS.map fun s => "round:" ++ ((shapeF s).nm ++ "#" ++ tagF s)).reverse := by
  rw [List.map_reverse, List.map_map]
  rfl

theorem fresh (nP nO : ℕ) (balance : Balance (F P)) :
    (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.name ∉
      (below lab hlab nP nO balance).channels.map (·.name) := by
  rw [(below_lists lab hlab nP nO balance).1, List.map_append, base1_cnames, rc_names_rev]
  show chainL ∉ _
  decide +kernel

theorem notFin (nP nO : ℕ) (balance : Balance (F P)) :
    (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw ∉ (below lab hlab nP nO balance).finished :=
  fun h => fresh lab hlab r0 ds hs hr hlen nP nO balance
    (List.mem_map.mpr ⟨_, (below lab hlab nP nO balance).finished_subset h, rfl⟩)

theorem chipsFin (nP nO : ℕ) (balance : Balance (F P)) {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (below lab hlab nP nO balance).finished := by
  rw [(below_lists lab hlab nP nO balance).2.1, base1_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem rcFin (nP nO : ℕ) (balance : Balance (F P)) (s : Fin mS) :
    rcF s ∈ (below lab hlab nP nO balance).finished := by
  rw [(below_lists lab hlab nP nO balance).2.1]
  exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩))

theorem planFin (nP nO : ℕ) (balance : Balance (F P)) :
    (planL "k4l:plan" planE).channel.toRaw ∈ (below lab hlab nP nO balance).finished := by
  rw [(below_lists lab hlab nP nO balance).2.1, base1_finished]
  exact List.mem_append_right _ List.mem_cons_self

theorem tables_guar (nP nO : ℕ) (balance : Balance (F P)) (t : Component (F P))
    (ht : t ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.tables) (ch : RawChannel (F P))
    (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw :: (below lab hlab nP nO balance).finished := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · simp only [kindI, kind, Ends.progStd, Ends.prog, entryCompG, entryRowR, entryElaboratedR,
      circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | (rw [h]; exact List.mem_cons_self ..)
        | exact List.mem_cons_of_mem _ (chipsFin lab hlab nP nO balance
            (gChansL (ChunkVmEx.std_entry_guar (Q := lq lab r0 49 ds) RL gadL ch h)))
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_guar _ s ch h with h | h | h
    · rw [h]; exact List.mem_cons_self ..
    · rw [tabL_guar s ch h]; exact List.mem_cons_of_mem _ (planFin lab hlab nP nO balance)
    · rw [stepF_guar lab r0 s ch h]; exact List.mem_cons_of_mem _ (rcFin lab hlab nP nO balance s)
  · simp only [kindI, kind, Ends.progStd, Ends.prog, exitCompG, exitRowR, exitElaboratedR,
      circuit_norm] at h
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
    try unfold ElaboratedCircuit.channelsWithGuarantees at h
    try dsimp only at h
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;>
      first
        | (rw [h]; exact List.mem_cons_self ..)
        | exact List.mem_cons_of_mem _ (chipsFin lab hlab nP nO balance
            (gChansL (ChunkVmEx.std_exit_guar (Q := lq lab r0 49 ds) RL gadL ch h)))

theorem tables_req (nP nO : ℕ) (t : Component (F P))
    (ht : t ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.tables) (ch : RawChannel (F P))
    (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw := by
  rw [MKind.vm_tables] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | ht) | rfl
  · have h' : ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw ::
        (ChunkVm.Std.entry (Q := lq lab r0 49 ds) RL gadL).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)
  · rw [List.mem_ofFn] at ht
    obtain ⟨s, rfl⟩ := ht
    rcases MKind.stepC_req _ s ch h with h | h | h
    · exact h
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)
    · rw [show ((kindI lab hlab r0 ds hs hr hlen nP nO).step s).channelsWithRequirements = [] from
        stepF_req lab r0 s] at h
      simp at h
  · have h' : ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw ::
        (ChunkVm.Std.exit (Q := lq lab r0 49 ds) RL gadL).channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    · exact h'
    · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h') (by simp)

theorem ver_guar (nP nO : ℕ) (ch : RawChannel (F P))
    (h : ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.verifier.channelsWithGuarantees) :
    ch = (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindI, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

theorem ver_req (nP nO : ℕ) (ch : RawChannel (F P))
    (h : ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.verifier.channelsWithRequirements) :
    ch = (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw := by
  simp [MKind.vm, vmL, kindI, kind, Ends.progStd, Ends.prog, verifierR, circuit_norm] at h ⊢
  exact h

/-- All table names of the ensemble, in closed form. -/
def allNames : List String :=
  [chainL ++ ":entry"] ++ (List.ofFn fun s : Fin mS => chainL ++ ":step:" ++ tagF s) ++
    [chainL ++ ":exit"] ++ (allS.map fun s => "round:" ++ ((shapeF s).nm ++ "#" ++ tagF s)).reverse ++
    baseNames

theorem allNames_nodup : allNames.Nodup := by decide +kernel

theorem names_all (nP nO : ℕ) (balance : Balance (F P)) :
    ((kindI lab hlab r0 ds hs hr hlen nP nO).vm.tables ++ (below lab hlab nP nO balance).tables).map
      (·.circuit.name) = allNames := by
  rw [List.map_append, show (kindI lab hlab r0 ds hs hr hlen nP nO).vm.tables.map (·.circuit.name) = _ from
    (kindI lab hlab r0 ds hs hr hlen nP nO).names_eq, (below_lists lab hlab nP nO balance).2.2,
    List.map_append, base1_tnames, List.map_reverse, List.map_map]
  rfl

/-- **The K4 layer-step ensemble**: the chips, the plan table, the 21 round-fact tables, the VM. -/
def ensemble (nP nO : ℕ) (balance : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab hlab nP nO balance).addVm (kindI lab hlab r0 ds hs hr hlen nP nO).vm
    (fresh lab hlab r0 ds hs hr hlen nP nO balance)
    ⟨fun ch hch => by rw [ver_guar lab hlab r0 ds hs hr hlen nP nO ch hch]; exact List.mem_cons_self ..,
      fun t ht ch hch => tables_guar lab hlab r0 ds hs hr hlen nP nO balance t ht ch hch⟩
    (by
      have key : ∀ ch, ch = (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw →
          ch ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.channel.toRaw ::
            (below lab hlab nP nO balance).channels ∧ ch ∉ (below lab hlab nP nO balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab hlab r0 ds hs hr hlen nP nO balance⟩
      exact ⟨fun ch hch => key ch (ver_req lab hlab r0 ds hs hr hlen nP nO ch hch),
        fun t ht ch hch => key ch (tables_req lab hlab r0 ds hs hr hlen nP nO t ht ch hch)⟩)
    (by
      rw [names_all]
      exact allNames_nodup)

theorem below_assumptions (nP nO : ℕ) (balance : Balance (F P)) :
    ∀ c ∈ (below lab hlab nP nO balance).tables, ∀ input data, c.Assumptions input data := by
  intro c hc
  rw [(below_lists lab hlab nP nO balance).2.2, base1_tables, show (ChipBase.base (ChunkPub nP nO)
    balance).tables = [fComponent, xComponent, gComponent, byteXor.component, bytes.component] from rfl] at hc
  simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with ⟨s, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> intros <;> trivial

/-- **Ensemble soundness of K4's layer-step chunk**: at every balance check, every public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for the layer step's sequence `lq` over the table `ds`:
every chain value behind `digIn` reaches, through the 170 rounds of the plan (each round's chain
query, its draws, its shape, and "coin-zero" at position 49), a chain value behind `digOut` (or a
BLAKE2b collision). -/
theorem ensemble_soundness (nP nO : ℕ) (balance : Balance (F P)) :
    (ensemble lab hlab r0 ds hs hr hlen nP nO balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR RL (cutsL lab r0 ds) sbL (fun _ _ => True) (fun _ _ => True) 0) :=
  (kindI lab hlab r0 ds hs hr hlen nP nO).soundness _ rfl (by
    intro c hc
    have hc' : c ∈ (kindI lab hlab r0 ds hs hr hlen nP nO).vm.tables ++
        (below lab hlab nP nO balance).tables := hc
    rcases List.mem_append.mp hc' with h | h
    · exact (kindI lab hlab r0 ds hs hr hlen nP nO).vm_assumptions c h
    · exact below_assumptions lab hlab nP nO balance c h)

/-- The tables, channels and verifier of the K4 layer-step ensemble do not depend on the balance
check: the round tables by induction over `addRs`, the base and the VM by `rfl` and congruence. -/
theorem ensemble_indep (nP nO : ℕ) (b b' : Balance (F P)) :
    (ensemble lab hlab r0 ds hs hr hlen nP nO b).ensemble =
      (ensemble lab hlab r0 ds hs hr hlen nP nO b').ensemble := by
  have h := addRs_ensemble lab hlab allS (base1 nP nO b) (base1 nP nO b') rfl
    (base1_chips nP nO b) (base1_chips nP nO b') (rc_fresh nP nO b) (rc_fresh nP nO b') rc_nodup
  unfold ensemble
  simp only [SoundEnsemble.addVm]
  have h' : (below lab hlab nP nO b).ensemble = (below lab hlab nP nO b').ensemble := h
  congr 1

/-- **`ensemble_soundness` at every balance check** for the ensemble built at one `b`. -/
theorem ensemble_soundness' (nP nO : ℕ) (b : Balance (F P)) :
    ∀ balance' : Balance (F P),
    (ensemble lab hlab r0 ds hs hr hlen nP nO b).ensemble.Soundness balance' (fun _ _ => True)
      (ChunkSpecR RL (cutsL lab r0 ds) sbL (fun _ _ => True) (fun _ _ => True) 0) := by
  intro balance'
  rw [ensemble_indep lab hlab r0 ds hs hr hlen nP nO b balance']
  exact ensemble_soundness lab hlab r0 ds hs hr hlen nP nO balance'

end FlashVerify.Lane.Layers.K4L
