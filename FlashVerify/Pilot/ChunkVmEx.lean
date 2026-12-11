import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.ChipBase

/-!
# G2 worked example: a counter chunk of `n` steps, one row per step

The smallest real many-row chunk kind, the template for the lanes:
* the sequence `cntQ n`: state a natural number, each of the `n` positions adds one;
* the cut cells `Cnt` (the value and a passive second cell, since `CutHash` needs two cells), one
  chunk covering all `n` positions;
* the step circuit: range-check the value below `2^32` and add one (so the field value does not
  wrap);
* entry and exit: the BLAKE2b cut digest (`CutDigest.blake2b`), through `ChunkVm.Std.kind`;
* the ensemble: the hash chips (`ChipBase.base`) plus the chunk's VM (`addVm`).
`ensemble_soundness`: every balance check gives `ChunkSpecR` for the chunk.
-/

namespace FlashVerify.Pilot.ChunkVmEx

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVm
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-! ## Channel lists of a chunk kind's VM (generic)

Generic in the relation's `E` (head-6, ruling 300's ChunkVmEx composite): `Kind`/`Std.kind` are generic in
`E` since ruling 218 step 2; stated for `E = Eq` these lemmas could not serve a kind up to `ErasedEqC` (K11 on
`firstRelHS`: unifying `ErasedEqC` with `Eq` timed out at `whnf`). `E` is implicit, so `E = Eq` callers are
unchanged. -/

section Generic

variable {nP nO : ℕ} {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} {R : StateRelR Q.σ E} {N L : ℕ}
  {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : ℕ} {name : String}
  (K : Kind nP nO R cuts sb Start Finish i C RC w n name)

/-- The verifier pulls only on the chain. -/
theorem ver_guar (ch : RawChannel (F P)) (h : ch ∈ K.vm.verifier.channelsWithGuarantees) :
    ch = K.vm.channel.toRaw := by
  simp only [Kind.vm] at h ⊢
  simp [ChunkVm.verifier, circuit_norm] at h
  exact h

/-- The verifier pushes only on the chain. -/
theorem ver_req (ch : RawChannel (F P)) (h : ch ∈ K.vm.verifier.channelsWithRequirements) :
    ch = K.vm.channel.toRaw := by
  simp only [Kind.vm] at h ⊢
  simp [ChunkVm.verifier, circuit_norm] at h
  exact h

/-- A VM table's guarantees: the chain, or its entry, step or exit circuit's. -/
theorem tables_guar (t : Component (F P)) (ht : t ∈ K.vm.tables) (ch : RawChannel (F P))
    (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch = K.vm.channel.toRaw ∨ ch ∈ K.entry.channelsWithGuarantees ∨
      ch ∈ K.step.channelsWithGuarantees ∨ ch ∈ K.exit.channelsWithGuarantees := by
  simp only [Kind.vm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  all_goals
    simp only [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow,
      stepRow, exitRow, ChunkVm.entryElaborated, ChunkVm.stepElaborated, ChunkVm.exitElaborated,
      Kind.vm, circuit_norm] at h ⊢
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h ⊢
    try unfold ElaboratedCircuit.channelsWithGuarantees at h ⊢
    try dsimp only at h ⊢
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    try tauto

/-- A VM table's requirements: the chain, or its entry, step or exit circuit's. -/
theorem tables_req (t : Component (F P)) (ht : t ∈ K.vm.tables) (ch : RawChannel (F P))
    (h : ch ∈ t.circuit.channelsWithRequirements) :
    ch = K.vm.channel.toRaw ∨ ch ∈ K.entry.channelsWithRequirements ∨
      ch ∈ K.step.channelsWithRequirements ∨ ch ∈ K.exit.channelsWithRequirements := by
  simp only [Kind.vm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · have h' : ch ∈ K.vm.channel.toRaw :: K.entry.channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    exacts [Or.inl h', Or.inr (Or.inl h')]
  · have h' : ch ∈ K.vm.channel.toRaw :: K.step.channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    exacts [Or.inl h', Or.inr (Or.inr (Or.inl h'))]
  · have h' : ch ∈ K.vm.channel.toRaw :: K.exit.channelsWithRequirements := h
    rcases List.mem_cons.mp h' with h' | h'
    exacts [Or.inl h', Or.inr (Or.inr (Or.inr h'))]

/-- The standard entry's guarantees are its gadget's. -/
theorem std_entry_guar {H : CutHashI} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) (G : CutDigest.Gadget H R.Cells)
    (ch : RawChannel (F P)) (h : ch ∈ (Std.entry R G).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [Std.entry, Std.entryMain, Std.entryElaborated, circuit_norm] using h

/-- The standard exit's guarantees are its gadget's. -/
theorem std_exit_guar {H : CutHashI} {E : Q.σ → Q.σ → Prop} (R : StateRelR Q.σ E) (G : CutDigest.Gadget H R.Cells)
    (ch : RawChannel (F P)) (h : ch ∈ (Std.exit R G).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [Std.exit, Std.exitMain, Std.exitElaborated, circuit_norm] using h

end Generic

/-- The counter's cells: its value and a passive second cell. -/
structure Cnt (F : Type) where
  v : F
  z : F
deriving ProvableStruct

instance : NeZero (ProvableType.size Cnt) := ⟨by simp [ProvableType.size, explicit_provable_type]⟩

theorem size_cnt : ProvableType.size Cnt = 2 := rfl

variable (n : ℕ)

/-- **The counter sequence**: `n` positions, each adds one. -/
abbrev cntQ : SeqSpec where
  σ := ℕ
  ω _ := Unit
  step _ s _ := some (s + 1)
  len := n
  inh _ := ⟨()⟩

/-- The cut cells stand for the value they hold. -/
def cntRel : StateRel ℕ := ⟨Cnt, fun x => x.v.val⟩

def R : StateRelR (cntQ n).σ := (cntRel).toR

/-- One chunk over all `n` positions. -/
def cuts : Cuts (cntQ n) 1 where
  pos k := if k = 0 then 0 else n
  zero := rfl
  last := by simp
  mono i _ := by split_ifs <;> omega

def sb : StateBytes Cnt (8 * ProvableType.size Cnt) := (Compose.stateBytesFor cntRel).toStateBytes

theorem hsb : ∀ y, (sb).enc y = Contract.Ledger.stateBytesCanon (CutDigest.rel Cnt) y := fun _ => rfl

/-- One step of the sequence. -/
theorem seg1 (a b s : ℕ) (h : b = a + 1) : (cntQ n).Segment a b s (s + 1) := by
  subst h
  refine ⟨fun _ => (), ?_⟩
  simp [SeqSpec.runFrom, cntQ]

/-! ## The step circuit -/

theorem p32 : 2 ^ 32 < P := FlashVerify.Transcript.Draws.fact32.out

def stepMain (a : Var (KX Cnt unit) (F P)) : Circuit (F P) (Var Cnt (F P)) := do
  Gadgets.ToBits.rangeCheck 32 p32 a.x.v
  return ⟨a.x.v + 1, a.x.z⟩

instance stepElaborated : ElaboratedCircuit (F P) (KX Cnt unit) Cnt stepMain := by
  elaborate_circuit

def step : GeneralFormalCircuit (F P) (KX Cnt unit) Cnt where
  main := stepMain
  elaborated := stepElaborated
  Spec a o _ := a.x.v.val < 2 ^ 32 ∧ o = ⟨a.x.v + 1, a.x.z⟩
  ProverAssumptions a _ _ := a.x.v.val < 2 ^ 32
  soundness := by
    circuit_proof_start [stepMain, Gadgets.ToBits.rangeCheck]
    exact h_holds
  completeness := by
    circuit_proof_start [stepMain, Gadgets.ToBits.rangeCheck]
    exact h_assumptions

/-- **The step's duty**: one position of the counter sequence. -/
theorem stepOK : ∀ a o d, step.Spec a o d → StepOK (cuts n) 0 (R n).Rel 1 n a.k.val a.x o := by
  rintro a o d ⟨hv, rfl⟩ hk1 _ s hs
  refine Or.inl ⟨s + 1, ?_, seg1 n _ _ _ (by simp [cuts]; omega)⟩
  change s + 1 = (a.x.v + 1).val
  change s = a.x.v.val at hs
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; have := p32; omega), ZMod.val_one, hs]

/-! ## The chunk kind -/

theorem hL : 8 * (ProvableType.size Cnt + 2) < 2 ^ 64 := by rw [size_cnt]; norm_num

/-- The step circuit uses no channel. -/
theorem step_guar (ch : RawChannel (F P)) (h : ch ∈ step.channelsWithGuarantees) : False := by
  simp only [step, stepElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h

/-- **The cut digest's guarantees**: only the `bytes`, `xor64` and `blake2b_f` channels. -/
theorem gChans {ch : RawChannel (F P)}
    (h : ch ∈ (CutDigest.blake2b Cnt (by rw [size_cnt]) hL).circuit.channelsWithGuarantees) :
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

/-- The entry row's hint cells: the chunk's first cut cells, from the hint table `cnt`. -/
def entryHint (_ : Var (Msg Cnt) (F P)) : Cnt (Cell (F P)) :=
  ⟨.witness (.hintGet "cnt" 2 (.const 0) 0), .witness (.hintGet "cnt" 2 (.const 0) 1)⟩

def kind (nP nO : ℕ) (hn : n + 2 < P) :
    Kind nP nO (R n) (cuts n) sb (fun _ _ => True) (fun _ _ => True) 0 Cnt (R n).Rel 1 n "cnt" :=
  Std.kind (R := R n) (G := CutDigest.blake2b Cnt (by rw [size_cnt]) hL) (cuts := cuts n) (sb := sb)
    (Start := fun _ _ => True) (Finish := fun _ _ => True) (i := 0)
    hsb rfl (fun _ _ x => ⟨x.v.val, trivial, rfl⟩) (fun _ _ _ => trivial) 1 n "cnt" hn
    (by simp [cuts]) step (fun _ _ => trivial) (stepOK n)
    (by
      intro ch hch
      simp only [step, stepElaborated, circuit_norm] at hch
      try dsimp only [FormalCircuitBase.channelsWithGuarantees] at hch
      try unfold ElaboratedCircuit.channelsWithGuarantees at hch
      try dsimp only at hch
      simp [circuit_norm] at hch)
    (fun ch hch => by
      rcases List.mem_append.mp hch with h | h
      · rcases gChans h with rfl | rfl | rfl <;>
          simp [bytes, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel]
      · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (fun _ => ()) entryHint ⟨0, 0, ⟨0, 0⟩, ()⟩ ⟨0, ⟨0, 0⟩⟩ ⟨0, ⟨0, 0⟩, ()⟩

/-! ## The ensemble: the hash chips and the counter chunk's VM -/

variable (nP nO : ℕ) (hn : n + 2 < P) (balance : Balance (F P))

/-- The chain's name is new in the base. -/
theorem fresh : (kind n nP nO hn).vm.channel.name ∉
    (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels, Kind.vm, chain]
  simp [bytes, byteXor, Channel.toRaw, Lookup.channel, Narrow.xChannel, Narrow.fChannel,
    Narrow.gChannel]

theorem notFin : (kind n nP nO hn).vm.channel.toRaw ∉ (ChipBase.base (ChunkPub nP nO) balance).finished :=
  fun h => fresh n nP nO hn balance
    (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = Narrow.xChannel.toRaw ∨ ch = Narrow.fChannel.toRaw) :
    ch ∈ (ChipBase.base (ChunkPub nP nO) balance).finished := by
  rw [ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kind n nP nO hn).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables =
    [(kind n nP nO hn).entryC, (kind n nP nO hn).stepC, (kind n nP nO hn).exitC, Narrow.fComponent,
      Narrow.xComponent, Narrow.gComponent, byteXor.component, bytes.component] := rfl

def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addVm (kind n nP nO hn).vm (fresh n nP nO hn balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans (std_entry_guar (R n) _ ch h)))
        · exact (step_guar ch h).elim
        · exact List.mem_cons_of_mem _ (gFin nP nO balance (gChans (std_exit_guar (R n) _ ch h))))
    (by
      have key : ∀ ch, ch = (kind n nP nO hn).vm.channel.toRaw →
          ch ∈ (kind n nP nO hn).vm.channel.toRaw :: (ChipBase.base (ChunkPub nP nO) balance).channels ∧
          ch ∉ (ChipBase.base (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin n nP nO hn balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm])

/-- **G2 worked example: ensemble soundness.** At every balance check, the public tuple
`(pub, digIn, digOut)` meets `ChunkSpecR` for the counter chunk: every value behind `digIn` reaches,
in `n` steps of `+1`, a value behind `digOut` (or a BLAKE2b collision). -/
theorem ensemble_soundness :
    (ensemble n nP nO hn balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (R n) (cuts n) sb (fun _ _ => True) (fun _ _ => True) 0) :=
  (kind n nP nO hn).soundness (ensemble n nP nO hn balance) rfl (by
    intro c hc _ _
    have hc' : c ∈ (kind n nP nO hn).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

end FlashVerify.Pilot.ChunkVmEx
