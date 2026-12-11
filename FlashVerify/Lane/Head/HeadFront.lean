import FlashVerify.Lane.Head.K7Chunk

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The head front's chunk kind: the origin step at place 338 («H:1»'s front half)

Design: `docs/lanes/head/enterHead-survey.md` ("Design"). Upstream: `K2.headFrontQ`
(`Johnson/Top/H0/Tw/K2C/Head.lean:70`); it hashes nothing (survey, "Settled").

* `HFP`: the part of the record the step reads and writes: `bt` (between and unmarked), `ent`
  (entered, unopened: K7's `entS`), `inL` (`check.inLink`), `link` (`check.frame.link`), `fr` (the
  frame's plan facts), `co` (the codes are the stored ones). The lens onto `First.S` and the tie to
  `headFrontQ` are in `HeadFrontTie.lean`.
* `qHF l`: one roundless position: `bt ∧ ¬inL ∧ link = l ∧ fr ∧ co` gives `bt := false, ent := true`.
* `HFCells` (6 cells), `step`: five `assertZero`s, no channel, no hint cells.
* `kind`, `ensemble`, `ensemble_soundness`, `chunkSoundR`: as `Lane/Head/K7Chunk` (BLAKE2b cut
  digest; `ChipBase.base`, no round row). `Start`/`Finish` are `True`.
-/

namespace FlashVerify.Lane.Head.HeadFront

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)
open FlashVerify.Lane.Head.K7Chunk (ver_guar ver_req tables_guar tables_req std_entry_guar
  std_exit_guar)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- The head front's part of the record. -/
structure HFP where
  bt : Bool
  ent : Bool
  inL : Bool
  link : ℕ
  fr : Bool
  co : Bool

/-- The step's test on the part. -/
def HFP.ready (l : ℕ) (p : HFP) : Prop :=
  p.bt = true ∧ p.inL = false ∧ p.link = l ∧ p.fr = true ∧ p.co = true

instance (l : ℕ) (p : HFP) : Decidable (p.ready l) := by unfold HFP.ready; infer_instance

/-- The part behind the step. -/
def HFP.front (p : HFP) : HFP := { p with bt := false, ent := true }

/-- **The local sequence**: one roundless position. -/
def qHF (l : ℕ) : SeqSpec where
  σ := HFP
  ω _ := Unit
  step k p _ := if k = 0 ∧ p.ready l then some p.front else none
  len := 1
  inh _ := ⟨()⟩

/-- The cut cells. -/
structure HFCells (F : Type) where
  bt : F
  ent : F
  inL : F
  link : F
  fr : F
  co : F
deriving ProvableStruct

theorem size_hf : ProvableType.size HFCells = 6 := rfl

instance : NeZero (ProvableType.size HFCells) := ⟨by rw [size_hf]; norm_num⟩

/-- What the cells stand for: bits as `= 1`, the link as its value. -/
def absP (x : HFCells (F P)) : HFP :=
  ⟨decide (x.bt = 1), decide (x.ent = 1), decide (x.inL = 1), x.link.val, decide (x.fr = 1),
    decide (x.co = 1)⟩

def RHF : StateRel HFP := ⟨HFCells, absP⟩

/-- One chunk over the one position. -/
def cutsHF (l : ℕ) : Cuts (qHF l) 1 where
  pos i := i
  zero := rfl
  last := rfl
  mono _ _ := Nat.le_succ _

def sbHF : StateBytes RHF.Cells (8 * ProvableType.size HFCells) :=
  (Compose.stateBytesFor RHF).toStateBytes

/-- The one position, on the part. -/
theorem segment_ready {l : ℕ} {p : HFP} (h : p.ready l) : (qHF l).Segment 0 1 p p.front :=
  ⟨fun _ => (), by simp [SeqSpec.runFrom, qHF, h]⟩

/-! ## The step circuit -/

variable (l : ℕ)

/-- **`ProverReq`**: the prover-side condition for the step row (the cells pass the test). -/
def ProverReq (x : HFCells (F P)) : Prop :=
  x.bt = 1 ∧ x.inL = 0 ∧ x.link = (l : F P) ∧ x.fr = 1 ∧ x.co = 1

def outOf (x : HFCells (F P)) : HFCells (F P) := ⟨0, 1, x.inL, x.link, x.fr, x.co⟩

def stepMain (a : Var (KX HFCells unit) (F P)) : Circuit (F P) (Var HFCells (F P)) := do
  assertZero (a.x.bt - 1)
  assertZero a.x.inL
  assertZero (a.x.link - Expression.const (l : F P))
  assertZero (a.x.fr - 1)
  assertZero (a.x.co - 1)
  return ⟨0, 1, a.x.inL, a.x.link, a.x.fr, a.x.co⟩

instance stepElaborated : ElaboratedCircuit (F P) (KX HFCells unit) HFCells (stepMain l) := by
  elaborate_circuit

def step : GeneralFormalCircuit (F P) (KX HFCells unit) HFCells where
  main := stepMain l
  elaborated := stepElaborated l
  Spec a o _ := ProverReq l a.x ∧ o = outOf a.x
  ProverAssumptions a _ _ := ProverReq l a.x
  soundness := by
    circuit_proof_start [stepMain, ProverReq, outOf]
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_holds
    refine ⟨?_, h2, ?_, ?_, ?_⟩
    · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)
    · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h3)
    · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h4)
    · exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h5)
  completeness := by
    circuit_proof_start [stepMain, ProverReq]
    obtain ⟨h1, h2, h3, h4, h5⟩ := h_assumptions
    simp [h1, h2, h3, h4, h5]

theorem one_ne_zero' : (1 : F P) ≠ 0 := one_ne_zero

/-- The cells pass the step's test: their part is ready, and the output stands for its front. -/
theorem ready_of_req (hl : l < P) {x : HFCells (F P)} (h : ProverReq l x) :
    (absP x).ready l ∧ absP (outOf x) = (absP x).front := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨⟨by simp [absP, h1], by simp [absP, h2, one_ne_zero'.symm], ?_, by simp [absP, h4],
    by simp [absP, h5]⟩, ?_⟩
  · simp only [absP, h3]
    exact ZMod.val_cast_of_lt hl
  · simp [absP, outOf, HFP.front, one_ne_zero'.symm]

/-- **The step's duty**: the one position of `qHF l`. -/
theorem stepOK (hl : l < P) :
    ∀ a o d, (step l).Spec a o d → StepOK (cutsHF l) 0 RHF.toR.Rel 1 1 a.k.val a.x o := by
  rintro a o d ⟨hr, rfl⟩ hk1 hk2 s hs
  have hk : a.k.val = 1 := by omega
  obtain ⟨hready, hout⟩ := ready_of_req l hl hr
  refine Or.inl ⟨(absP a.x).front, hout.symm, ?_⟩
  change s = absP a.x at hs
  subst hs
  rw [hk]
  exact segment_ready hready

/-- The step circuit uses no channel. -/
theorem step_guar (ch : RawChannel (F P)) (h : ch ∈ (step l).channelsWithGuarantees) : False := by
  simp only [step, stepElaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp [circuit_norm] at h

/-! ## The kind -/

theorem size2 : 2 ≤ ProvableType.size HFCells := by rw [size_hf]; norm_num
theorem sizeL : 8 * (ProvableType.size HFCells + 2) < 2 ^ 64 := by rw [size_hf]; norm_num

/-- The cut-digest gadget on the cut cells, today's hash. -/
def gadget : CutDigest.Gadget stateHashI HFCells := CutDigest.blake2b HFCells size2 sizeL

theorem hsb : ∀ y, sbHF.enc y = Ledger.stateBytesCanon (CutDigest.rel RHF.toR.Cells) y := fun _ => rfl

def chainName : String := "chain:hfront"

/-- The entry's hint cells (hint table `hfront`, cells 0–5). -/
def entryHint (_ : Var (Msg HFCells) (F P)) : HFCells (Cell (F P)) :=
  ⟨.witness (.hintGet "hfront" 6 (.const 0) 0), .witness (.hintGet "hfront" 6 (.const 0) 1),
    .witness (.hintGet "hfront" 6 (.const 0) 2), .witness (.hintGet "hfront" 6 (.const 0) 3),
    .witness (.hintGet "hfront" 6 (.const 0) 4), .witness (.hintGet "hfront" 6 (.const 0) 5)⟩

/-- Padding cells: they pass the step's test. -/
def padCells : HFCells (F P) := ⟨1, 0, 0, (l : F P), 1, 1⟩

def stepPad : StepIn HFCells unit (F P) := ⟨0, 0, padCells l, ()⟩
def entryPad : EnIn HFCells (F P) := ⟨0, padCells l⟩
def exitPad : ExIn HFCells unit (F P) := ⟨0, padCells l, ()⟩

/-- The exit's view is the cells themselves (`Finish` is `True`). -/
def view (x : Var HFCells (F P)) : Var HFCells (F P) := x
def viewV (x : HFCells (F P)) : HFCells (F P) := x
theorem hview (env : Environment (F P)) (x : Var HFCells (F P)) :
    eval env (view x) = viewV (eval env x) := rfl

def FinZ (_ _ : HFCells (F P)) : Prop := True

variable (nP nO : ℕ)

def pv (_ : Var (ChunkPub nP nO) (F P)) : Var HFCells (F P) := ⟨0, 0, 0, 0, 0, 0⟩

theorem gChans {ch : RawChannel (F P)} (h : ch ∈ (gadget).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadget, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadget_names : ∀ ch ∈ (gadget).circuit.channelsWithGuarantees ++
    (gadget).circuit.channelsWithRequirements, ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- **The head front's chunk kind**: chunk 0 of `cutsHF l`, one step of one position. -/
def kind (hl : l < P) : ChunkVmPub.Kind nP nO RHF.toR (cutsHF l) sbHF (fun _ _ => True)
    (fun _ _ => True) (0 : Fin 1) HFCells RHF.toR.Rel FinZ 1 1 chainName :=
  ChunkVmPub.Std.kind RHF.toR gadget view viewV (cutsHF l) sbHF (fun _ _ => True)
    (fun _ _ => True) FinZ 0 hview hsb rfl
    (fun _ _ x => ⟨_, trivial, rfl⟩) (fun _ _ => trivial) (pv nP nO) (fun _ _ _ _ => trivial) 1 1
    chainName (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) rfl (step l)
    (fun _ _ => trivial) (stepOK l hl)
    (by
      intro ch hch
      rcases List.mem_append.mp hch with h | h
      · exact (step_guar l ch h).elim
      · simp [step] at h)
    gadget_names (fun _ => ()) entryHint (stepPad l) (entryPad l) (exitPad l)

/-! ## The ensemble: the hash chips and the kind's VM -/

open FlashVerify.Pilot.ChunkVmPub (Kind entryComp stepComp exitComp entryRow stepRow exitRow chain)

variable (hl : l < P) (balance : Balance (F P))

theorem fresh : (kind l nP nO hl).vm.channel.name ∉
    (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels, Kind.vm, chain]
  simp [chainName, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel, gChannel]

theorem notFin : (kind l nP nO hl).vm.channel.toRaw ∉
    (ChipBase.base (ChunkPub nP nO) balance).finished :=
  fun h => fresh l nP nO hl balance
    (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (ChipBase.base (ChunkPub nP nO) balance).finished := by
  rw [ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kind l nP nO hl).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables =
    [(kind l nP nO hl).entryC, (kind l nP nO hl).stepC, (kind l nP nO hl).exitC, fComponent,
      xComponent, gComponent, byteXor.component, bytes.component] := rfl

def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (ChipBase.base (ChunkPub nP nO) balance).addVm (kind l nP nO hl).vm (fresh l nP nO hl balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := qHF l) RHF.toR gadget).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin nP nO balance (gChans (std_entry_guar (Q := qHF l) RHF.toR gadget ch h2)))
        · exact (step_guar l ch h).elim
        · have h2 : ch ∈ (ChunkVmPub.Std.exit (Q := qHF l) RHF.toR gadget view viewV
              hview).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _ (gFin nP nO balance
            (gChans (std_exit_guar (Q := qHF l) RHF.toR gadget view viewV hview ch h2))))
    (by
      have key : ∀ ch, ch = (kind l nP nO hl).vm.channel.toRaw →
          ch ∈ (kind l nP nO hl).vm.channel.toRaw ::
            (ChipBase.base (ChunkPub nP nO) balance).channels ∧
          ch ∉ (ChipBase.base (ChunkPub nP nO) balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin l nP nO hl balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        chainName])

/-- **Ensemble soundness** at every balance check: each public tuple `(pub, digIn, digOut)` meets
`ChunkSpecR` for the head front's part, chunk 0 of `cutsHF l`. -/
theorem ensemble_soundness :
    (ensemble l nP nO hl balance).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR RHF.toR (cutsHF l) sbHF (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) :=
  (kind l nP nO hl).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kind l nP nO hl).vm.tables ++ (ChipBase.base (ChunkPub nP nO) balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble l nP nO hl b).ensemble = (ensemble l nP nO hl b').ensemble := rfl

/-- **The head front's `ChunkSoundR`** on the VM ensemble (built for any balance `b`). -/
theorem chunkSoundR (b : Balance (F P)) :
    Ledger.ChunkSoundR RHF.toR (fun _ => (ensemble l nP nO hl b).ensemble) (cutsHF l) sbHF
      (fun _ _ => True) (fun _ _ => True) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indep l nP nO hl b balance']
  exact ensemble_soundness l nP nO hl balance'

end FlashVerify.Lane.Head.HeadFront
