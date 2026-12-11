import FlashVerify.Lane.Prox.K12ChunkDuties
import FlashVerify.Lane.Prox.K12ChunkForward

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! Relation-parametric K12-C assembly. This is scaffolding: `Rows` and
`Closure` expose the remaining implementation duties, rather than claiming
a concrete K12 kind. Neither the raw state nor its uniqueness is chosen here.
The plan check is fixed to the contract-17 schedule, never a free selector. -/
namespace FlashVerify.Lane.Prox.K12ChunkAssembly

open FlashVerify.Contract FlashVerify.Compose FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm FlashVerify.Pilot.ChunkVmM
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

def tag : Fin 9 → String :=
  !["front", "bat", "fold-start", "fold-round", "switch", "behind-batch",
    "base-read", "settle", "base"]

section
variable {Q : SeqSpec} {C : TypeMap} [ProvableType C]
  (RC : C (F P) → Q.σ → Prop) (ρ : Nat → Nat)
  (inst : K12Kind.Instance) (ns : List Nat) (off n : Nat) (name planName : String)

/-- K12-C implementation obligations, still to be filled by concrete shape
wrappers. These are not hypotheses owed elsewhere or an assumed whole-kind
soundness theorem. Every semantic duty is the actual MS-1 position duty. -/
structure Rows where
  H : Fin 9 → TypeMap
  [iH : ∀ s, ProvableType (H s)]
  step : (s : Fin 9) → GeneralFormalCircuit (F P) (StepA C (H s) 10) C
  assume : ∀ s a d, (step s).Assumptions a d
  duty : ∀ s, PosDuty Q RC
    (tableAt off (K12ChunkDuties.slice inst ns off n) s) off ρ n (step s)
  fresh : ∀ s off' a,
    ∀ ia ∈ FlatOperation.interactions ((step s).toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name
  hint : (s : Fin 9) → Var (Msg C) (F P) → H s (Cell (F P))
  pad : (s : Fin 9) → StepA C (H s) 10 (F P)

attribute [instance] Rows.iH

theorem check_fresh (hpos : off + n < P) (hne : planName ≠ name) (s : Fin 9) :
    ∀ off' a, ∀ ia ∈ FlatOperation.interactions
      (((K12ChunkDuties.check inst ns off n planName hpos).circ s).toSubcircuit off' a).ops.toFlat,
      ia.channel.name ≠ name := by
  apply name_ok
  intro ch hch
  rcases List.mem_append.mp hch with h | h
  · have he : ch = (planL planName (K12ChunkDuties.slice inst ns off n)).channel.toRaw := by
      simpa only [K12ChunkDuties.check, PlanCheck.table, tableCirc, tableElaborated,
        circuit_norm] using h
    rw [he]
    exact hne
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

variable {nP nO N L : Nat} (R : StateRelR Q.σ) (cuts : Cuts Q N)
  (sb : StateBytes R.Cells L)
  (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)

/-- Once the relation-specific ends and all nine wrappers have been proved,
this constructor supplies the actual MS-1 tables and their plan dispatch. -/
def kind (E : Ends nP nO R cuts sb Start Finish i C RC ρ n name)
    (rows : Rows RC ρ inst ns off n name)
    (mono : ProgMono cuts i ρ n) (hP : n + 2 < P) (hpos : off + n < P)
    (hne : planName ≠ name)
    (hnames : (E.entryC.circuit.name ::
      (List.ofFn fun s => name ++ ":step:" ++ tag s) ++ [E.exitC.circuit.name]).Nodup) :
    MKind nP nO R cuts sb Start Finish i C RC ρ n name 9 10 where
  ends := E
  mono := mono
  check := K12ChunkDuties.check inst ns off n planName hpos
  off := off
  hP := hP
  hpos := hpos
  H := rows.H
  tag := tag
  hnames := hnames
  step := rows.step
  stepA := rows.assume
  stepS := rows.duty
  stepN := rows.fresh
  checkN := check_fresh inst ns off n name planName hpos hne
  stepHint := rows.hint
  stepPad := rows.pad

end

section Ensemble
variable {nP nO : Nat} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : Nat}
  {cuts : Cuts Q N} {sb : StateBytes R.Cells L}
  {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop}
  {ρ : Nat → Nat} {n : Nat} {name : String}
  (K : MKind nP nO R cuts sb Start Finish i C RC ρ n name 9 10)
  {balance : Balance (F P)} (base : SoundEnsemble (F P) (ChunkPub nP nO) balance)

/-- Circuit/channel obligations for a closed chunk. `base` must contain the
local RC-1, forest, blob/hash and plan producers. It cannot borrow tables
from another chunk: every external guarantee must already be finished here.
These are K12-C assembly duties, not assumptions on an accepted witness. -/
structure Closure : Prop where
  fresh : K.vm.channel.name ∉ base.channels.map (·.name)
  guarantees : K.vm.verifier.channelsWithGuarantees ⊆ K.vm.channel.toRaw :: base.finished ∧
    ∀ t ∈ K.vm.tables, t.circuit.channelsWithGuarantees ⊆ K.vm.channel.toRaw :: base.finished
  requirements : (∀ ch ∈ K.vm.verifier.channelsWithRequirements,
      ch ∈ K.vm.channel.toRaw :: base.channels ∧ ch ∉ base.finished) ∧
    ∀ t ∈ K.vm.tables, ∀ ch ∈ t.circuit.channelsWithRequirements,
      ch ∈ K.vm.channel.toRaw :: base.channels ∧ ch ∉ base.finished
  names : ((K.vm.tables ++ base.tables).map (·.circuit.name)).Nodup
  assume : ∀ t ∈ base.tables, ∀ a d, t.Assumptions a d

def ensemble (closed : Closure K base) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  base.addVm K.vm closed.fresh closed.guarantees closed.requirements closed.names

theorem ensemble_tables (closed : Closure K base) :
    (ensemble K base closed).tables = K.vm.tables ++ base.tables := rfl

/-- Conditional assembly theorem. It becomes the concrete K12 chunk theorem
only after Rows, relation-specific Ends, the producer base and Closure are
constructed. No uniqueness proof for raw forms is attempted or assumed. -/
theorem chunkSoundR (closed : Closure K base) :
    (ensemble K base closed).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR R cuts sb Start Finish i) := by
  apply K.soundness (ensemble K base closed) rfl
  intro t ht
  rw [ensemble_tables] at ht
  rcases List.mem_append.mp ht with ht | ht
  · exact K.vm_assumptions t ht
  · exact closed.assume t ht

theorem forward_soundness (closed : Closure K base) :
    (ensemble K base closed).ensemble.Soundness balance (fun _ _ => True)
      (K12ChunkForward.Forward R cuts sb Finish i) := by
  intro c heights ha hs
  exact (chunkSoundR K base closed c heights ha hs).2

end Ensemble

end FlashVerify.Lane.Prox.K12ChunkAssembly
