import FlashVerify.Pilot.K7Ensemble
import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.ChunkVmPub
import FlashVerify.Pilot.ChipBase

/-!
# K7-1: the K7 chunk on G2's VM chain and cut-digest gadget, its reply bound to the public output

The 4.5 pilot (`Pilot.K7Chunk`, `Pilot.K7Ensemble`) was one hand-made row that emitted the chunk fact.
Here the same part (`K7P`, `q7`, `K7Cells`, `R7`, `cuts7`, `sb7`) is a **standard many-row chunk
kind** (`n = 1` step of `w = 1` position) on G2's chain with a public view (`Pilot.ChunkVmPub`):
* entry: the cut-digest gadget, hash as a parameter (`CutDigest.Gadget H`; instance
  `CutDigest.blake2b`, `H = stateHashI`);
* step: `step` — entered and no reply yet, the `REPLY` row (`K7.Row.circuit`), and the `REPLY` round
  fact pulled on `round:REPLY`; out: entered, reply present, the element, the next chain value;
* exit: the gadget, and the view `view` of the last cut cells (reply flag and reply, the rest 0);
* the verifier pulls the end message at `digOut` with the public view `pv`: reply flag 1, reply
  `(pub.output[nO - 1], 0, 0)`.

**The output binding (K7-1b).** K7 makes no CL-1 claim; its `Finish` is `Finish`: the end cut cells
have the reply present and equal to the public last output token (`example.y` in the stored run).
`ensemble_soundness` / `chunkSoundR` give `ChunkSpecR … Finish`; `reply_bound` reads it as: every state
behind `digIn` steps to one behind `digOut` whose reply is `K7.eOf (pub.output[nO - 1], 0, 0)`.

`ensemble`: `ChipBase.base` + the round-fact row (as in the pilot) + the kind's VM.
-/

namespace FlashVerify.Lane.Head.K7Chunk

open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Pilot.K7Chunk (K7P q7 K7Cells R7 cuts7 sb7 absP after elemOf elemOf_msg eR noDraws
  one_ne_zero' drawn_nil)
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)
open FlashVerify.Draw (P_eq)
open FlashVerify.E3 (Ext)
open Air.Flat

/-! ## The step's value fact: one `REPLY` round and K7's decision -/

theorem segment_of_facts (lab r V : ℕ) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48) (x : K7Cells (F P))
    (msg : Vector (Word (F P)) 3) (nonce : Word (F P)) (nxt : Vector (Word (F P)) 4) (e : Ext (F P))
    (drawn : DrawnCells eR false (F P))
    (hent : x.ent = 1) (hrp : x.rp = 0) (hrow : K7.Row.Spec V msg e)
    (hround : RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), x.rho, msg, nonce, nxt, drawn⟩ :
      RoundMsg 3 _ false (F P))) :
    (q7 lab r V).Segment 0 1 (absP x) (absP (after e nxt)) := by
  obtain ⟨blocks, hq, -⟩ := hround
  have hP : ∀ y : ℕ, y < 2 ^ 48 → ((y : F P)).val = y := fun y hy =>
    ZMod.val_natCast_of_lt (lt_trans hy (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num))
  dsimp only at hq
  rw [hP lab hlab, hP r hr] at hq
  simp only [wordOf] at hq
  refine ⟨fun _ => (msg.toList.map Word.toU, nonce.toU.toNat), ?_⟩
  show ((q7 lab r V).step 0 (absP x) (msg.toList.map Word.toU, nonce.toU.toNat)).bind
    ((q7 lab r V).runFrom _ 1 0) = some (absP (after e nxt))
  have ht : OnBytes.Desc.Reply.isToken V (elemOf (msg.toList.map Word.toU)) = true := by
    rw [elemOf_msg, ← hrow.2.1]
    exact K7.isToken_of_payload hrow.2.2
  simp only [q7, ↓reduceIte, absP, hent, hrp]
  erw [hq]
  simp only [decide_true, show ((0 : F P) = 1) = False from propext ⟨fun h => one_ne_zero' h.symm,
    False.elim⟩, ↓reduceIte, List.length_map, Vector.length_toList, true_and]
  rw [if_pos ht]
  show some _ = some _
  simp only [after, absP, decide_true, ↓reduceIte, elemOf_msg, K7.eOf, hrow.2.1]
  rfl

/-! ## The step circuit -/

/-- The step's own hint cells: the `REPLY` message words, the nonce, the next chain value. -/
structure SH (F : Type) where
  msg : Vector (Word F) 3
  nonce : Word F
  nxt : Vector (Word F) 4
deriving ProvableStruct

variable (lab r nb V : ℕ) (hV : 1 ≤ V) (hbound : V ≤ 2 ^ nb) (hp : 2 ^ (nb + 1) < P)

/-- The step's spec on values. -/
def StepSpec (a : KX K7Cells SH (F P)) (o : K7Cells (F P)) : Prop :=
  ∃ e, a.x.ent = 1 ∧ a.x.rp = 0 ∧ K7.Row.Spec V a.h.msg e ∧
    RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), a.x.rho, a.h.msg, a.h.nonce, a.h.nxt,
      ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P)) ∧ o = after e a.h.nxt

def stepMain (a : Var (KX K7Cells SH) (F P)) : Circuit (F P) (Var K7Cells (F P)) := do
  a.x.ent === 1
  a.x.rp === 0
  let e ← K7.Row.circuit nb V hV hbound hp a.h.msg
  (roundChannel 3 eR false .nothing 0 0).pull
    ⟨Expression.const (lab : F P), Expression.const (r : F P), a.x.rho, a.h.msg, a.h.nonce, a.h.nxt,
      noDraws⟩
  return ⟨1, 1, e, a.h.nxt⟩

set_option maxHeartbeats 4000000 in
instance stepElaborated : ElaboratedCircuit (F P) (KX K7Cells SH) K7Cells
    (stepMain lab r nb V hV hbound hp) := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
theorem stepSoundness : GeneralFormalCircuit.Soundness (Input := KX K7Cells SH) (Output := K7Cells) (F P)
    (stepMain lab r nb V hV hbound hp) (fun _ _ => True) (fun a o _ => StepSpec lab r V a o) := by
  circuit_proof_start [stepMain, K7.Row.circuit, roundChannel]
  obtain ⟨hent, hrp, hrow, hround⟩ := h_holds
  rw [drawn_nil (ProvableStruct.eval env noDraws)] at hround
  refine ⟨_, hent, hrp, hrow, hround, ?_⟩
  simp only [after, circuit_norm, explicit_provable_type]

set_option maxHeartbeats 8000000 in
theorem stepCompleteness : GeneralFormalCircuit.Completeness (Input := KX K7Cells SH) (Output := K7Cells)
    (F P) (stepMain lab r nb V hV hbound hp)
    (fun a _ _ => a.x.ent = 1 ∧ a.x.rp = 0 ∧ K7.Row.Honest V a.h.msg ∧
      RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), a.x.rho, a.h.msg, a.h.nonce, a.h.nxt,
        ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P))) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, K7.Row.circuit, roundChannel]
  obtain ⟨h1, h2, h3, h4⟩ := h_assumptions
  refine ⟨h1, h2, h3, ?_⟩
  rw [drawn_nil (ProvableStruct.eval env.toEnvironment noDraws)]
  exact h4

/-- **The K7 step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KX K7Cells SH) K7Cells where
  main := stepMain lab r nb V hV hbound hp
  elaborated := stepElaborated lab r nb V hV hbound hp
  Spec a o _ := StepSpec lab r V a o
  ProverAssumptions a _ _ := a.x.ent = 1 ∧ a.x.rp = 0 ∧ K7.Row.Honest V a.h.msg ∧
      RoundOK .nothing 0 0 (⟨(lab : F P), (r : F P), a.x.rho, a.h.msg, a.h.nonce, a.h.nxt,
        ⟨#v[], #v[], #v[], #v[]⟩⟩ : RoundMsg 3 eR false (F P))
  soundness := stepSoundness lab r nb V hV hbound hp
  completeness := stepCompleteness lab r nb V hV hbound hp

/-- **The step's duty** (`ChunkVm.StepOK` for chunk 0, one step of one position). -/
theorem step_ok (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48) :
    ∀ a o d, (step lab r nb V hV hbound hp).Spec a o d →
      StepOK (cuts7 lab r V) (0 : Fin 1) R7.toR.Rel 1 1 a.k.val a.x o := by
  rintro a o _ ⟨e, hent, hrp, hrow, hround, rfl⟩ hk1 hk2 s hs
  have hk : a.k.val = 1 := by omega
  left
  refine ⟨_, rfl, ?_⟩
  rw [hs, hk]
  exact segment_of_facts lab r V hlab hr a.x a.h.msg a.h.nonce a.h.nxt e _ hent hrp hrow hround

theorem step_guar (c : RawChannel (F P)) (h : c ∈ (step lab r nb V hV hbound hp).channelsWithGuarantees) :
    c = (roundChannel 3 eR false .nothing 0 0).toRaw ∨ c = bytes.channel.toRaw ∨
      c = xChannel.toRaw ∨ c = fChannel.toRaw := by
  revert h
  simp only [step, stepElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

/-! ## The kind -/

theorem size2 : 2 ≤ ProvableType.size K7Cells := by rw [K7Chunk.k7Cells_size]; norm_num
theorem sizeL : 8 * (ProvableType.size K7Cells + 2) < 2 ^ 64 := by rw [K7Chunk.k7Cells_size]; norm_num

instance : NeZero (ProvableType.size K7Cells) := ⟨by rw [K7Chunk.k7Cells_size]; norm_num⟩

/-- The cut-digest gadget on K7's cut cells, today's hash. -/
def gadget : CutDigest.Gadget stateHashI K7Cells := CutDigest.blake2b K7Cells size2 sizeL

theorem hsb : ∀ y, sb7.enc y = Ledger.stateBytesCanon (CutDigest.rel R7.toR.Cells) y := fun _ => rfl

/-- The chain's name. -/
def chainName : String := "chain:k7"

open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Pilot.K7Ensemble (hc hw2 wordOfNat leWord padNext)

/-- The entry's hint cells: the cut cells before the step (hint table `k7chunk`, cells 0–12). -/
def entryHint (_ : Var (Msg K7Cells) (F P)) : K7Cells (Cell (F P)) :=
  ⟨hc 0, hc 1, ⟨hc 2, hc 3, hc 4⟩, #v[hw2 5 6, hw2 7 8, hw2 9 10, hw2 11 12]⟩

/-- The step's hint cells: message, nonce, next chain value (cells 13–28). -/
def stepHint (_ : Var (Msg K7Cells) (F P)) : SH (Cell (F P)) :=
  ⟨#v[hw2 13 14, hw2 15 16, hw2 17 18], hw2 19 20, #v[hw2 21 22, hw2 23 24, hw2 25 26, hw2 27 28]⟩

/-- Padding cut cells (entered, no reply, zero chain value). -/
def padCells : K7Cells (F P) := ⟨1, 0, ⟨0, 0, 0⟩, Vector.replicate 4 ⟨0, 0⟩⟩

/-- A padding step runs the step's constraints and pulls a round fact, so it is the pilot's valid
dummy round (`K7Ensemble.chunkPad`). -/
def stepPad : StepIn K7Cells SH (F P) :=
  ⟨0, 0, padCells, ⟨Vector.replicate 3 ⟨0, 0⟩, ⟨0, 0⟩,
    #v[wordOfNat (leWord (padNext lab r) 0), wordOfNat (leWord (padNext lab r) 1),
      wordOfNat (leWord (padNext lab r) 2), wordOfNat (leWord (padNext lab r) 3)]⟩⟩

def entryPad : EnIn K7Cells (F P) := ⟨0, padCells⟩
def exitPad : ExIn K7Cells unit (F P) := ⟨0, padCells, ()⟩

variable (nP nO : ℕ) (hnO : 0 < nO) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)

/-! ## The output binding: the exit's view, the verifier's public view -/

/-- The exit's view of the last cut cells: the reply flag and the reply; the rest zero. -/
def view (x : Var K7Cells (F P)) : Var K7Cells (F P) := ⟨0, x.rp, x.e, Vector.replicate 4 ⟨0, 0⟩⟩

def viewV (x : K7Cells (F P)) : K7Cells (F P) := ⟨0, x.rp, x.e, Vector.replicate 4 ⟨0, 0⟩⟩

theorem hview (env : Environment (F P)) (x : Var K7Cells (F P)) :
    eval env (view x) = viewV (eval env x) := by
  simp only [view, viewV, circuit_norm, explicit_provable_type]
  rw [eval_vector, Vector.map_replicate]
  first | rfl | simp [circuit_norm, explicit_provable_type]

/-- The end message's cells against the end cut cells: same reply flag, same reply. -/
def FinZ (z y : K7Cells (F P)) : Prop := y.rp = z.rp ∧ y.e = z.e

/-- The public last output token (the 1001st in the stored run, `example.y`). -/
def lastOut {T : Type} (pub : PubIn nP nO T) : T := pub.output[nO - 1]'(Nat.sub_lt hnO Nat.one_pos)

/-- **K7's finish**: the reply is present and is the public last output token. -/
def Finish (pub : PubIn nP nO (F P)) (y : K7Cells (F P)) : Prop :=
  y.rp = 1 ∧ y.e = ⟨lastOut nP nO hnO pub, 0, 0⟩

/-- The verifier's public view: reply flag 1, reply `(pub.output[nO - 1], 0, 0)`. -/
def pv (c : Var (ChunkPub nP nO) (F P)) : Var K7Cells (F P) :=
  ⟨0, 1, ⟨lastOut nP nO hnO c.pub, 0, 0⟩, Vector.replicate 4 ⟨0, 0⟩⟩

theorem eval_lastOut (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) :
    lastOut nP nO hnO (eval env c).pub = Expression.eval env (lastOut nP nO hnO c.pub) := by
  simp only [lastOut, circuit_norm, explicit_provable_type]

theorem eval_pv (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) :
    eval env (pv nP nO hnO c) =
      (⟨0, 1, ⟨lastOut nP nO hnO (eval env c).pub, 0, 0⟩, Vector.replicate 4 ⟨0, 0⟩⟩ :
        K7Cells (F P)) := by
  rw [eval_lastOut]
  simp only [pv, circuit_norm, explicit_provable_type]
  rw [eval_vector, Vector.map_replicate]
  first | rfl | simp [circuit_norm, explicit_provable_type]

theorem hpv (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (y : K7Cells (F P))
    (h : FinZ (eval env (pv nP nO hnO c)) y) :
    Finish nP nO hnO (eval env c : ChunkPub nP nO (F P)).pub y := by
  rw [eval_pv] at h
  exact h

/-- **The cut digest's guarantees**: only `bytes`, `xor64` and `blake2b_f` (as `ChunkVmEx.gChans`). -/
theorem gChans {ch : RawChannel (F P)} (h : ch ∈ (gadget).circuit.channelsWithGuarantees) :
    ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw := by
  simp only [gadget, CutDigest.blake2b, CutDigest.circuit, CutDigest.elaborated, circuit_norm] at h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  simp only [or_self_left, List.mem_flatten, List.mem_ofFn] at h
  aesop

theorem gadget_names : ∀ ch ∈ (gadget).circuit.channelsWithGuarantees ++ (gadget).circuit.channelsWithRequirements,
    ch.name ≠ chainName := fun ch hch => by
  rcases List.mem_append.mp hch with h | h
  · rcases gChans h with rfl | rfl | rfl <;>
      simp [chainName, bytes, Channel.toRaw, Lookup.channel, xChannel, fChannel]
  · exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp)

/-- **The K7 chunk kind**: chunk 0 of `cuts7`, one step of one position; the exit's view and the
verifier's public view bind the reply to the public last output token (`Finish`). -/
def kind : ChunkVmPub.Kind nP nO R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (Finish nP nO hnO)
    (0 : Fin 1) K7Cells R7.toR.Rel FinZ 1 1 chainName :=
  ChunkVmPub.Std.kind R7.toR gadget view viewV (cuts7 lab r V) sb7 (fun _ _ => True)
    (Finish nP nO hnO) FinZ 0 hview hsb rfl
    (fun _ _ x => ⟨_, trivial, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (pv nP nO hnO) (hpv nP nO hnO) 1 1 chainName
    (by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num) rfl (step lab r nb V hV hbound hp) (fun _ _ => trivial)
    (step_ok lab r nb V hV hbound hp hlab hr)
    (by
      intro ch h
      rcases List.mem_append.mp h with h | h
      · rcases step_guar lab r nb V hV hbound hp ch h with rfl | rfl | rfl | rfl <;>
          simp [chainName, eR, Channel.toRaw, roundChannel, Lookup.channel, bytes, xChannel, fChannel]
      · simp [step] at h)
    gadget_names stepHint entryHint (stepPad lab r) entryPad exitPad

/-! ## The ensemble -/

open FlashVerify.Pilot.K7Ensemble (roundComponent roundRow roundRow_guar)
open FlashVerify.Pilot.ChunkVmPub (Kind entryComp stepComp exitComp entryRow stepRow exitRow chain)

section Generic

variable {nP nO : ℕ} {Q : SeqSpec} {R : StateRelR Q.σ} {N L : ℕ} {cuts : Cuts Q N}
  {sb : StateBytes R.Cells L} {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
  {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {FinZ : C (F P) → R.Cells (F P) → Prop}
  {w n : ℕ} {name : String}
  (K : Kind nP nO R cuts sb Start Finish i C RC FinZ w n name)

/-! The VM's channel lists, generic (as in the G2 worked example `Pilot/ChunkVmEx.lean`). -/

theorem ver_guar (ch : RawChannel (F P)) (h : ch ∈ K.vm.verifier.channelsWithGuarantees) :
    ch = K.vm.channel.toRaw := by
  simp only [Kind.vm] at h ⊢
  simp [ChunkVmPub.verifier, circuit_norm] at h
  exact h

theorem ver_req (ch : RawChannel (F P)) (h : ch ∈ K.vm.verifier.channelsWithRequirements) :
    ch = K.vm.channel.toRaw := by
  simp only [Kind.vm] at h ⊢
  simp [ChunkVmPub.verifier, circuit_norm] at h
  exact h

theorem tables_guar (t : Component (F P)) (ht : t ∈ K.vm.tables) (ch : RawChannel (F P))
    (h : ch ∈ t.circuit.channelsWithGuarantees) :
    ch = K.vm.channel.toRaw ∨ ch ∈ K.entry.channelsWithGuarantees ∨
      ch ∈ K.step.channelsWithGuarantees ∨ ch ∈ K.exit.channelsWithGuarantees := by
  simp only [Kind.vm, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  all_goals
    simp only [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow,
      stepRow, exitRow, ChunkVmPub.entryElaborated, ChunkVmPub.stepElaborated, ChunkVmPub.exitElaborated,
      ChunkVmPub.entryMain, ChunkVmPub.stepMain, ChunkVmPub.exitMain, Kind.vm, circuit_norm] at h ⊢
    try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h ⊢
    try unfold ElaboratedCircuit.channelsWithGuarantees at h ⊢
    try dsimp only at h ⊢
    try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nil_append,
      List.append_nil] at h ⊢
    try tauto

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

theorem std_entry_guar {H : CutHashI} (R : StateRelR Q.σ) (G : FlashVerify.Pilot.CutDigest.Gadget H R.Cells)
    (ch : RawChannel (F P)) (h : ch ∈ (ChunkVm.Std.entry R G).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [ChunkVm.Std.entry, ChunkVm.Std.entryMain, ChunkVm.Std.entryElaborated, circuit_norm] using h

theorem std_exit_guar {H : CutHashI} (R : StateRelR Q.σ) (G : FlashVerify.Pilot.CutDigest.Gadget H R.Cells)
    (view : Var R.Cells (F P) → Var R.Cells (F P)) (viewV : R.Cells (F P) → R.Cells (F P))
    (hview : ∀ (env : Environment (F P)) (x : Var R.Cells (F P)), eval env (view x) = viewV (eval env x))
    (ch : RawChannel (F P)) (h : ch ∈ (ChunkVmPub.Std.exit R G view viewV hview).channelsWithGuarantees) :
    ch ∈ G.circuit.channelsWithGuarantees := by
  simpa [ChunkVmPub.Std.exit, ChunkVmPub.Std.exitMain, ChunkVmPub.Std.exitElaborated, circuit_norm]
    using h

end Generic

variable (balance : Balance (F P))

/-- The round channel. -/
abbrev rc : RawChannel (F P) := (roundChannel 3 eR false .nothing 0 0).toRaw

theorem rc_fresh : (rc).name ∉ (ChipBase.base (ChunkPub nP nO) balance).channels.map (·.name) := by
  simp only [ChipBase.base_channels]
  simp [rc, roundChannel, eR, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel, fChannel,
    gChannel]

/-- The chips (`ChipBase.base`) and the `REPLY` round-fact row, `round:REPLY` finished. -/
def below : SoundEnsemble (F P) (ChunkPub nP nO) balance :=
  ChipBase.base (ChunkPub nP nO) balance
  |>.addChannel rc (rc_fresh nP nO balance)
  |>.addTable (roundComponent lab r hlab hr)
    (fun c hc => by
      show c ∈ (ChipBase.base (ChunkPub nP nO) balance).finished
      rw [ChipBase.base_finished]
      rcases roundRow_guar lab r hlab hr c hc with rfl | rfl | rfl <;> simp)
    (fun c hc => by
      rw [show (roundComponent lab r hlab hr).circuit.channelsWithRequirements = [rc] from rfl] at hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨List.mem_cons_self .., fun h => rc_fresh nP nO balance
        (List.mem_map.mpr ⟨_, (ChipBase.base (ChunkPub nP nO) balance).finished_subset h, rfl⟩)⟩)
    (by
      show _ ∉ (ChipBase.base (ChunkPub nP nO) balance).tables.map _
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        roundComponent, roundRow, RoundFact.row, bytes, byteXor, eR])
  |>.markFinished rc (List.mem_cons_self ..)

theorem below_channels : (below lab r nP nO hlab hr balance).channels =
    rc :: (ChipBase.base (ChunkPub nP nO) balance).channels := rfl
theorem below_finished : (below lab r nP nO hlab hr balance).finished =
    rc :: (ChipBase.base (ChunkPub nP nO) balance).finished := rfl
theorem below_tables : (below lab r nP nO hlab hr balance).tables =
    roundComponent lab r hlab hr :: (ChipBase.base (ChunkPub nP nO) balance).tables := rfl

theorem fresh : (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.channel.name ∉
    (below lab r nP nO hlab hr balance).channels.map (·.name) := by
  rw [below_channels, ChipBase.base_channels]
  simp only [Kind.vm, chain]
  simp [chainName, rc, roundChannel, eR, bytes, byteXor, Channel.toRaw, Lookup.channel, xChannel,
    fChannel, gChannel]

theorem notFin : (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.channel.toRaw ∉
    (below lab r nP nO hlab hr balance).finished :=
  fun h => fresh lab r nb V hV hbound hp nP nO hnO hlab hr balance
    (List.mem_map.mpr ⟨_, (below lab r nP nO hlab hr balance).finished_subset h, rfl⟩)

theorem gFin {ch : RawChannel (F P)}
    (h : ch = bytes.channel.toRaw ∨ ch = xChannel.toRaw ∨ ch = fChannel.toRaw) :
    ch ∈ (below lab r nP nO hlab hr balance).finished := by
  rw [below_finished, ChipBase.base_finished]
  rcases h with rfl | rfl | rfl <;> simp

theorem tables_eq : (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.tables ++
    (below lab r nP nO hlab hr balance).tables =
    [(kind lab r nb V hV hbound hp nP nO hnO hlab hr).entryC,
      (kind lab r nb V hV hbound hp nP nO hnO hlab hr).stepC,
      (kind lab r nb V hV hbound hp nP nO hnO hlab hr).exitC, roundComponent lab r hlab hr,
      fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- **The K7 chunk ensemble**: the chips, the round-fact row, the kind's VM (entry, step, exit,
chain `chain:k7`; the verifier pushes `(0, digIn)` and pulls `(3, digOut)`). -/
def ensemble : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  (below lab r nP nO hlab hr balance).addVm (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm
    (fresh lab r nb V hV hbound hp nP nO hnO hlab hr balance)
    (by
      refine ⟨fun ch hch => ?_, fun t ht ch hch => ?_⟩
      · rw [ver_guar _ ch hch]; exact List.mem_cons_self ..
      · rcases tables_guar _ t ht ch hch with h | h | h | h
        · rw [h]; exact List.mem_cons_self ..
        · have h2 : ch ∈ (ChunkVm.Std.entry (Q := q7 lab r V) R7.toR gadget).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _
            (gFin lab r nP nO hlab hr balance (gChans (std_entry_guar (Q := q7 lab r V) R7.toR gadget ch h2)))
        · refine List.mem_cons_of_mem _ ?_
          rcases step_guar lab r nb V hV hbound hp ch h with h' | h'
          · rw [h', below_finished]; exact List.mem_cons_self ..
          · exact gFin lab r nP nO hlab hr balance h'
        · have h2 : ch ∈ (ChunkVmPub.Std.exit (Q := q7 lab r V) R7.toR gadget view viewV
              hview).channelsWithGuarantees := h
          exact List.mem_cons_of_mem _ (gFin lab r nP nO hlab hr balance
            (gChans (std_exit_guar (Q := q7 lab r V) R7.toR gadget view viewV hview ch h2))))
    (by
      have key : ∀ ch, ch = (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.channel.toRaw →
          ch ∈ (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.channel.toRaw ::
            (below lab r nP nO hlab hr balance).channels ∧
          ch ∉ (below lab r nP nO hlab hr balance).finished := by
        rintro _ rfl
        exact ⟨List.mem_cons_self .., notFin lab r nb V hV hbound hp nP nO hnO hlab hr balance⟩
      refine ⟨fun ch hch => key ch (ver_req _ ch hch), fun t ht ch hch => key ch ?_⟩
      rcases tables_req _ t ht ch hch with h | h | h | h
      · exact h
      all_goals exact absurd (show ch ∈ ([] : List (RawChannel (F P))) from h) (by simp))
    (by
      rw [tables_eq]
      simp [Kind.entryC, Kind.stepC, Kind.exitC, entryComp, stepComp, exitComp, entryRow, stepRow,
        exitRow, ChipBase.gName, ChipBase.xName, ChipBase.fName, bytes, byteXor, circuit_norm,
        roundComponent, roundRow, RoundFact.row, eR, chainName])

/-- **Ensemble soundness** at every balance check: each public tuple `(pub, digIn, digOut)` meets
`ChunkSpecR` for the K7 part, chunk 0 of `cuts7`, with `Finish`: the end state's reply is the public
last output token. -/
theorem ensemble_soundness :
    (ensemble lab r nb V hV hbound hp nP nO hnO hlab hr balance).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (Finish nP nO hnO) (0 : Fin 1)) :=
  (kind lab r nb V hV hbound hp nP nO hnO hlab hr).soundness _ rfl (by
    intro c hc _ _
    have hc' : c ∈ (kind lab r nb V hV hbound hp nP nO hnO hlab hr).vm.tables ++
      (below lab r nP nO hlab hr balance).tables := hc
    rw [tables_eq] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)

/-- The tables, channels and verifier do not depend on the balance check the ensemble was built
for. -/
theorem ensemble_indep (b b' : Balance (F P)) :
    (ensemble lab r nb V hV hbound hp nP nO hnO hlab hr b).ensemble =
      (ensemble lab r nb V hV hbound hp nP nO hnO hlab hr b').ensemble := rfl

/-- **The K7 part's `ChunkSoundR`** on the VM ensemble (built for any balance `b`). -/
theorem chunkSoundR (b : Balance (F P)) :
    Ledger.ChunkSoundR R7.toR
      (fun _ => (ensemble lab r nb V hV hbound hp nP nO hnO hlab hr b).ensemble)
      (cuts7 lab r V) sb7 (fun _ _ => True) (Finish nP nO hnO) := by
  intro i balance'
  rw [Subsingleton.elim i 0, ensemble_indep lab r nb V hV hbound hp nP nO hnO hlab hr b balance']
  exact ensemble_soundness lab r nb V hV hbound hp nP nO hnO hlab hr balance'

/-- **The reply is bound to the public output.** At every balance check, for each accepted public
tuple `c`: every state behind `digIn` steps (the `REPLY` round and K7's decision) to a state behind
`digOut` whose reply is the public last output token `c.pub.output[nO - 1]` (as an element
`(t, 0, 0)`), or there is a hash collision. -/
theorem reply_bound {c : ChunkPub nP nO (F P)}
    (h : ChunkSpecR R7.toR (cuts7 lab r V) sb7 (fun _ _ => True) (Finish nP nO hnO) (0 : Fin 1) c) :
    ∀ (x : K7Cells (F P)) (s : K7P), digestOf c.digIn = stateHash (sb7.enc x) → R7.toR.Rel x s →
      (∃ (x' : K7Cells (F P)) (s' : K7P), digestOf c.digOut = stateHash (sb7.enc x') ∧
        R7.toR.Rel x' s' ∧ (q7 lab r V).Segment 0 1 s s' ∧
        s'.reply = some (K7.eOf ⟨lastOut nP nO hnO c.pub, 0, 0⟩)) ∨ HashCollision := by
  intro x s hx hs
  rcases h.2 x s hx hs with ⟨x', s', h1, h2, h3, h4⟩ | hc
  · obtain ⟨hrp, he⟩ := h4 rfl
    refine Or.inl ⟨x', s', h1, h2, h3, ?_⟩
    have hs' : s' = absP x' := h2
    rw [hs']
    simp only [absP, hrp, if_true, he]
  · exact Or.inr hc

end FlashVerify.Lane.Head.K7Chunk
