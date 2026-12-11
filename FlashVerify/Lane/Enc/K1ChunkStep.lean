import FlashVerify.Lane.Enc.K1ChunkSeq
import FlashVerify.Pilot.ChunkVmStd

/-!
# K1-C: the K1 send's step circuit and its chunk kind (G2)

One step row = one K1 send = both positions of `k1Q` (`w = 2`). The row:
* checks the carried stage is 0;
* pulls the `SEND seed` round fact on `round:SEND seed` (kind `seeds`, counter `r0`, at the carried
  chain value) and the `SEND answer` round fact on `round:SEND answer` (kind `nothing`, counter
  `r0 + 1`, at the seed round's next chain value);
* checks the seed's factor (the last drawn element) is not 0 (`Draws.NonZero`, one inverse);
* outputs stage 2, the answer round's next chain value, the seed round's words and draws, the
  answer words.

`step_ok`: the row's spec gives `ChunkVm.StepOK` (the segment `0 → 2`, `segment_of_facts`).
`kind`: the standard many-row kind (`ChunkVm.Std.kind`): entry and exit are a cut-digest gadget
`G : CutDigest.Gadget H` with the hash a parameter (`hH : H.hash = stateHash`; today
`CutDigest.blake2b`, `H = stateHashI`), the chunk has `n = 1` step of `w = 2` positions.
-/

namespace FlashVerify.Lane.Enc.K1Chunk

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind)
open FlashVerify.Draw (P_eq)
open Air.Flat

/-- The step's own hint cells: both rounds' message words, nonces, next chain values and draws. -/
structure SH (nR : ℕ) (e1 e2 : Fmt.Entry) (nW : ℕ) (F : Type) where
  msg1 : Vector (Word F) nR
  nonce1 : Word F
  nx1 : Vector (Word F) 4
  d1 : DrawnCells e1 false F
  msg2 : Vector (Word F) nW
  nonce2 : Word F
  nx2 : Vector (Word F) 4
  d2 : DrawnCells e2 false F
deriving ProvableStruct

/-- **The send circuit's input** (the interface of K1-1's composed `Send.circuit`): the seed
round's drawn elements and the answer round's message words, i.e. the transcript values of the two
round views `sendP` reads. -/
structure SendIn (e1 : Fmt.Entry) (nW : ℕ) (F : Type) where
  sd : Vector (Ext F) e1.drawE
  an : Vector (Word F) nW
deriving ProvableStruct

variable (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (K1 nA nW : ℕ) (hE : 0 < e1.drawE)
  (SC : GeneralFormalCircuit (F P) (SendIn e1 nW) unit)

/-- **What the send circuit must give** (its soundness, through `Send.spec_iff`): at cells passing
its spec, with the seed's factor not 0, the decision says yes on the two round views they spell.
For K1-1's `Send.circuit`: soundness ⇒ `Nonempty (Send.Spec groundG p true d sent r₁ r₂ out)` ⇒
`sendP … = some out` (`K1ChunkSend.tie_send`). -/
def SendTie (dec : Fmt.RoundView → Fmt.RoundView → Bool) : Prop :=
  ∀ (x : SendIn e1 nW (F P)) o data, SC.Spec x o data →
    FlashVerify.E3.toE (x.sd[e1.drawE - 1]'(by omega)) ≠ 0 →
    dec ⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf nA (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ = true

abbrev KI := KX (K1Cells nR e1 nW) (SH nR e1 e2 nW)

/-- The step's spec on values. -/
def StepSpec (a : KI nR e1 e2 nW (F P)) (o : K1Cells nR e1 nW (F P)) (data : ProverData (F P)) : Prop :=
  a.x.st = 0 ∧
  RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), a.x.rho, a.h.msg1, a.h.nonce1, a.h.nx1, a.h.d1⟩ :
    RoundMsg nR e1 false (F P)) ∧
  RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), a.h.nx1, a.h.msg2, a.h.nonce2, a.h.nx2,
    a.h.d2⟩ : RoundMsg nW e2 false (F P)) ∧
  FlashVerify.E3.toE (a.h.d1.elems[e1.drawE - 1]'(by omega)) ≠ 0 ∧
  SC.Spec ⟨a.h.d1.elems, a.h.msg2⟩ () data ∧
  o = after nR e1 nW a.h.nx2 a.h.msg1 a.h.d1.elems a.h.msg2

def stepMain (a : Var (KI nR e1 e2 nW) (F P)) : Circuit (F P) (Var (K1Cells nR e1 nW) (F P)) := do
  a.x.st === 0
  (roundChannel nR e1 false .seeds 0 K1).pull
    ⟨Expression.const (lab : F P), Expression.const (r0 : F P), a.x.rho, a.h.msg1, a.h.nonce1, a.h.nx1,
      a.h.d1⟩
  (roundChannel nW e2 false .nothing 0 0).pull
    ⟨Expression.const (lab : F P), Expression.const ((r0 + 1 : ℕ) : F P), a.h.nx1, a.h.msg2,
      a.h.nonce2, a.h.nx2, a.h.d2⟩
  Transcript.Draws.NonZero (a.h.d1.elems[e1.drawE - 1]'(by omega))
  let _ ← SC ⟨a.h.d1.elems, a.h.msg2⟩
  return ⟨2, a.h.nx2, a.h.msg1, a.h.d1.elems, a.h.msg2⟩

set_option maxHeartbeats 4000000 in
instance stepElaborated : ElaboratedCircuit (F P) (KI nR e1 e2 nW) (K1Cells nR e1 nW)
    (stepMain lab r0 nR e1 e2 K1 nW hE SC) := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
theorem stepSoundness (hSA : ∀ x d, SC.Assumptions x d) :
    GeneralFormalCircuit.Soundness (Input := KI nR e1 e2 nW)
    (Output := K1Cells nR e1 nW) (F P) (stepMain lab r0 nR e1 e2 K1 nW hE SC) (fun _ _ => True)
    (fun a o d => StepSpec lab r0 nR e1 e2 K1 nW hE SC a o d) := by
  circuit_proof_start [stepMain, roundChannel, Transcript.Draws.NonZero]
  obtain ⟨hst, h1, h2, hnz, hsc⟩ := h_holds
  have he : eval env input_var_h_d1_elems = input_h_d1_elems := by tauto
  have hm : eval env input_var_h_msg2 = input_h_msg2 := by tauto
  refine ⟨?_, Or.inr (hSA _ _)⟩
  unfold StepSpec
  refine ⟨hst, h1, h2, ?_, ?_, ?_⟩
  · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector] at hnz
    rw [he] at hnz
    exact hnz
  · have := hsc (hSA _ _)
    simpa [circuit_norm, explicit_provable_type, he, hm] using this
  · simp only [after, circuit_norm, explicit_provable_type]

/-- The honest prover's step: stage 0, both round facts true, the factor not 0, the send circuit's
honest inputs. -/
def StepHonest (a : KI nR e1 e2 nW (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  a.x.st = 0 ∧
  RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), a.x.rho, a.h.msg1, a.h.nonce1, a.h.nx1, a.h.d1⟩ :
    RoundMsg nR e1 false (F P)) ∧
  RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), a.h.nx1, a.h.msg2, a.h.nonce2, a.h.nx2,
    a.h.d2⟩ : RoundMsg nW e2 false (F P)) ∧
  FlashVerify.E3.toE (a.h.d1.elems[e1.drawE - 1]'(by omega)) ≠ 0 ∧
  SC.ProverAssumptions ⟨a.h.d1.elems, a.h.msg2⟩ data hint

set_option maxHeartbeats 8000000 in
theorem stepCompleteness : GeneralFormalCircuit.Completeness (Input := KI nR e1 e2 nW)
    (Output := K1Cells nR e1 nW) (F P) (stepMain lab r0 nR e1 e2 K1 nW hE SC)
    (fun a d h => StepHonest lab r0 nR e1 e2 K1 nW hE SC a d h) (fun _ _ _ => True) := by
  circuit_proof_start [stepMain, roundChannel, Transcript.Draws.NonZero]
  obtain ⟨h0, h1, h2, h3, h4⟩ := h_assumptions
  have he : eval env.toEnvironment input_var_h_d1_elems = input_h_d1_elems := by tauto
  have hm : eval env.toEnvironment input_var_h_msg2 = input_h_msg2 := by tauto
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
    rw [he]
    exact h3
  · simpa [circuit_norm, explicit_provable_type, he, hm] using h4

variable (hSA : ∀ x d, SC.Assumptions x d)

/-- **The K1 send step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KI nR e1 e2 nW) (K1Cells nR e1 nW) where
  main := stepMain lab r0 nR e1 e2 K1 nW hE SC
  elaborated := stepElaborated lab r0 nR e1 e2 K1 nW hE SC
  Spec a o d := StepSpec lab r0 nR e1 e2 K1 nW hE SC a o d
  ProverAssumptions a d h := StepHonest lab r0 nR e1 e2 K1 nW hE SC a d h
  channelsWithRequirements := SC.channelsWithRequirements
  soundness := stepSoundness lab r0 nR e1 e2 K1 nW hE SC hSA
  completeness := stepCompleteness lab r0 nR e1 e2 K1 nW hE SC

variable (dec : Fmt.RoundView → Fmt.RoundView → Bool)

/-- **The step's duty** (`ChunkVm.StepOK` for chunk 0 of `cuts1`, one step of two positions). -/
theorem step_ok (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
    (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0)
    (ht2 : e2.trits = 0) (hSC : SendTie e1 nA nW hE SC dec) :
    ∀ a o d, (step lab r0 nR e1 e2 K1 nW hE SC hSA).Spec a o d →
      StepOK (cuts1 lab r0 nR e1 e2 K1 nA dec) (0 : Fin 1) (R1 nR e1 nA nW).toR.Rel 2 1 a.k.val a.x o := by
  rintro a o d ⟨hst, h1, h2, hnz, hsc, rfl⟩ hk1 hk2 s hs
  have hk : a.k.val = 1 := by omega
  left
  refine ⟨_, rfl, ?_⟩
  rw [hs, hk]
  exact segment_of_facts hlab hr hW hp1 ht1 hE2 hp2 ht2 a.x a.h.msg1 a.h.nonce1 a.h.nx1 a.h.d1
    a.h.msg2 a.h.nonce2 a.h.nx2 a.h.d2 hst h1 h2 (hSC ⟨a.h.d1.elems, a.h.msg2⟩ () d hsc hnz)

/-- The step's guarantees: the two round channels and the send circuit's. -/
theorem step_guar (c : RawChannel (F P))
    (h : c ∈ (step lab r0 nR e1 e2 K1 nW hE SC hSA).channelsWithGuarantees) :
    c = (roundChannel nR e1 false .seeds 0 K1).toRaw ∨ c = (roundChannel nW e2 false .nothing 0 0).toRaw ∨
      c ∈ SC.channelsWithGuarantees := by
  revert h
  simp only [step, stepElaborated, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

theorem step_req (c : RawChannel (F P))
    (h : c ∈ (step lab r0 nR e1 e2 K1 nW hE SC hSA).channelsWithRequirements) :
    c ∈ SC.channelsWithRequirements := h

/-! ## The kind -/

/-- The chain's name. -/
def chainName : String := "chain:k1"

theorem round_ne (s : String) : "round:" ++ s ≠ chainName := by
  intro h
  have h2 := congrArg String.toList h
  rw [String.toList_append] at h2
  have h3 : "round:".toList = ['r', 'o', 'u', 'n', 'd', ':'] := by first | rfl | decide | simp
  have h4 : chainName.toList = ['c', 'h', 'a', 'i', 'n', ':', 'k', '1'] := by
    first | rfl | decide | simp [chainName]
  rw [h3, h4] at h2
  simp at h2

theorem stepN (hSCn : ∀ ch ∈ SC.channelsWithGuarantees ++ SC.channelsWithRequirements, ch.name ≠ chainName) :
    ∀ ch ∈ (step lab r0 nR e1 e2 K1 nW hE SC hSA).channelsWithGuarantees ++
    (step lab r0 nR e1 e2 K1 nW hE SC hSA).channelsWithRequirements, ch.name ≠ chainName := by
  intro ch h
  rcases List.mem_append.mp h with h | h
  · rcases step_guar lab r0 nR e1 e2 K1 nW hE SC hSA ch h with rfl | rfl | h'
    · exact round_ne _
    · exact round_ne _
    · exact hSCn ch (List.mem_append_left _ h')
  · exact hSCn ch (List.mem_append_right _ (step_req lab r0 nR e1 e2 K1 nW hE SC hSA ch h))

open Air.Flat.WitnessGeneration (Cell)

/-- The hint table `k1chunk`: the entry's cut cells, then the step's hint cells. -/
abbrev hintW : ℕ := ProvableType.size (K1Cells nR e1 nW) + ProvableType.size (SH nR e1 e2 nW)

def entryHint (_ : Var (Msg (K1Cells nR e1 nW)) (F P)) : K1Cells nR e1 nW (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k1chunk" (hintW nR e1 e2 nW) (.const 0) (Fin.castAdd _ j)))

def stepHint (_ : Var (Msg (K1Cells nR e1 nW)) (F P)) : SH nR e1 e2 nW (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k1chunk" (hintW nR e1 e2 nW) (.const 0) (Fin.natAdd _ j)))

variable {H : CutHashI} (G : CutDigest.Gadget H (K1Cells nR e1 nW)) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ chainName)
  {nP nO : ℕ} (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
  (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0)
  (ht2 : e2.trits = 0) (hSC : SendTie e1 nA nW hE SC dec)
  (hSCn : ∀ ch ∈ SC.channelsWithGuarantees ++ SC.channelsWithRequirements, ch.name ≠ chainName)
  (stepPad : StepIn (K1Cells nR e1 nW) (SH nR e1 e2 nW) (F P)) (entryPad : EnIn (K1Cells nR e1 nW) (F P))
  (exitPad : ExIn (K1Cells nR e1 nW) unit (F P))

theorem hsb : ∀ y, (sb1 nR e1 nA nW).enc y =
    Ledger.stateBytesCanon (CutDigest.rel (R1 nR e1 nA nW).toR.Cells) y := fun _ => rfl

theorem p4 : 1 + 2 < P := by rw [show (P : ℕ) = Code.pGold from rfl, Code.pGold_eq]; norm_num

/-- **The K1 send chunk kind**: chunk 0 of `cuts1`, one step of two positions, chain `chain:k1`,
cut digests through the gadget `G` (hash `H`, a parameter), the send decision through the send
circuit `SC` (K1-1's `Send.circuit`, a parameter until it lands; `SendTie` is its soundness). -/
def kind : Kind nP nO (R1 nR e1 nA nW).toR (cuts1 lab r0 nR e1 e2 K1 nA dec) (sb1 nR e1 nA nW)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K1Cells nR e1 nW) (R1 nR e1 nA nW).toR.Rel 2 1
    chainName :=
  ChunkVm.Std.kind (R1 nR e1 nA nW).toR G (cuts1 lab r0 nR e1 e2 K1 nA dec) (sb1 nR e1 nA nW)
    (fun _ _ => True) (fun _ _ => True) 0 (hsb nR e1 nA nW) hH (fun _ _ x => ⟨_, trivial, rfl⟩)
    (fun _ _ _ => trivial) 2 1 chainName p4 rfl (step lab r0 nR e1 e2 K1 nW hE SC hSA)
    (fun _ _ => trivial)
    (step_ok lab r0 nR e1 e2 K1 nA nW hE SC hSA dec hlab hr hW hp1 ht1 hE2 hp2 ht2 hSC)
    (stepN lab r0 nR e1 e2 K1 nW hE SC hSA hSCn) hG (stepHint nR e1 e2 nW) (entryHint nR e1 e2 nW)
    stepPad entryPad exitPad

end FlashVerify.Lane.Enc.K1Chunk
