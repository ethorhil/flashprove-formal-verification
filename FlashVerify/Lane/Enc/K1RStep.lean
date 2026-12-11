import FlashVerify.Lane.Enc.K1RSeq
import FlashVerify.Lane.Enc.K1ChunkStep

/-!
# K1-Cr: the K1 send's step circuit with its sample rows, and its chunk kind

As K1-C's step (`K1ChunkStep`), with the row cells: the step's hint has the new row cells
(`SHR`), the send circuit `SC` reads the drawn elements, the answer words **and the row cells**
(`SendInR`), and the step outputs them in the cut cells (`afterR`).

* `SendTieR`: what `SC`'s soundness must give: the decision returns rows `rs`, bound to the cells
  (`Bd`). For K1 (`K1RSend`): `Send.circuitRows` through the limb adapter, `soundRowsS`.
* `step_okR`: the row's spec gives `ChunkVm.StepOK` for the relation `RR` (`segment_of_factsR`).
* `kindR`: `ChunkVm.Std.kind` with `RR` (the start clause from `relR_total`).
-/

namespace FlashVerify.Lane.Enc.K1Chunk

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK Kind)
open Air.Flat

/-- The step's own hint cells: K1-C's, then the new row cells. -/
structure SHR (nR : ℕ) (e1 e2 : Fmt.Entry) (nW nr : ℕ) (F : Type) where
  h : SH nR e1 e2 nW F
  rows : Vector (Ext F) nr
deriving ProvableStruct

variable (lab r0 nR : ℕ) (e1 e2 : Fmt.Entry) (K1 nA nW nr : ℕ) (hE : 0 < e1.drawE)
  (SC : GeneralFormalCircuit (F P) (SendInR e1 nW nr) unit)
  (Bd : SendInR e1 nW nr (F P) → RowsK → Prop) (hBd : ∀ y r r', Bd y r → Bd y r' → r = r')

/-- **What the send circuit must give**: at cells passing its spec, with the seed's factor not 0,
the decision returns rows on the two round views the cells spell, and the rows are bound to the
cells. -/
def SendTieR (decR : Fmt.RoundView → Fmt.RoundView → Option RowsK) : Prop :=
  ∀ (x : SendInR e1 nW nr (F P)) o data, SC.Spec x o data →
    FlashVerify.E3.toE (x.sd[e1.drawE - 1]'(by omega)) ≠ 0 →
    ∃ rs, decR ⟨[], ⟨x.sd.toList.map extWordsOf, [], [], none⟩⟩
      ⟨(ansOf nA (x.an.toList.map Word.toU)).map .answer, noDrawn⟩ = some rs ∧ Bd x rs

abbrev KIR := KX (K1CellsR nR e1 nW nr) (SHR nR e1 e2 nW nr)

/-- The step's spec on values. -/
def StepSpecR (a : KIR nR e1 e2 nW nr (F P)) (o : K1CellsR nR e1 nW nr (F P)) (data : ProverData (F P)) :
    Prop :=
  a.x.c.st = 0 ∧
  RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), a.x.c.rho, a.h.h.msg1, a.h.h.nonce1, a.h.h.nx1, a.h.h.d1⟩ :
    RoundMsg nR e1 false (F P)) ∧
  RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), a.h.h.nx1, a.h.h.msg2, a.h.h.nonce2,
    a.h.h.nx2, a.h.h.d2⟩ : RoundMsg nW e2 false (F P)) ∧
  FlashVerify.E3.toE (a.h.h.d1.elems[e1.drawE - 1]'(by omega)) ≠ 0 ∧
  SC.Spec ⟨a.h.h.d1.elems, a.h.h.msg2, a.h.rows⟩ () data ∧
  o = afterR nR e1 nW nr a.h.h.nx2 a.h.h.msg1 a.h.h.d1.elems a.h.h.msg2 a.h.rows

def stepMainR (a : Var (KIR nR e1 e2 nW nr) (F P)) :
    Circuit (F P) (Var (K1CellsR nR e1 nW nr) (F P)) := do
  a.x.c.st === 0
  (roundChannel nR e1 false .seeds 0 K1).pull
    ⟨Expression.const (lab : F P), Expression.const (r0 : F P), a.x.c.rho, a.h.h.msg1, a.h.h.nonce1,
      a.h.h.nx1, a.h.h.d1⟩
  (roundChannel nW e2 false .nothing 0 0).pull
    ⟨Expression.const (lab : F P), Expression.const ((r0 + 1 : ℕ) : F P), a.h.h.nx1, a.h.h.msg2,
      a.h.h.nonce2, a.h.h.nx2, a.h.h.d2⟩
  Transcript.Draws.NonZero (a.h.h.d1.elems[e1.drawE - 1]'(by omega))
  let _ ← SC ⟨a.h.h.d1.elems, a.h.h.msg2, a.h.rows⟩
  return ⟨⟨2, a.h.h.nx2, a.h.h.msg1, a.h.h.d1.elems, a.h.h.msg2⟩, a.h.rows⟩

set_option maxHeartbeats 4000000 in
instance stepElaboratedR : ElaboratedCircuit (F P) (KIR nR e1 e2 nW nr) (K1CellsR nR e1 nW nr)
    (stepMainR lab r0 nR e1 e2 K1 nW nr hE SC) := by
  elaborate_circuit

set_option maxHeartbeats 8000000 in
theorem stepSoundnessR (hSA : ∀ x d, SC.Assumptions x d) :
    GeneralFormalCircuit.Soundness (Input := KIR nR e1 e2 nW nr)
    (Output := K1CellsR nR e1 nW nr) (F P) (stepMainR lab r0 nR e1 e2 K1 nW nr hE SC) (fun _ _ => True)
    (fun a o d => StepSpecR lab r0 nR e1 e2 K1 nW nr hE SC a o d) := by
  circuit_proof_start [stepMainR, roundChannel, Transcript.Draws.NonZero]
  obtain ⟨hst, h1, h2, hnz, hsc⟩ := h_holds
  have he : eval env input_var_h_h_d1_elems = input_h_h_d1_elems := by tauto
  have hm : eval env input_var_h_h_msg2 = input_h_h_msg2 := by tauto
  have hrw : eval env input_var_h_rows = input_h_rows := by tauto
  refine ⟨?_, Or.inr (hSA _ _)⟩
  unfold StepSpecR
  refine ⟨hst, h1, h2, ?_, ?_, ?_⟩
  · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector] at hnz
    rw [he] at hnz
    exact hnz
  · have := hsc (hSA _ _)
    simpa [circuit_norm, explicit_provable_type, he, hm, hrw] using this
  · simp only [afterR, after, circuit_norm, explicit_provable_type]

/-- The honest prover's step. -/
def StepHonestR (a : KIR nR e1 e2 nW nr (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) :
    Prop :=
  a.x.c.st = 0 ∧
  RoundOK .seeds 0 K1 (⟨(lab : F P), (r0 : F P), a.x.c.rho, a.h.h.msg1, a.h.h.nonce1, a.h.h.nx1, a.h.h.d1⟩ :
    RoundMsg nR e1 false (F P)) ∧
  RoundOK .nothing 0 0 (⟨(lab : F P), ((r0 + 1 : ℕ) : F P), a.h.h.nx1, a.h.h.msg2, a.h.h.nonce2,
    a.h.h.nx2, a.h.h.d2⟩ : RoundMsg nW e2 false (F P)) ∧
  FlashVerify.E3.toE (a.h.h.d1.elems[e1.drawE - 1]'(by omega)) ≠ 0 ∧
  SC.ProverAssumptions ⟨a.h.h.d1.elems, a.h.h.msg2, a.h.rows⟩ data hint

set_option maxHeartbeats 8000000 in
theorem stepCompletenessR : GeneralFormalCircuit.Completeness (Input := KIR nR e1 e2 nW nr)
    (Output := K1CellsR nR e1 nW nr) (F P) (stepMainR lab r0 nR e1 e2 K1 nW nr hE SC)
    (fun a d h => StepHonestR lab r0 nR e1 e2 K1 nW nr hE SC a d h) (fun _ _ _ => True) := by
  circuit_proof_start [stepMainR, roundChannel, Transcript.Draws.NonZero]
  obtain ⟨h0, h1, h2, h3, h4⟩ := h_assumptions
  have he : eval env.toEnvironment input_var_h_h_d1_elems = input_h_h_d1_elems := by tauto
  have hm : eval env.toEnvironment input_var_h_h_msg2 = input_h_h_msg2 := by tauto
  have hrw : eval env.toEnvironment input_var_h_rows = input_h_rows := by tauto
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
    rw [he]
    exact h3
  · simpa [circuit_norm, explicit_provable_type, he, hm, hrw] using h4

variable (hSA : ∀ x d, SC.Assumptions x d)

set_option maxHeartbeats 4000000 in
/-- **The K1 send step with its rows** as a general circuit. -/
def stepR : GeneralFormalCircuit (F P) (KIR nR e1 e2 nW nr) (K1CellsR nR e1 nW nr) where
  main := stepMainR lab r0 nR e1 e2 K1 nW nr hE SC
  elaborated := stepElaboratedR lab r0 nR e1 e2 K1 nW nr hE SC
  Spec a o d := StepSpecR lab r0 nR e1 e2 K1 nW nr hE SC a o d
  ProverAssumptions a d h := StepHonestR lab r0 nR e1 e2 K1 nW nr hE SC a d h
  channelsWithRequirements := SC.channelsWithRequirements
  soundness := stepSoundnessR lab r0 nR e1 e2 K1 nW nr hE SC hSA
  completeness := stepCompletenessR lab r0 nR e1 e2 K1 nW nr hE SC

variable (decR : Fmt.RoundView → Fmt.RoundView → Option RowsK)

/-- **The step's duty** for the relation `RR` (one step of two positions). -/
theorem step_okR (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
    (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0)
    (ht2 : e2.trits = 0) (hSC : SendTieR e1 nA nW nr hE SC Bd decR) :
    ∀ a o d, (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA).Spec a o d →
      StepOK (cuts1R lab r0 nR e1 e2 K1 nA decR) (0 : Fin 1) (RR nR e1 nA nW nr Bd hBd).Rel 2 1
        a.k.val a.x o := by
  rintro a o d ⟨hst, h1, h2, hnz, hsc, rfl⟩ hk1 hk2 s hs
  obtain ⟨rs, hdec, hbd⟩ := hSC _ () d hsc hnz
  have hk : a.k.val = 1 := by omega
  left
  refine ⟨(absP nR e1 nA nW (after nR e1 nW a.h.h.nx2 a.h.h.msg1 a.h.h.d1.elems a.h.h.msg2), rs),
    ⟨rfl, fun _ => hbd, fun h => absurd ⟨rs, hbd⟩ h⟩, ?_⟩
  have hs1 : s = (absP nR e1 nA nW a.x.c, s.2) := Prod.ext hs.1 rfl
  rw [hs1, hk]
  exact segment_of_factsR hlab hr hW hp1 ht1 hE2 hp2 ht2 a.x.c s.2 a.h.h.msg1 a.h.h.nonce1 a.h.h.nx1
    a.h.h.d1 a.h.h.msg2 a.h.h.nonce2 a.h.h.nx2 a.h.h.d2 rs hst h1 h2 hdec

theorem step_guarR (c : RawChannel (F P))
    (h : c ∈ (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA).channelsWithGuarantees) :
    c = (roundChannel nR e1 false .seeds 0 K1).toRaw ∨ c = (roundChannel nW e2 false .nothing 0 0).toRaw ∨
      c ∈ SC.channelsWithGuarantees := by
  revert h
  simp only [stepR, stepElaboratedR, circuit_norm]
  intro h
  try dsimp only [FormalCircuitBase.channelsWithGuarantees] at h
  try unfold ElaboratedCircuit.channelsWithGuarantees at h
  try dsimp only at h
  try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append, List.nil_append,
    List.append_nil] at h
  aesop

theorem step_reqR (c : RawChannel (F P))
    (h : c ∈ (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA).channelsWithRequirements) :
    c ∈ SC.channelsWithRequirements := h

theorem stepNR (hSCn : ∀ ch ∈ SC.channelsWithGuarantees ++ SC.channelsWithRequirements, ch.name ≠ chainName) :
    ∀ ch ∈ (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA).channelsWithGuarantees ++
    (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA).channelsWithRequirements, ch.name ≠ chainName := by
  intro ch h
  rcases List.mem_append.mp h with h | h
  · rcases step_guarR lab r0 nR e1 e2 K1 nW nr hE SC hSA ch h with rfl | rfl | h'
    · exact round_ne _
    · exact round_ne _
    · exact hSCn ch (List.mem_append_left _ h')
  · exact hSCn ch (List.mem_append_right _ (step_reqR lab r0 nR e1 e2 K1 nW nr hE SC hSA ch h))

open Air.Flat.WitnessGeneration (Cell)

/-- The hint table `k1chunk`: the entry's cut cells, then the step's hint cells. -/
abbrev hintWR : ℕ := ProvableType.size (K1CellsR nR e1 nW nr) + ProvableType.size (SHR nR e1 e2 nW nr)

def entryHintR (_ : Var (Msg (K1CellsR nR e1 nW nr)) (F P)) : K1CellsR nR e1 nW nr (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k1chunk" (hintWR nR e1 e2 nW nr) (.const 0) (Fin.castAdd _ j)))

def stepHintR (_ : Var (Msg (K1CellsR nR e1 nW nr)) (F P)) : SHR nR e1 e2 nW nr (Cell (F P)) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    .witness (.hintGet "k1chunk" (hintWR nR e1 e2 nW nr) (.const 0) (Fin.natAdd _ j)))

variable {H : CutHashI} (G : CutDigest.Gadget H (K1CellsR nR e1 nW nr)) (hH : H.hash = stateHash)
  (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ chainName)
  {nP nO : ℕ} (hlab : lab < 2 ^ 48) (hr : r0 + 1 < 2 ^ 48) (hW : nW = 3 * nA)
  (hp1 : e1.poss = 0) (ht1 : e1.trits = 0) (hE2 : e2.drawE = 0) (hp2 : e2.poss = 0)
  (ht2 : e2.trits = 0) (hSC : SendTieR e1 nA nW nr hE SC Bd decR)
  (hSCn : ∀ ch ∈ SC.channelsWithGuarantees ++ SC.channelsWithRequirements, ch.name ≠ chainName)
  (stepPad : StepIn (K1CellsR nR e1 nW nr) (SHR nR e1 e2 nW nr) (F P))
  (entryPad : EnIn (K1CellsR nR e1 nW nr) (F P)) (exitPad : ExIn (K1CellsR nR e1 nW nr) unit (F P))

theorem hsbR : ∀ y, (sb1R nR e1 nW nr).enc y =
    Ledger.stateBytesCanon (CutDigest.rel (RR nR e1 nA nW nr Bd hBd).Cells) y := fun _ => rfl

/-- **The K1 send chunk kind with its rows**: chunk 0 of `cuts1R`, relation `RR` (rows bound by
`Bd`), cut digests through `G` (hash `H`, a parameter), the send through `SC` (`SendTieR`). -/
def kindR : Kind nP nO (RR nR e1 nA nW nr Bd hBd) (cuts1R lab r0 nR e1 e2 K1 nA decR) (sb1R nR e1 nW nr)
    (fun _ _ => True) (fun _ _ => True) (0 : Fin 1) (K1CellsR nR e1 nW nr)
    (RR nR e1 nA nW nr Bd hBd).Rel 2 1 chainName :=
  ChunkVm.Std.kind (RR nR e1 nA nW nr Bd hBd) G (cuts1R lab r0 nR e1 e2 K1 nA decR) (sb1R nR e1 nW nr)
    (fun _ _ => True) (fun _ _ => True) 0 (hsbR nR e1 nA nW nr Bd hBd) hH
    (fun _ _ x => let ⟨s, hs⟩ := relR_total nR e1 nA nW nr Bd x; ⟨s, trivial, hs⟩)
    (fun _ _ _ => trivial) 2 1 chainName p4 rfl (stepR lab r0 nR e1 e2 K1 nW nr hE SC hSA)
    (fun _ _ => trivial)
    (step_okR lab r0 nR e1 e2 K1 nA nW nr hE SC Bd hBd hSA decR hlab hr hW hp1 ht1 hE2 hp2 ht2 hSC)
    (stepNR lab r0 nR e1 e2 K1 nW nr hE SC hSA hSCn) hG (stepHintR nR e1 e2 nW nr)
    (entryHintR nR e1 e2 nW nr) stepPad entryPad exitPad

end FlashVerify.Lane.Enc.K1Chunk
