import FlashVerify.Pilot.ChunkVmStd
import FlashVerify.Pilot.CutDigest
import FlashVerify.Contract.LaneBnd

/-!
# The front chunk as a one-row VM performing ONE step (Front run stack (3), rulings 140, 235)

The re-target of `Pilot/FrontVm.lean` (lane/front44; zero steps, spec `front_chunkSpec` on
`Front/RunState.lean` v1, which stays OUT, R4) to a chunk whose spec is **any** predicate
`Spec : ChunkPub → Prop` of its public input, reached through a bridge `hpv`. At the run frame the
spec is `JoinB.FrontSpec (qB D) Fs 1` and the bridge is `Front/FrontQ.lean`'s `frontSpec_of_step`
(`toFrontE` below builds the `FrontE`).

* `FrontMsg Z`: `(k, d, d', z)`. `k = 0` is the begin message (pushed by the verifier, carrying
  `digIn`), `k = 1` the front message.
* `Guar`: a begin message has no guarantee. A front message has a witness `w` whose OUTPUT cells
  `x₁ w` are behind `d'` (`digestOf d' = stateHash (sb.enc (x₁ w))`) and `OkZ z w`.
* `frontRow`: pull the begin message `(0, dIn, 0, 0)`, hash the output cells `lay w` with the
  cut-digest gadget `G`, run the check circuit `chk` on `(z, w)`, push `(1, dIn, d', z)`.
* `verifier`: push `(0, digIn, 0, 0)`, pull `(1, digIn, digOut, pv c)`; its spec is `Spec c`, from
  `hpv`: `OkZ (pv c) w` and the output digest of `x₁ w` give `Spec c`.

**What the lane supplies, by layer.** At the circuit layer: `chk` (its spec gives `OkZ`), `G`, `lay`
(`hlay`). At the transfer layer: `hpv` (`OkZ` of the view and the digest of the output cells give
`Spec`). `digIn` is not constrained: the front chunk starts the digest chain (`FrontSpec` reads only
`pub` and `digOut`). At the assembly layer: `toFrontE`'s `hens` (an ensemble at every balance whose
verifier is `vm.verifier`; the chips around it), as for every lane's `SoundVmEnsemble`.
-/

set_option autoImplicit false

namespace FlashVerify.Pilot.FrontQVm

open FlashVerify.Contract
open FlashVerify.Pilot.ChunkVm (zeroD eval_zeroD zeroC name_ok)

/-- A chain message: a tag (`0` begin, `1` front), two digests, the public view cells. -/
structure FrontMsg (Z : TypeMap) (F : Type) where
  k : F
  d : Digest32 F
  d' : Digest32 F
  z : Z F
deriving ProvableStruct

/-- The front row's input: enable bit, the witness cells, the public view cells, the input digest
(free; copied from the begin message). -/
structure FrontIn (FC Z : TypeMap) (F : Type) where
  en : F
  w : FC F
  z : Z F
  dIn : Digest32 F
deriving ProvableStruct

/-- The check circuit's input: the view cells and the witness cells. -/
structure ChkIn (Z FC : TypeMap) (F : Type) where
  z : Z F
  w : FC F
deriving ProvableStruct

/-- A digest gadget's spec is the cut digest of the cells' bytes. -/
theorem digest_eq {M : TypeMap} [ProvableType M] {H : CutHashI} (G : FlashVerify.Pilot.CutDigest.Gadget H M)
    {L : ℕ} (sb : StateBytes M L)
    (hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (FlashVerify.Pilot.CutDigest.rel M) y)
    (hH : H.hash = stateHash) (x : M (F P)) (d : Digest32 (F P)) (data : ProverData (F P))
    (h : G.circuit.Spec x d data) : digestOf d = stateHash (sb.enc x) := by
  rw [G.sound _ _ _ h, hsb, Contract.Ledger.BlobFor.handle, hH]
  rfl

/-! ## The channel -/

section Channel

variable {M : TypeMap} [ProvableType M] {L : ℕ} (sb : StateBytes M L) {FC Z : TypeMap}
  [ProvableType FC] [ProvableType Z] (x₁ : FC (F P) → M (F P)) (OkZ : Z (F P) → FC (F P) → Prop)
  (name : String)

/-- **The message guarantee**: a begin message (`k = 0`) has none; any other message has a witness
`w` whose output cells are behind `d'`, with `OkZ z w`. -/
def Guar (m : FrontMsg Z (F P)) : Prop :=
  m.k = 0 ∨ ∃ w : FC (F P), digestOf m.d' = stateHash (sb.enc (x₁ w)) ∧ OkZ m.z w

/-- **The front channel** (`name` unique in the ensemble). -/
def frontChannel : Channel (F P) (FrontMsg Z) where
  name := name
  Guarantees m _ := Guar sb x₁ OkZ m

theorem guar_begin (d d' : Digest32 (F P)) (z : Z (F P)) : Guar sb x₁ OkZ ⟨0, d, d', z⟩ :=
  Or.inl rfl

theorem guar_push (w : FC (F P)) (dIn d : Digest32 (F P)) (z : Z (F P))
    (hd : digestOf d = stateHash (sb.enc (x₁ w))) (hz : OkZ z w) :
    Guar sb x₁ OkZ ⟨1, dIn, d, z⟩ :=
  Or.inr ⟨w, hd, hz⟩

theorem guar_pulled {m : FrontMsg Z (F P)} (hk : m.k ≠ 0) (h : Guar sb x₁ OkZ m) :
    ∃ w : FC (F P), digestOf m.d' = stateHash (sb.enc (x₁ w)) ∧ OkZ m.z w :=
  h.resolve_left hk

end Channel

/-! ## The front row -/

section Row

open Air.Flat

variable {M : TypeMap} [ProvableType M] {L : ℕ} (sb : StateBytes M L) {FC Z : TypeMap}
  [ProvableType FC] [ProvableType Z] (x₁ : FC (F P) → M (F P)) (OkZ : Z (F P) → FC (F P) → Prop)
  (name : String) {H : CutHashI} (G : FlashVerify.Pilot.CutDigest.Gadget H M)
  (lay : Var FC (F P) → Var M (F P)) (chk : GeneralFormalCircuit (F P) (ChkIn Z FC) unit)

/-- **The front row**: pull `(0, dIn, 0, 0)`, hash the output cells, check `(z, w)`, push
`(1, dIn, d', z)`. Padding rows have `en = 0`. -/
def frontMain (r : Var (FrontIn FC Z) (F P)) : Circuit (F P) Unit := do
  assertZero (r.en * (r.en - 1))
  (frontChannel sb x₁ OkZ name).pullIf r.en ⟨0, r.dIn, zeroD, zeroC⟩
  let d ← G.circuit (lay r.w)
  let _u ← chk ⟨r.z, r.w⟩
  (frontChannel sb x₁ OkZ name).pushIf r.en ⟨1, r.dIn, d, r.z⟩

instance frontElaborated : ElaboratedCircuit (F P) (FrontIn FC Z) unit
    (frontMain sb x₁ OkZ name G lay chk) := by
  elaborate_circuit

theorem frontSoundness
    (hGS : ∀ x d data, G.circuit.Spec x d data → digestOf d = stateHash (sb.enc x))
    (hlay : ∀ (env : Environment (F P)) (v : Var FC (F P)), eval env (lay v) = x₁ (eval env v))
    (hchkA : ∀ a d, chk.Assumptions a d) (hchkS : ∀ a o d, chk.Spec a o d → OkZ a.z a.w) :
    GeneralFormalCircuit.Soundness (Input := FrontIn FC Z) (Output := unit) (F P)
      (frontMain sb x₁ OkZ name G lay chk) (fun _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [frontMain, frontChannel]
  obtain ⟨hb, hg, hGsp, hck⟩ := h_holds
  have hen : input_en = 0 ∨ input_en = 1 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  refine ⟨hen, Or.inr (G.assume _ _), Or.inr (hchkA _ _), fun hne => ?_⟩
  have hG := hGsp (G.assume _ _)
  have hC : OkZ input_z input_w := hchkS _ _ _ (hck (hchkA _ _))
  have hd := hGS _ _ _ hG
  rw [hlay, h_input.2.1] at hd
  exact guar_push sb x₁ OkZ _ _ _ _ hd hC

/-- What an honest front row needs: `en` boolean, the gadget's and the check's prover assumptions. -/
def FrontHonest (r : FrontIn FC Z (F P)) (data : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  (r.en = 0 ∨ r.en = 1) ∧ G.circuit.ProverAssumptions (x₁ r.w) data hint ∧
    chk.ProverAssumptions ⟨r.z, r.w⟩ data hint

theorem frontCompleteness
    (hlay : ∀ (env : Environment (F P)) (v : Var FC (F P)), eval env (lay v) = x₁ (eval env v)) :
    GeneralFormalCircuit.Completeness (Input := FrontIn FC Z) (Output := unit) (F P)
      (frontMain sb x₁ OkZ name G lay chk) (FrontHonest x₁ G chk) (fun _ _ _ => True) := by
  circuit_proof_start [frontMain, frontChannel, FrontHonest]
  obtain ⟨hen, hpaG, hpaC⟩ := h_assumptions
  have hpaG' : G.circuit.ProverAssumptions (eval env.toEnvironment (lay input_var_w)) env.data
      env.hint := by
    rw [hlay, h_input.2.1]
    exact hpaG
  rcases hen with h0 | h1
  · subst h0
    simp [hpaG', hpaC]
  · subst h1
    refine ⟨by ring, fun _ => ?_, hpaG', hpaC⟩
    exact Or.inl rfl

/-- **The front row** as a VM table circuit (`hnG`, `hnC`: the gadget and the check use no channel
named `name`). -/
def frontRow
    (hGS : ∀ x d data, G.circuit.Spec x d data → digestOf d = stateHash (sb.enc x))
    (hlay : ∀ (env : Environment (F P)) (v : Var FC (F P)), eval env (lay v) = x₁ (eval env v))
    (hchkA : ∀ a d, chk.Assumptions a d) (hchkS : ∀ a o d, chk.Spec a o d → OkZ a.z a.w)
    (hnG : ∀ off a, ∀ ia ∈ FlatOperation.interactions (G.circuit.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name)
    (hnC : ∀ off a, ∀ ia ∈ FlatOperation.interactions (chk.toSubcircuit off a).ops.toFlat,
      ia.channel.name ≠ name) :
    GeneralFormalCircuit (F P) (FrontIn FC Z) unit where
  name := name ++ ":frontQ"
  main := frontMain sb x₁ OkZ name G lay chk
  elaborated := frontElaborated sb x₁ OkZ name G lay chk
  exposedChannels r i₀ :=
    expose (frontChannel sb x₁ OkZ name)
      [pulledIf r.en ⟨0, r.dIn, zeroD, zeroC⟩,
        pushedIf r.en ⟨1, r.dIn, G.circuit.output (lay r.w) i₀, r.z⟩]
  exposedChannels_eq r i₀ := by
    simp only [circuit_norm, frontMain, frontChannel]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hnG _ _ ia h (by rw [he]; rfl)]
    rw [List.filter_eq_nil_iff.mpr fun ia h => by
      simp only [decide_eq_true_eq]
      intro he
      exact hnC _ _ ia h (by rw [he]; rfl)]
    rfl
  Spec _ _ _ := True
  ProverAssumptions := FrontHonest x₁ G chk
  channelsWithRequirements := (frontChannel sb x₁ OkZ name).toRaw ::
    (G.circuit.channelsWithRequirements ++ chk.channelsWithRequirements)
  requirementsChannelsLawful r i₀ := by
    simp only [circuit_norm, frontMain, frontChannel]
    try simp [List.subset_def]
  soundness := frontSoundness sb x₁ OkZ name G lay chk hGS hlay hchkA hchkS
  completeness := frontCompleteness sb x₁ OkZ name G lay chk hlay

open Air.Flat.WitnessGeneration (Cell)

/-- **The front component**: one row per begin message (`k = 0`). -/
def frontComp (row : GeneralFormalCircuit (F P) (FrontIn FC Z) unit) (hrow : ∀ a d, row.Assumptions a d)
    (wHint : Var (FrontMsg Z) (F P) → FC (Cell (F P)))
    (zHint : Var (FrontMsg Z) (F P) → Z (Cell (F P)))
    (dHint : Var (FrontMsg Z) (F P) → Digest32 (Cell (F P))) (pad : FrontIn FC Z (F P)) :
    Component (F P) where
  circuit := row
  generation := .demand {
    trigger := .push
    channel := frontChannel sb x₁ OkZ name
    guard m := m.k =? 0
    input m := pure ⟨1, wHint m, zHint m, dHint m⟩
    padding := pad
  }
  circuit_assumptions_of_assumptions _ a d _ _ _ := hrow a d

end Row

/-! ## The verifier -/

section Verifier

open Air.Flat

variable {nP nO : ℕ} {M : TypeMap} [ProvableType M] {L : ℕ} (sb : StateBytes M L) {FC Z : TypeMap}
  [ProvableType FC] [ProvableType Z] (x₁ : FC (F P) → M (F P)) (OkZ : Z (F P) → FC (F P) → Prop)
  (name : String) (Spec : ChunkPub nP nO (F P) → Prop)
  (pv : Var (ChunkPub nP nO) (F P) → Var Z (F P))

theorem verifier_aux
    (hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (w : FC (F P)),
      OkZ (eval env (pv c)) w →
      digestOf (eval env c : ChunkPub nP nO (F P)).digOut = stateHash (sb.enc (x₁ w)) →
      Spec (eval env c))
    (data : ProverData (F P)) (c : Var (ChunkPub nP nO) (F P))
    (hc : (eval data.publicEnvironment c : ChunkPub nP nO (F P)) = data.getPublicInput (ChunkPub nP nO))
    (D' : Digest32 (F P)) (hD' : D' = (data.getPublicInput (ChunkPub nP nO)).digOut)
    (w : FC (F P)) (hd : digestOf D' = stateHash (sb.enc (x₁ w)))
    (hz : OkZ (eval data.publicEnvironment (pv c)) w) :
    Spec (data.getPublicInput (ChunkPub nP nO)) := by
  subst hD'
  have := hpv data.publicEnvironment c w hz (by rw [hc]; exact hd)
  rw [hc] at this
  exact this

/-- **The front chunk's verifier**: push `(0, digIn, 0, 0)`, pull `(1, digIn, digOut, pv c)`. -/
def verifier
    (hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (w : FC (F P)),
      OkZ (eval env (pv c)) w →
      digestOf (eval env c : ChunkPub nP nO (F P)).digOut = stateHash (sb.enc (x₁ w)) →
      Spec (eval env c)) :
    Verifier.Program (F P) (ChunkPub nP nO) where
  main c := do
    Verifier.pull (frontChannel sb x₁ OkZ name) ⟨1, c.digIn, c.digOut, pv c⟩
    Verifier.push (frontChannel sb x₁ OkZ name) ⟨0, c.digIn, zeroD, zeroC⟩
  Spec c _ := Spec c
  soundness data h := by
    simp only [circuit_norm, frontChannel] at h
    obtain ⟨w, hd, hz⟩ := guar_pulled sb x₁ OkZ (by simp [circuit_norm]) h
    rw [← ProverData.getPublicInput_eq_eval]
    exact verifier_aux sb x₁ OkZ Spec pv hpv data _
      (by rw [ProverData.getPublicInput_eq_eval]; simp only [circuit_norm]) _
      (by rw [ProverData.getPublicInput_eq_eval]; simp only [circuit_norm]) w hd hz

end Verifier

/-! ## A front kind -/

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

/-- **A one-step front kind**: the output cells `x₁` of the witness and their layout circuit `lay`
(`hlay`), a cut-digest gadget `G` (`hsb`, `hH`), the check circuit `chk` (`chkS` gives `OkZ`), the
public view `pv` and the bridge `hpv` to `Spec`, hints and the padding row. -/
structure Kind (nP nO : ℕ) {M : TypeMap} [ProvableType M] {L : ℕ} (sb : StateBytes M L)
    (FC Z : TypeMap) [ProvableType FC] [ProvableType Z] (x₁ : FC (F P) → M (F P))
    (OkZ : Z (F P) → FC (F P) → Prop) (Spec : ChunkPub nP nO (F P) → Prop) (name : String) where
  Hash : CutHashI
  G : FlashVerify.Pilot.CutDigest.Gadget Hash M
  hsb : ∀ y, sb.enc y = Contract.Ledger.stateBytesCanon (FlashVerify.Pilot.CutDigest.rel M) y
  hH : Hash.hash = stateHash
  lay : Var FC (F P) → Var M (F P)
  hlay : ∀ (env : Environment (F P)) (v : Var FC (F P)), eval env (lay v) = x₁ (eval env v)
  chk : GeneralFormalCircuit (F P) (ChkIn Z FC) unit
  chkA : ∀ a d, chk.Assumptions a d
  chkS : ∀ a o d, chk.Spec a o d → OkZ a.z a.w
  GN : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements, ch.name ≠ name
  chkN : ∀ ch ∈ chk.channelsWithGuarantees ++ chk.channelsWithRequirements, ch.name ≠ name
  pv : Var (ChunkPub nP nO) (F P) → Var Z (F P)
  hpv : ∀ (env : Environment (F P)) (c : Var (ChunkPub nP nO) (F P)) (w : FC (F P)),
    OkZ (eval env (pv c)) w →
    digestOf (eval env c : ChunkPub nP nO (F P)).digOut = stateHash (sb.enc (x₁ w)) →
    Spec (eval env c)
  wHint : Var (FrontMsg Z) (F P) → FC (Cell (F P))
  zHint : Var (FrontMsg Z) (F P) → Z (Cell (F P))
  dHint : Var (FrontMsg Z) (F P) → Digest32 (Cell (F P))
  pad : FrontIn FC Z (F P)

namespace Kind

variable {nP nO : ℕ} {M : TypeMap} [ProvableType M] {L : ℕ} {sb : StateBytes M L} {FC Z : TypeMap}
  [ProvableType FC] [ProvableType Z] {x₁ : FC (F P) → M (F P)} {OkZ : Z (F P) → FC (F P) → Prop}
  {Spec : ChunkPub nP nO (F P) → Prop} {name : String}
  (K : Kind nP nO sb FC Z x₁ OkZ Spec name)

/-- The front row of the kind. -/
def row : GeneralFormalCircuit (F P) (FrontIn FC Z) unit :=
  frontRow sb x₁ OkZ name K.G K.lay K.chk
    (fun x d data h => digest_eq K.G sb K.hsb K.hH x d data h) K.hlay K.chkA K.chkS
    (name_ok K.G.circuit name K.GN) (name_ok K.chk name K.chkN)

/-- The front component of the kind. -/
def frontC : Component (F P) :=
  frontComp sb x₁ OkZ name K.row (fun _ _ => trivial) K.wHint K.zHint K.dHint K.pad

/-- **The kind's VM**: the front channel, the one table, the verifier. -/
def vm : VmTables (F P) (ChunkPub nP nO) where
  channel := frontChannel sb x₁ OkZ name
  tables := [K.frontC]
  unique_names := by
    simp [frontC, frontComp, row, frontRow]
  verifier := verifier sb x₁ OkZ name Spec K.pv K.hpv
  tables_channel := by
    simp [circuit_norm, frontC, frontComp, row, frontRow, frontMain, sub_eq_zero] <;>
    first
    | exact fun _ h _ _ _ => h
    | exact fun _ h => h
    | tauto
  verifier_channel := by
    simp [circuit_norm, verifier]
  verifier_requirements data := by
    first
    | (simp only [circuit_norm, verifier, frontChannel]
       exact guar_begin sb x₁ OkZ _ _ _)
    | simp [circuit_norm, verifier, frontChannel, Guar]

/-- **Soundness of the front ensemble**: `Spec` at every balance check. -/
theorem soundness {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True) Spec :=
  (ens.toFormal (fun _ _ => True) Spec
    (fun _ _ _ => hA) (fun witness _ hs => by
      simp only [Ensemble.VerifierSpec, witness.data_getPublicInput] at hs
      rw [show ens.ensemble.verifier = K.vm.verifier from hv] at hs
      exact hs)).soundness

end Kind

/-! ## The `FrontE` of a kind whose spec is `FrontSpec` -/

section FrontE

open FlashVerify.Contract.JoinB (BFrame Facts FrontSpec FrontE)

variable {nP nO : ℕ} {Q : SeqSpec} {M : TypeMap} [ProvableType M] {L : ℕ} {sb : StateBytes M L}
  {FC Z : TypeMap} [ProvableType FC] [ProvableType Z] {x₁ : FC (F P) → M (F P)}
  {OkZ : Z (F P) → FC (F P) → Prop} {name : String}

/-- **The assembly obligation** (named, the layer is assembly): at every balance, a sound VM ensemble
equal to `ens`, with the kind's verifier and its tables' assumptions discharged. -/
def Assembled {Spec : ChunkPub nP nO (F P) → Prop} (K : Kind nP nO sb FC Z x₁ OkZ Spec name)
    (ens : Ensemble (F P) (ChunkPub nP nO)) : Prop :=
  ∀ balance : Balance (F P), ∃ sv : SoundVmEnsemble (F P) (ChunkPub nP nO) balance,
    sv.ensemble = ens ∧ sv.verifier = K.vm.verifier ∧
      ∀ component ∈ sv.tables, ∀ input data, component.Assumptions input data

/-- **The front chunk of the join** from a one-step kind whose spec is `FrontSpec B Fs k₀`. -/
def toFrontE {B : BFrame nP nO Q} {Fs : Facts Q} {k₀ : ℕ}
    (K : Kind nP nO sb FC Z x₁ OkZ (FrontSpec B Fs k₀) name)
    (ens : Ensemble (F P) (ChunkPub nP nO)) (hens : Assembled K ens) : FrontE B Fs k₀ where
  ens := ens
  prod balance := by
    obtain ⟨sv, rfl, hv, hA⟩ := hens balance
    exact K.soundness sv hv hA

end FrontE

end FlashVerify.Pilot.FrontQVm
