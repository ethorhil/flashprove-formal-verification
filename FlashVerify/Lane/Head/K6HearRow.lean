import FlashVerify.Lane.Head.K6Hear
import FlashVerify.Lane.Head.K6Pre

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-D: K6's step row, with its `decides` duty discharged

`K6Pre.K6RowP` is K6's step row as a gadget with two duties, `reads` and `decides` (at records with
the entry precondition, `FromK3Lay6`). This file builds it (`row`) from

* a rounds gadget `RG : K11Chunk.Rounds lab ds` at K6's declared rounds (RC-1 stage 2b's
  `RoundReader`s threaded on the carry: the `reads` duty; the same named structure as K11-C's);
* K6's decision row `K6Hear.hearC` (its spec gives `decides`: `K6Hear.hear_sound`), from the named
  premises `TapeLink6`, `RecOpen6`, `Lay6`.

So `K6Pre.chunkSoundP` holds with the decision built (`chunkSoundR_hear`).
-/

namespace FlashVerify.Lane.Head.K6Hear

open FlashVerify.E3 (Ext toE)
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (KX StepIn EnIn ExIn Msg StepOK)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds RdIn SH)
open FlashVerify.Lane.Head.K6Chunk (K6Cells K6Decided rel6 readSeq sb6)
open FlashVerify.Lane.Head.K6Pre (K6RowP kindP chunkSoundP FwdPre pre6)
open VerifiableInference.Desc (noDigest)
open VerifiableInference.Desc.Kinds.Head (kindWithJoin)

section Row

variable {S Cl : Type} {H : CutHashI} {RF : K6Chunk.RecH6 S} {lab : ℕ}
  {look : VerifiableInference.Desc.K3.Seat S Cl} {L : VerifiableInference.Desc.Kinds.Head.Seat S}
  {link piece : ℕ} {p : VerifiableInference.Desc.Kinds.Head.Par}

/-- **K6's decision gadget** (as K11-C's `Merge`): a circuit on the record handle, the rounds
gadget's cells and its own, whose spec gives K6's decision at the views and the new record's handle,
at records with `Pre` (what the incoming cut provides). `dec` is the one built here (`hearC`,
`hear_sound`, `Pre = FromK3Lay6`). -/
structure Dec6 (H : CutHashI) (RF : K6Chunk.RecH6 S) (L : VerifiableInference.Desc.Kinds.Head.Seat S)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (Pre : S → Prop) {ds : List Fmt.DeclaredRound}
    (RG : Rounds lab ds) where
  Hm : TypeMap
  [iHm : ProvableType Hm]
  circuit : GeneralFormalCircuit (F P) (MIn6 RG.Hr Hm) Digest32
  assume : ∀ i d, circuit.Assumptions i d
  sound : ∀ i o d, circuit.Spec i o d → ∀ s : S, digestOf i.recH = RF.hdl (s) → Pre s →
    (∃ s', K6Decided L p s ((RG.viewsOf i.rd).map noDigest) s' ∧ digestOf o = RF.hdl (s')) ∨
      H.Collision

attribute [instance] Dec6.iHm

/-- **The decision gadget built**: `hearC` with `hear_sound`. -/
def dec {lt lPd nsP : ℕ} [NeZero lt] {ds : List Fmt.DeclaredRound} {RG : Rounds lab ds}
    (TL : TapeLink6 p lt lPd RG) (RC : RecOpen6 H RF p L lt) (LY : Lay6 H RF p L lt lPd RG)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd) :
    Dec6 H RF L p (FromK3Lay6 p L lt lPd nsP) RG where
  Hm := HmT TL RC LY
  circuit := hearC TL RC LY
  assume := fun _ _ => trivial
  sound := fun i o d h s hs hlay => hear_sound TL RC LY hlt hlPd i o d h s hs hlay

variable {Pre : S → Prop} (RG : Rounds lab (kindWithJoin look L link piece p).rounds)
  (DG : Dec6 H RF L p Pre RG)

/-- **K6's step row's circuit**: the rounds on the carry cells, the decision on the record handle;
the (no) roots are copied. -/
def stepMain (a : Var (KX K6Cells (SH RG.Hr DG.Hm)) (F P)) : Circuit (F P) (Var K6Cells (F P)) := do
  let c ← RG.circuit ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩
  let dg ← DG.circuit ⟨a.x.core.coreH, a.h.rd, a.h.m⟩
  return ⟨⟨dg⟩, a.x.rest, ⟨c.r, c.rho, a.x.carry.nRoots, a.x.carry.roots⟩⟩

instance stepElaborated : ElaboratedCircuit (F P) (KX K6Cells (SH RG.Hr DG.Hm)) K6Cells
    (stepMain RG DG) := by
  elaborate_circuit

/-- What the step row says: the two gadgets' specs at the row's cells, the roots copied. -/
def StepSpec (a : KX K6Cells (SH RG.Hr DG.Hm) (F P)) (o : K6Cells (F P)) (d : ProverData (F P)) :
    Prop :=
  RG.circuit.Spec ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩ ⟨o.carry.r, o.carry.rho⟩ d ∧
    DG.circuit.Spec ⟨a.x.core.coreH, a.h.rd, a.h.m⟩ o.core.coreH d ∧ o.rest = a.x.rest ∧
    o.carry.nRoots = a.x.carry.nRoots ∧ o.carry.roots = a.x.carry.roots

/-- **K6's step** as a general circuit. -/
def step : GeneralFormalCircuit (F P) (KX K6Cells (SH RG.Hr DG.Hm)) K6Cells where
  main := stepMain RG DG
  elaborated := stepElaborated RG DG
  Spec a o d := StepSpec RG DG a o d
  ProverAssumptions a data hint :=
    RG.circuit.ProverAssumptions ⟨⟨a.x.carry.r, a.x.carry.rho⟩, a.h.rd⟩ data hint ∧
      DG.circuit.ProverAssumptions ⟨a.x.core.coreH, a.h.rd, a.h.m⟩ data hint
  channelsWithRequirements := RG.circuit.channelsWithRequirements ++ DG.circuit.channelsWithRequirements
  soundness := by
    circuit_proof_start [stepMain, StepSpec]
    obtain ⟨h1, h2⟩ := h_holds
    exact ⟨⟨h1 (RG.assume _ _), h2 (DG.assume _ _)⟩, Or.inr (RG.assume _ _), Or.inr (DG.assume _ _)⟩
  completeness := by
    circuit_proof_start [stepMain]
    obtain ⟨h1, h2⟩ := h_assumptions
    exact ⟨h1, h2⟩

/-- **K6's step row** (`K6Pre.K6RowP`): `reads` from the rounds gadget, `decides` (at records with
`Pre`) from the decision gadget. -/
def row (name : String)
    (hN : ∀ ch ∈ (step RG DG).channelsWithGuarantees ++ (step RG DG).channelsWithRequirements,
      ch.name ≠ name) :
    K6RowP H RF lab look L link piece p name Pre where
  HS := SH RG.Hr DG.Hm
  circuit := step RG DG
  assume := fun _ _ => trivial
  wsOf h := RG.wsOf h.rd
  viewsOf h := RG.viewsOf h.rd
  reads := by
    rintro a o d ⟨hR, -, -, hn, hrt⟩ c hcar
    obtain ⟨c', hread, hout, hroots, hwork⟩ := RG.sound _ _ _ hR c ⟨hcar.1, hcar.2.1⟩
    refine ⟨c', hread, hout.1, hout.2, ?_, ?_, ?_⟩
    · rw [hn]; exact hcar.2.2.1
    · rw [hroots, hn, hrt]; exact hcar.2.2.2.1
    · rw [hwork]; exact hcar.2.2.2.2
  decides := by
    rintro a o d ⟨-, hM, -, -, -⟩ s hs hp
    exact DG.sound _ _ _ hM s hs hp
  rest := fun _ _ _ h => h.2.2.1
  noChain := hN

end Row

/-! ## K6's chunk with the decision built -/

section Chunk

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} {H : CutHashI} {RF : K6Chunk.RecH6 S} {lab ft : ℕ}
  {look : VerifiableInference.Desc.K3.Seat S Cl} {L : VerifiableInference.Desc.Kinds.Head.Seat S}
  {link piece : ℕ} {p : VerifiableInference.Desc.Kinds.Head.Par} {lt lPd nsP : ℕ} [NeZero lt]
  {name : String}

/-- **K6's chunk is sound with its decision built** (`K6Pre.chunkSoundP` at `row …`): for the
rounds gadget `RG` and the three named premises, every sound VM ensemble with the kind's verifier
gives, at every balance check, K6's forward spec at records with `FromK3Lay6` (`FwdPre`: what the
incoming cut provides, `Contract/LaneBnd.lean` `Handover.posInv_of_bnd`). -/
theorem chunkSoundR_hear (RG : Rounds lab (kindWithJoin look L link piece p).rounds)
    (TL : TapeLink6 p lt lPd RG) (RC : RecOpen6 H RF p L lt) (LY : Lay6 H RF p L lt lPd RG)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (hN : ∀ ch ∈ (step RG (dec TL RC LY hlt hlPd)).channelsWithGuarantees ++
      (step RG (dec TL RC LY hlt hlPd)).channelsWithRequirements, ch.name ≠ name)
    (hH : H.InStatement) (hK : K6Chunk.KeptBy6 RF L p) (hHs : H.hash = stateHash)
    (bs : List (VerifiableInference.Desc.Block S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N)
    (i : Fin N) (hi0 : i.val ≠ 0)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    {B : VerifiableInference.Desc.Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
    (hB : K6Step.K6Block (FromK3Lay6 p L lt lPd nsP) B look L link piece p)
    (G : CutDigest.Gadget H K6Cells)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg K6Cells) (F P) → (SH RG.Hr (dec TL RC LY hlt hlPd).Hm) (Cell (F P)))
    (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
    (stepPad : StepIn K6Cells (SH RG.Hr (dec TL RC LY hlt hlPd).Hm) (F P)) (entryPad : EnIn K6Cells (F P))
    (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH hK hHs bs cuts i hi0 hlen hb hB
      (row RG (dec TL RC LY hlt hlPd) name hN) G hG stepHint entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft bs) (pre6 (FromK3Lay6 p L lt lPd nsP)) (rel6 RF) sb6 (cuts.pos i.val)
        (cuts.pos (i.val + 1))) :=
  chunkSoundP hH hK hHs bs cuts i hi0 hlen hb hB (row RG (dec TL RC LY hlt hlPd) name hN) G hG
    stepHint entryHint stepPad entryPad exitPad nP nO ens hv hA

end Chunk

end FlashVerify.Lane.Head.K6Hear
