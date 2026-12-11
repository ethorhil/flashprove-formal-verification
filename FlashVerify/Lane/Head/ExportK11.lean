import FlashVerify.Lane.Head.K11Ensemble
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-E: the export of K11's chunk ensemble (generic in the record premises)

`printed … PI hints b` is `K11Ensemble.ensemble` with the prover's private input declared
(`withProverInput PI hints`); `exported_soundness` is `K11Ensemble.ensemble_soundness` of what is
printed, at every balance check (through `ensemble_indep`, ruling 172).

**Generic, so it cannot run yet.** The ensemble takes the record premises `RO`, `AD`, `LY` (and
their channel facts `PremChans`) as arguments, and the record relation's `Inv` with its named
hypothesis `InvKept mp Inv` (record form `firstRelHS` since 15 Nov, head-6); no premise instances
exist yet.
So `printed`, `exportK11` and `exported_soundness` are all functions of them. The hint layout is a
parameter too (`PI`, `hints`): the step's and entry's hints (`stepHint`, `entryHint`) are
parameters of the kind, and the hint tables they read are fixed with them. `exportK11` lowers at
`Balance.logUp` (what the Plonky3 backend checks; `ensemble_indep` makes the choice immaterial to
soundness) and writes the Rust AIR; it is callable only once every argument has an instance.
-/

namespace FlashVerify.Lane.Head.ExportK11

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.K11Ensemble (PremChans names0 lt_P ensemble ensemble_soundness ensemble_indep)
open FlashVerify.Lane.Head.K11Chunk (Cut SH step gadget cuts2 rel sb InvKept)
open FlashVerify.Lane.Head.K11Merge (RecOpen ADot Lay merge)
open FlashVerify.Lane.Head.K11Wire (wired tapeW)
open Johnson.Desc.First.ForkMerge (HeadMergeP)
open VerifiableInference.Desc.First (S)
open OnBytes.Model (WsUnit)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

variable {lab : ℕ} (ft : ℕ) {mp : HeadMergeP} {u : WsUnit} [NeZero mp.lay.lk]
  (hlab : lab < 2 ^ 48) (hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)) (R : ℕ)
  (RO : RecOpen stateHashI mp u) (AD : ADot stateHashI mp u) (LY : Lay stateHashI mp)
  (hC : PremChans RO AD LY) (Inv : S → Prop) (hI : InvKept mp Inv)
  (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
  {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
  (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
  (hnm : ∀ s : String, name ++ s ∉ names0)
  (hstepN : ∀ ch ∈ (step R (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithGuarantees ++
      (step R (wired lab mp (lt_P hlab)) (merge (tapeW mp lab (lt_P hlab)) RO AD LY)).channelsWithRequirements,
      ch.name ≠ name)
  (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
  (stepHint : Var (Msg (Cut R)) (F P) →
      SH (wired lab mp (lt_P hlab)).Hr (merge (tapeW mp lab (lt_P hlab)) RO AD LY).Hm (Cell (F P)))
  (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
  (stepPad : StepIn (Cut R) (SH (wired lab mp (lt_P hlab)).Hr (merge (tapeW mp lab (lt_P hlab)) RO AD LY).Hm) (F P))
  (entryPad : EnIn (Cut R) (F P)) (exitPad : ExIn (Cut R) unit (F P))
  (PI : TypeMap) [ProvableType PI] (hints : List Air.Flat.HintTable)

local notation "EN" bb:max => ensemble ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG
  stepHint entryHint stepPad entryPad exitPad bb

/-- **The printed ensemble** (any balance; the tables do not depend on it): K11's chunk ensemble
with the prover's private input `PI` and its hint tables declared. -/
def printed (b : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) b :=
  (EN b).withProverInput PI hints

/-- Writes the Rust AIR of `printed` (lowered at `Balance.logUp`). Generic in the record premises:
it can run only once `RO`, `AD`, `LY` have instances (the record-form ruling). -/
def exportK11 (path : System.FilePath) : IO Unit :=
  match Backends.lower (printed ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG
      stepHint entryHint stepPad entryPad exitPad PI hints Balance.logUp).ensemble 4000000000 with
  | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")

/-- **The exported ensemble is the proved one**: declaring the prover input changes neither tables,
channels nor verifier, and the ensemble does not depend on the balance, so
`K11Ensemble.ensemble_soundness` holds of what is printed, at every balance check. -/
theorem exported_soundness (b balance : Balance (F P)) :
    (printed ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG stepHint entryHint
      stepPad entryPad exitPad PI hints b).ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (rel R Inv stateHashI stateHashI_inStatement)
        (cuts2 (lab := lab) (ft := ft) (mp := mp)) (sb R) Start Finish 1) := by
  show ((EN b).ensemble.withProverInput PI hints).Soundness balance _ _
  rw [ensemble_indep ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG stepHint
    entryHint stepPad entryPad exitPad b balance]
  rintro pi hs _ ⟨hfit, w, hw1, hw2, hw3, hw4⟩
  exact ensemble_soundness ft hlab hwk R RO AD LY hC Inv hI h2 hL Start Finish hfin name hnm hstepN hG
    stepHint entryHint stepPad entryPad exitPad balance pi hs trivial ⟨hfit, { w with }, hw1, hw2, hw3, hw4⟩

end FlashVerify.Lane.Head.ExportK11
