import FlashVerify.Lane.Head.K6WireLink
import FlashVerify.Lane.Head.K6HearRow

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K6-W (4): `TapeLink6` discharged; K6's chunk with `Rounds` and `TapeLink6` built

* `tapeW6 : TapeLink6 p lt lPd (wired6 lab p.work lt lPd ds hds hlab)`: the link row `tlC6`, whose
  spec `TSpec6` gives the tape (`tape6_of`), at K6's declared rounds (`rounds_split6`).
* **`chunkSoundR_wired6`**: `K6Hear.chunkSoundR_hear` at `RG := wired6 …`, `TL := tapeW6 …`.
  Premises left there: `RecOpen6`, `Lay6`, `lab < P`, the channel-name side conditions.
-/

namespace FlashVerify.Lane.Head.K6Wire

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.RoundChannel
open FlashVerify.Lane.Head.K11Chunk (Rounds SH)
open FlashVerify.Lane.Head.K6Chunk (K6Cells rel6 readSeq sb6)
open FlashVerify.Lane.Head.K6Pre (kindP FwdPre pre6)
open FlashVerify.Lane.Head.K6Hear (TapeLink6 RecOpen6 Lay6 FromK3Lay6 dec row step
  chunkSoundR_hear)
open VerifiableInference.Desc.Kinds.Head (kindWithJoin)

/-! ## 1. `TapeLink6` for the wired rounds -/

/-- **`TapeLink6` for the wired rounds** (its `sound` is `tape6_of`, at K6's declared rounds).
This discharges the premise `TapeLink6` as an (a) circuit check: the link row `tlC6` is part of the
statement, and its spec alone gives the tape. No premise hypotheses are left: `hds` (`ds` is K6's
declared rounds), `hlt` and `hlPd` (the plan's sizes) only name parameters, and `hlab : lab < P` is
`wired6`'s own parameter condition (as in `chunkSoundR_hear`); none is an (a)/(b)/(c) premise. -/
def tapeW6 (p : VerifiableInference.Desc.Kinds.Head.Par) (lab lt lPd : ℕ)
    (ds : List Fmt.DeclaredRound) (hds : ds = rds6 p.work lt lPd) (hlab : lab < P)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd) :
    TapeLink6 p lt lPd (wired6 lab p.work lt lPd ds hds hlab) where
  Ht := unit
  circuit := tlC6 p.work lt lPd
  assume _ _ := trivial
  sound i _ _ h := by
    obtain ⟨t, h1, h2⟩ := tape6_of i.rd i.tr h
    refine ⟨t, ?_, h2⟩
    rw [rounds_split6 p hlt hlPd]
    exact h1

/-- K6's kind's rounds are `rds6` (at the plan's sizes). -/
theorem kind_rounds6 {S Cl : Type} (look : VerifiableInference.Desc.K3.Seat S Cl)
    (L : VerifiableInference.Desc.Kinds.Head.Seat S) (link piece : ℕ)
    (p : VerifiableInference.Desc.Kinds.Head.Par) {lt lPd : ℕ}
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd) :
    (kindWithJoin look L link piece p).rounds = rds6 p.work lt lPd :=
  rounds_split6 p hlt hlPd

/-! ## 2. K6's chunk with `Rounds` and `TapeLink6` built -/

section Chunk

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)

variable {S Cl : Type} {H : CutHashI} {RF : K6Chunk.RecH6 S} {lab ft : ℕ}
  {look : VerifiableInference.Desc.K3.Seat S Cl} {L : VerifiableInference.Desc.Kinds.Head.Seat S}
  {link piece : ℕ} {p : VerifiableInference.Desc.Kinds.Head.Par} {lt lPd nsP : ℕ} [NeZero lt]
  {name : String}

/-- **K6's chunk is sound with `Rounds` and `TapeLink6` built** (`chunkSoundR_hear` at
`RG := wired6 …`, `TL := tapeW6 …`): for the premises `RecOpen6` and `Lay6`, every sound VM ensemble
with the kind's verifier gives K6's forward spec at records with `FromK3Lay6`. -/
theorem chunkSoundR_wired6 (hlab : lab < P)
    (hlt : p.sizes.lt = lt) (hlPd : VerifiableInference.Desc.Kinds.clog2 p.sizes.d = lPd)
    (RC : RecOpen6 H RF p L lt)
    (LY : Lay6 H RF p L lt lPd (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab))
    (hN : ∀ ch ∈ (step (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithGuarantees ++
      (step (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd)).channelsWithRequirements, ch.name ≠ name)
    (hH : H.InStatement) (hK : K6Chunk.KeptBy6 RF L p) (hHs : H.hash = stateHash)
    (bs : List (VerifiableInference.Desc.Block S Cl)) {N : ℕ} (cuts : Cuts (readSeq lab ft bs) N)
    (i : Fin N) (hi0 : i.val ≠ 0)
    (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1)
    {B : VerifiableInference.Desc.Block S Cl} (hb : bs[cuts.pos i.val]? = some B)
    (hB : K6Step.K6Block (FromK3Lay6 p L lt lPd nsP) B look L link piece p)
    (G : CutDigest.Gadget H K6Cells)
    (hG : ∀ ch ∈ G.circuit.channelsWithGuarantees ++ G.circuit.channelsWithRequirements,
      ch.name ≠ name)
    (stepHint : Var (Msg K6Cells) (F P) →
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (Cell (F P)))
    (entryHint : Var (Msg K6Cells) (F P) → K6Cells (Cell (F P)))
    (stepPad : StepIn K6Cells
      (SH (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab).Hr
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd).Hm) (F P))
    (entryPad : EnIn K6Cells (F P))
    (exitPad : ExIn K6Cells unit (F P)) (nP nO : ℕ)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = (kindP hH hK hHs bs cuts i hi0 hlen hb hB
      (row (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
        (dec (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY
          hlt hlPd) name hN)
      G hG stepHint entryHint stepPad entryPad exitPad nP nO).vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (FwdPre (readSeq lab ft bs) (pre6 (FromK3Lay6 p L lt lPd nsP)) (rel6 RF) sb6
        (cuts.pos i.val) (cuts.pos (i.val + 1))) :=
  chunkSoundR_hear (wired6 lab p.work lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab)
    (tapeW6 p lab lt lPd _ (kind_rounds6 look L link piece p hlt hlPd) hlab hlt hlPd) RC LY hlt hlPd
    hN hH hK hHs bs cuts i hi0 hlen hb hB G hG stepHint entryHint stepPad entryPad exitPad nP nO
    ens hv hA

end Chunk

end FlashVerify.Lane.Head.K6Wire
