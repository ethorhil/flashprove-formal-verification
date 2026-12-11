import FlashVerify.Front.NonArm

/-!
# Arm ties: `yes_of_gates` (review run 2, §4: in place of `ModelFromArms`/`RequestFromArm`)

One run gives all twelve results of `fastStepsT` (Johnson/PV/KitWholeF.lean:43) directly: where the
builder returns an instance `x`, the key has a code that hashes to the commitment, the three typed
proofs are laid (`piTE`, `piLE`, `piBE`), and the copy test, the two seed tests and the three arm
Bools (`armTET`, `armLE`, `armBET` at those proofs) are `true`, the result is a yes. Generic in every
argument (never at the stored literals). The two-sided `ModelOK`/`RequestOK` split
(`Contract/Boundary.lean`) is not needed for 4.7.
-/

set_option autoImplicit false

namespace VerifiableInference.OnPublicFiles.SlotsBehindCutD.Gates
open Rom ZKCP Hiop Prob Cb Cb.Ood OnBytes.Flat OnBytes.Slice OnBytes.Maker OnBytes.RunA
open _root_.Compile TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch TypedOracleCompiler.Compile.Batch.Cms
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run OnBytes OnBytes.Join1
open TypedOracleCompiler.Run.PQ (bodyS SOf)
open VerifiableInference.OnPublicFiles.SlotsBehindCutD

variable {X : Type} (DK DP : WholeD) (runK : RecFull → PQ.View → PQ.View → PQ.View → Bool)
  (runP : X × RecFull → PQ.View → PQ.View → PQ.View → Bool) (rK rP : RecFull)
  (sT sB : Params.LinBindingShape) (early : X → X)
  (ds : List TypedOracleCompiler.Run.PQ.RD) (xs : List _root_.Run.PQ.XO)
  (dec : RecFull × RecFull → PQ.View → Bool) (K salt : ℕ)

set_option quotPrecheck false in
local notation "LKe" => linkProtocolOfRoundData (ckP _root_.Fmt.Fld.two) ds frS.P.T.a xs dec
set_option quotPrecheck false in
local notation "ALe" => _root_.Run.Twin.allLo (SOf (ckP _root_.Fmt.Fld.two) ds)
set_option quotPrecheck false in
local notation "LV" => LvOf DK DP runK runP rK rP sB.logLeaves early LKe
set_option quotPrecheck false in
local notation "AT" => aTOf DK DP runK runP rK rP sB.logLeaves early LKe
set_option quotPrecheck false in
local notation "CV" => carrierV LV (List Bool) AT ALe

/-- **`yes_of_gates`: the twelve gates of `fastStepsT` from their own inputs.** -/
theorem _root_.FlashVerify.Arm.yes_of_gates (t : Tag) (cfg : List (Dig 256)) (shape : Bits)
    (pl0 pl1 : PlainPart (shapeOf CV t) (annOf CV t))
    (num : ℕ → Plains (LV).bat.loc.shape → Bool) (seed : (Fin (K + 1) → Dig 256) → (LV).Seed)
    (r₀ : (LV).Rec) (p : Params) (F : Fam (typedOracleFamily 256 (K + 1) CV))
    (enc : KeyRootV 256 LV → Option ZKCP.Str)
    (build : List Token × List Token → List Token → Option X)
    (hash : Hash) (commitment : Commitment) (prompt output aux : List Token) (cm : Dig 256)
    (rcd : RecFull) (copy : ℕ) (fT : FileIn) (e : EntryIn) (fB : FileIn)
    (x : X) (code : ZKCP.Str) (πT : OneProtocolProof 256 (batTV LV AT))
    (πL : OneProtocolProof 256 (batLV LV ALe)) (πB : OneProtocolProof 256 (LV).bat)
    (hb : build (prompt, output) aux = some x) (he : enc ⟨cm, rcd⟩ = some code)
    (hh : hash code = commitment)
    (hT : piTE DK DP runK runP rK rP sT sB early ds xs dec fT = some πT)
    (hL : piLE DK DP runK runP rK rP sB early ds xs dec e = some πL)
    (hB : piBE DK DP runK runP rK rP sB early ds xs dec fB = some πB)
    (hnum : num copy πB.plains = true)
    (hs0 : (seedE DK DP runK runP rK rP sB early ds xs dec K t cfg shape pl0 pl1 seed cm
      rcd.1).det F = true)
    (hsJ : (seedE DK DP runK runP rK rP sB early ds xs dec K t cfg shape pl0 pl1 seed e.cm
      e.rcd.1).det F = true)
    (haT : armTET DK DP runK runP rK rP sT sB early ds xs dec K salt p F cm rcd fT πT = true)
    (haL : armLE DK DP runK runP rK rP sB early ds xs dec K salt p F cm rcd e πL = true)
    (haB : armBET DK DP runK runP rK rP sB early ds xs dec K salt r₀ p F x e fB πB = true) :
    (fastStepsT DK DP runK runP rK rP sT sB early ds xs dec K salt t cfg shape pl0 pl1 num seed
      r₀ p F enc build hash commitment prompt output aux cm rcd copy fT e fB).yes = true := by
  unfold fastStepsT
  simp only [hb, he, if_pos hh, hT, hL, hB]
  simp [FastSteps.yes, hnum, hs0, hsJ, haT, haL, haB]

end VerifiableInference.OnPublicFiles.SlotsBehindCutD.Gates
