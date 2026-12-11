import FlashVerify.Lane.Head.K11Ensemble
import Johnson.LPFK9R.WorkFieldRequest
import Johnson.Desc.ProofFile.Lot.K11
import OnBytes.Params.Chains
import FlashVerify.Lane.Head.InvFKeep

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11's two plan hypotheses, closed at their public values (ruling 250 follow-up, Lead 6)

`K11Ensemble` and `ExportK11` carry two hypotheses on static data. Both are configuration/plan data
(instantiation obligations), and both close at the value the public files fix:

* `hwk : mp.work = 0 ∨ (16 ≤ mp.work ∧ mp.work ≤ 32)`. The plan's merge numbers are
  `mp := K11.parOf Z G` (upstream `Johnson/Desc/ProofFile/Lot/K11.lean:44-51`), whose `work` is
  `(settingOf G.W.P.frame).workOf .field .request`. At the blank ground of the public files' `Pub`, upstream
  `LPFK9.work_at_blank` (`Johnson/LPFK9R/WorkFieldRequest.lean:57-66`) gives `= 0`. So `hwk_parOf` holds by
  `Or.inl`. Its premises (`InScope`, `pubPlain … = .ok Z`, `blankBy pureRoad.links Z = some G`) are the
  public files' own and are stated, not assumed of any proof. Upstream's limit line says this holds at the
  second hash function alone.
* `hlab : lab < 2 ^ 48`. `lab` is the first chain's label in `Fmt.Chain.queryW ⟨lab, rho, round⟩`. Its
  value is the format constant `OnBytes.Params.labelFirst = 0x46524d01` (upstream `OnBytes/Params/Chains.lean:36`;
  `proofFormOk` forces it). So `hlab_first` holds by `decide`.

**Wired (head-6, ruling 288):** `chunkSoundR_plan` is `K11Ensemble.chunkSoundR` at `mp := K11.parOf Z G`
and `lab := labelFirst`, with `hwk := hwk_parOf hS hZ hG` and `hlab := hlab_first` cited, so the two
hypotheses are no longer bound there. What stays open: `chunkSoundR_plan` has no consumer outside Head
(K11 is not yet reachable from mainB), and `Z`, `G` are the public files' (an instantiation obligation at the
stored files).
-/

namespace FlashVerify.Lane.Head.K11Plan

/-- **The merge's work at the public files is 0** (upstream `LPFK9.work_at_blank`). -/
theorem work_parOf {ly : ByteArray} {P : VerifierAndGoals.PublicFiles} {Z : _root_.ProofFile.Pub}
    {G : _root_.ProofFile.Ground}
    (hS : VerifierAndGoals.InScope P = true)
    (hZ : _root_.ProofFile.pubPlain OnBytes.secondHashFunction P.pol ly P.KL = .ok Z)
    (hG : _root_.ProofFile.blankBy _root_.ProofFile.pureRoad.links Z = some G) :
    (_root_.K11.parOf Z G).work = 0 := by
  show (OnBytes.Params.settingOf G.W.P.frame).workOf .field .request = 0
  exact LPFK9.work_at_blank hS hZ hG

/-- **`K11Ensemble`'s `hwk` at the plan's merge numbers.** -/
theorem hwk_parOf {ly : ByteArray} {P : VerifierAndGoals.PublicFiles} {Z : _root_.ProofFile.Pub}
    {G : _root_.ProofFile.Ground}
    (hS : VerifierAndGoals.InScope P = true)
    (hZ : _root_.ProofFile.pubPlain OnBytes.secondHashFunction P.pol ly P.KL = .ok Z)
    (hG : _root_.ProofFile.blankBy _root_.ProofFile.pureRoad.links Z = some G) :
    (_root_.K11.parOf Z G).work = 0 ∨
      (16 ≤ (_root_.K11.parOf Z G).work ∧ (_root_.K11.parOf Z G).work ≤ 32) :=
  Or.inl (work_parOf hS hZ hG)

/-- **`K11Ensemble`'s `hlab` at the first chain's label** (the format constant). -/
theorem hlab_first : OnBytes.Params.labelFirst < 2 ^ 48 := by decide

/-! ## K11's decision keeps `InvF` (ruling 300) -/

section InvKeep

open FlashVerify.Serial (formAt frameAt FPos)
open FlashVerify.Serial.ValueLaw (InvF)
open FlashVerify.Lane.Head.InvFKeep (SameForms ShapeStable RowsStable invF_of_same)
open VerifiableInference.Desc.First (S)
open Johnson.Desc.First.ForkMerge (HeadMergeP headMergeDecide)

/-- **K11's decision keeps every stored form in place**: it writes only `rowsOwed` and the head mark's
`wo`, `F`, `Fm`, `slot` (`K11Chunk.Decided`'s last clause), none of which holds a form or a frame. -/
theorem sameForms_decide {mp : HeadMergeP} {s s' : S} {rs : List Fmt.RoundView}
    (h : headMergeDecide mp s (rs.map VerifiableInference.Desc.noDigest) = .ok s') : SameForms s s' := by
  obtain ⟨a, _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, heq⟩ := (K11Chunk.decide_iff mp s s' rs).mp h
  have hfr : ∀ cp, frameAt s' cp = frameAt s cp := by
    intro cp; rw [heq]; cases cp <;> simp [frameAt, ha]
  refine ⟨by rw [heq]; try rfl, by rw [heq]; try rfl, hfr, fun p => ?_⟩
  cases p with
  | sample => rw [heq]; try rfl
  | «open» => rw [heq]; try rfl
  | rowsC cp => simp only [formAt, hfr]
  | rowsKept cp k => simp only [formAt, hfr]
  | finRowC => rw [heq]; try simp [formAt, ha]
  | finRowKept k => rw [heq]; try simp [formAt, ha]

/-- **`K11Chunk.InvKept` at `Inv := InvF ShapeOk RowsValid`** (ruling 300), from the two parameter
properties alone. -/
theorem invKept_invF {mp : HeadMergeP} {ShapeOk : S → FPos → OnBytes.Form → Prop}
    {RowsValid : S → Prop} (hS : ShapeStable ShapeOk) (hR : RowsStable RowsValid) :
    K11Chunk.InvKept mp (InvF ShapeOk RowsValid) :=
  fun _ _ _ hi hd => invF_of_same hS hR (sameForms_decide hd) hi

end InvKeep

/-! ## The K11 chunk at the plan's values (ruling 288: the first caller of `hwk_parOf`, `hlab_first`) -/

section Wired

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Head.K11Ensemble (PremChans names0 lt_P ensemble chunkSoundR)
open FlashVerify.Lane.Head.K11Chunk (Cut SH step gadget cuts2 rel sb InvKept)
open FlashVerify.Lane.Head.K11Merge (RecOpen ADot Lay merge)
open FlashVerify.Lane.Head.K11Wire (wired tapeW)
open VerifiableInference.Desc.First (S)
open OnBytes.Model (WsUnit)
open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Serial.ValueLaw (InvF)
open FlashVerify.Lane.Head.InvFKeep (ShapeStable RowsStable)

variable {ly : ByteArray} {Pf : VerifierAndGoals.PublicFiles} {Z : _root_.ProofFile.Pub}
  {G : _root_.ProofFile.Ground}

local notation "MP" => _root_.K11.parOf Z G
local notation "LB" => OnBytes.Params.labelFirst

/-- **K11's chunk soundness at the plan's merge numbers and the first chain's label**, at every
balance check: `K11Ensemble.chunkSoundR` with `hwk := hwk_parOf hS hZ hGr` (the merge's work at the
public files is 0) and `hlab := hlab_first` (the format constant), and the relation's `Inv` fixed to
`InvF ShapeOk RowsValid` (ruling 300) with `InvKept` proved (`invKept_invF`) from the two parameter
properties `ShapeStable`/`RowsStable`. The record premises, their channels and the side conditions
stay as in `chunkSoundR`. -/
theorem chunkSoundR_plan (hS : VerifierAndGoals.InScope Pf = true)
    (hZ : _root_.ProofFile.pubPlain OnBytes.secondHashFunction Pf.pol ly Pf.KL = .ok Z)
    (hGr : _root_.ProofFile.blankBy _root_.ProofFile.pureRoad.links Z = some G)
    (ft : ℕ) {u : WsUnit} [NeZero (MP).lay.lk] (R : ℕ)
    (RO : RecOpen stateHashI MP u) (AD : ADot stateHashI MP u) (LY : Lay stateHashI MP)
    (hC : PremChans RO AD LY) (ShapeOk : S → FlashVerify.Serial.FPos → OnBytes.Form → Prop)
    (RowsValid : S → Prop) (hSh : ShapeStable ShapeOk) (hRv : RowsStable RowsValid)
    (h2 : 2 ≤ ProvableType.size (Cut R)) (hL : 8 * (ProvableType.size (Cut R) + 2) < 2 ^ 64)
    {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut R (F P) → Prop)
    (hfin : (1 : Fin 2).val + 1 = 2 → ∀ pub x, Finish pub x) (name : String)
    (hnm : ∀ s : String, name ++ s ∉ names0)
    (hstepN : ∀ ch ∈ (step R (wired LB MP (lt_P hlab_first))
        (merge (tapeW MP LB (lt_P hlab_first)) RO AD LY)).channelsWithGuarantees ++
      (step R (wired LB MP (lt_P hlab_first))
        (merge (tapeW MP LB (lt_P hlab_first)) RO AD LY)).channelsWithRequirements, ch.name ≠ name)
    (hG : ∀ ch ∈ (gadget R h2 hL).circuit.channelsWithGuarantees ++
      (gadget R h2 hL).circuit.channelsWithRequirements, ch.name ≠ name)
    (stepHint : Var (Msg (Cut R)) (F P) →
      SH (wired LB MP (lt_P hlab_first)).Hr (merge (tapeW MP LB (lt_P hlab_first)) RO AD LY).Hm
        (Cell (F P)))
    (entryHint : Var (Msg (Cut R)) (F P) → Cut R (Cell (F P)))
    (stepPad : StepIn (Cut R) (SH (wired LB MP (lt_P hlab_first)).Hr
      (merge (tapeW MP LB (lt_P hlab_first)) RO AD LY).Hm) (F P))
    (entryPad : EnIn (Cut R) (F P)) (exitPad : ExIn (Cut R) unit (F P)) (b : Balance (F P)) :
    ∀ balance' : Balance (F P),
      (ensemble ft hlab_first (hwk_parOf hS hZ hGr) R RO AD LY hC (InvF ShapeOk RowsValid)
        (invKept_invF hSh hRv) h2 hL Start Finish hfin name
        hnm hstepN hG stepHint entryHint stepPad entryPad exitPad b).ensemble.Soundness balance'
        (fun _ _ => True)
        (ChunkSpecR (rel R (InvF ShapeOk RowsValid) stateHashI stateHashI_inStatement)
          (cuts2 (lab := LB) (ft := ft) (mp := MP)) (sb R) Start Finish 1) :=
  chunkSoundR ft hlab_first (hwk_parOf hS hZ hGr) R RO AD LY hC (InvF ShapeOk RowsValid)
        (invKept_invF hSh hRv) h2 hL Start Finish hfin name hnm
    hstepN hG stepHint entryHint stepPad entryPad exitPad b

end Wired

end FlashVerify.Lane.Head.K11Plan
