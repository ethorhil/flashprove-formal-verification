import FlashVerify.Contract.Ledger
import FlashVerify.Front.Live
import Johnson.Goal.Description.ProofSeat
import Johnson.Desc.BlockSlotProofs
import Johnson.EntryRec.OkcFiles
import OnBytes.Maker.FitLine
import OnBytes.Prover.Print.Carrier

/-!
# Arm ties: the public-file facts (c) at the stored files

The facts that `theArmB_of_armBAt` (DutyArmB.lean) and `theArmB_of_duties` (DutyFull.lean) take, at
the stored public files, with explicit witnesses. Nothing about the stored bytes is evaluated: every
fact comes from upstream's `pseat_name` (the proof file's description `FStored` at the stored files,
from `LiveStored`) and `data_ok` (what `F.data file = .ok D` says).

* `FStored`: the proof file's description at the stored files (`pseat_name`'s witness).
* `RStored`: its written rounds (`data_ok`'s witness); `aStored := FStored.tableDepth`,
  `R₁S R₂S R₃S` the three lists; `FdStored := FStored.pull instanceAsPlainRecord`.
* `hDP_stored`: `letsThe.DP Zk = WholeD.of aStored (Whole.of R₁S R₂S R₃S)`.
* `hFd_stored`: `letsThe.runP Zk = FdStored.run` (the gate is open: `LiveStored`).
* `hc32_stored`: `cStored.size = 32` (`Front.cStoredSize`).
* `rootsFit_stored`: `RootsFit ((letsThe.DP Zk).at frS.P.T.a)`: the makers' test `okAt` (part of
  `F.data`) tests `Whole.fits … 2`, which gives each round's root count (FitLine.lean).
The generic lemmas (`runP_eq`, `count_of_fitL`, `rootsFit_of_ok`) are over any files.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace FlashVerify.Arm.Stored

open FlashVerify.Contract
open VerifierAndGoals (storedPublicFiles asDescriptionFiles)
open OnBytes.Maker (WholeD)
open OnBytes.Flat (RecFull)

/-! ## Generic lemmas -/

/-- Where the files are live, the proof run behind the gate is the run itself. -/
theorem runP_eq (Zk : OnBytes.K.Pub) (hl : FlashProve.protocolDataWellFormed Zk = true)
    (F : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull))
    (h5 : FlashProve.theProofRun Zk = F.run) :
    PV.Ride.letsThe.runP Zk = F.run := by
  funext x v₁ v₂ v₃
  have e : PV.Ride.letsThe.runP Zk x v₁ v₂ v₃ =
      (FlashProve.protocolDataWellFormed Zk && FlashProve.theProofRun Zk x v₁ v₂ v₃) := rfl
  rw [e, hl, h5]
  all_goals exact Bool.true_and _

/-- Where the data fit the rounds (`FitL`), each round has as many root items as trees. -/
theorem count_of_fitL : ∀ (ds : List TypedOracleCompiler.Run.PQ.RD) (rs : List _root_.Fmt.Round),
    TypedOracleCompiler.Run.PQ.FitL ds rs →
      ∀ e ∈ ds, _root_.Fmt.countItem .root e.items = e.trees.length
  | [], _, _, e, he => by simp at he
  | _ :: _, [], h, _, _ => False.elim h
  | d :: ds, r :: rs, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he'
    · rw [h.2.2.1, h.2.2.2.1]
      exact h.2.2.2.2.1
    · exact count_of_fitL ds rs h.2.2.2.2.2.2 e he'

/-- **`RootsFit` of the data of rounds that pass the makers' test**, at any depth. -/
theorem rootsFit_of_ok (a : ℕ)
    (R : OnBytes.Params.Rounds × OnBytes.Params.Rounds × OnBytes.Params.Rounds)
    (hk : OnBytes.Maker.okAt a (some R) = true) (b : ℕ) :
    OnBytes.Prover.Print.RootsFit
      ((WholeD.of a (OnBytes.Three.Whole.of R.1 R.2.1 R.2.2)).at b) := by
  obtain ⟨R₁, R₂, R₃⟩ := R
  have hf : OnBytes.Three.Whole.fits R₁ R₂ R₃ 2 = true := by
    cases hfit : OnBytes.Three.Whole.fits R₁ R₂ R₃ 2
    · simp [OnBytes.Maker.okAt, hfit] at hk
    · rfl
  obtain ⟨h1, h2, h3⟩ := OnBytes.Maker.rootsFit_of_fits R₁ R₂ R₃ hf
  have c1 := count_of_fitL _ _ (OnBytes.Maker.fit₁_of a R₁ R₂ R₃ h1)
  have c2 := count_of_fitL _ _ (OnBytes.Maker.fit₂_of a R₁ R₂ R₃ h2)
  have c3 := count_of_fitL _ _ (OnBytes.Maker.fit₃_of a R₁ R₂ R₃ h3)
  have key : ∀ (ds : List OnBytes.Maker.RDT) (d : OnBytes.Maker.RDT),
      (∀ e ∈ OnBytes.Maker.toRDs ds, _root_.Fmt.countItem .root e.items = e.trees.length) →
      d ∈ ds → d.items.countP (· == .root) = d.trees.length := by
    intro ds d hc hm
    rw [List.countP_eq_length_filter]
    exact hc d.toRD (List.mem_map.2 ⟨d, hm, rfl⟩)
  intro d hd
  rcases List.mem_append.1 hd with h | h
  · exact key _ d c1 h
  · rcases List.mem_append.1 h with h | h
    · exact key _ d c2 h
    · exact key _ d c3 h

/-- `letsThe`'s proof data is `theProofData` (over any files, so nothing is evaluated). -/
theorem dp_eq (Zk : OnBytes.K.Pub) (D : WholeD) (h : FlashProve.theProofData Zk = D) :
    PV.Ride.letsThe.DP Zk = D := h

/-! ## The witnesses at the stored files -/

/-- The proof file's description at the stored files (upstream `pseat_name`). -/
def FStored := (FlashProve.pseat_name storedPublicFiles Front.liveStored).choose

/-- `F.data "proof file" = .ok (theProofData Zk)` at `FStored`. -/
theorem data_stored :
    FStored.data "proof file" = .ok (FlashProve.theProofData (asDescriptionFiles storedPublicFiles)) :=
  (FlashProve.pseat_name storedPublicFiles Front.liveStored).choose_spec.2.2.1

/-- The written rounds of the proof file at the stored files (upstream `data_ok`). -/
def RStored := (VerifiableInference.Desc.data_ok data_stored).choose

/-- What `data_ok` says of `RStored`: the makers' test passes, and the stored proof data are
`WholeD.of` of the written rounds. -/
theorem RStored_spec :
    OnBytes.Maker.okAt FStored.tableDepth (some RStored) = true ∧
      FlashProve.theProofData (asDescriptionFiles storedPublicFiles) =
        WholeD.of FStored.tableDepth (OnBytes.Maker.wholeAt (some RStored)) :=
  (VerifiableInference.Desc.data_ok data_stored).choose_spec.2

/-- The stored table's depth of the proof data. -/
abbrev aStored : ℕ := FStored.tableDepth

/-- The three lists of rounds of the proof data. -/
abbrev R₁S := RStored.1
abbrev R₂S := RStored.2.1
abbrev R₃S := RStored.2.2

/-- The proof file's description, on the verifier's instances. -/
abbrev FdStored : VerifiableInference.Desc.FileDescription (LPFD.Full.XF × RecFull) :=
  FStored.pull LPFD.Full.instanceAsPlainRecord

/-! ## The four facts -/

/-- **`hDP`** at the stored files. -/
theorem hDP_stored :
    PV.Ride.letsThe.DP Zk = OnBytes.Maker.WholeD.of aStored (OnBytes.Three.Whole.of R₁S R₂S R₃S) :=
  dp_eq Zk _ RStored_spec.2

/-- **`hFd`** at the stored files. -/
theorem hFd_stored : PV.Ride.letsThe.runP Zk = FdStored.run :=
  runP_eq Zk Front.liveStored FdStored
    (FlashProve.pseat_name storedPublicFiles Front.liveStored).choose_spec.2.2.2.2

/-- **`hc32`** at the stored files. -/
theorem hc32_stored : cStored.size = 32 := Front.cStoredSize

/-- **`RootsFit`** of the stored proof data at the frame's depth. -/
theorem rootsFit_stored :
    OnBytes.Prover.Print.RootsFit ((PV.Ride.letsThe.DP Zk).at OnBytes.Slice.frS.P.T.a) := by
  rw [hDP_stored]
  exact rootsFit_of_ok aStored RStored RStored_spec.1 _

end FlashVerify.Arm.Stored

end

#print axioms FlashVerify.Arm.Stored.hDP_stored
#print axioms FlashVerify.Arm.Stored.hFd_stored
#print axioms FlashVerify.Arm.Stored.hc32_stored
#print axioms FlashVerify.Arm.Stored.rootsFit_stored
