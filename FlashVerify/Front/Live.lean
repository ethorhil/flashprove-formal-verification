import FlashVerify.Contract.Ledger
import FlashVerify.Front.PublicFiles
import AtFullSide.Top.LiveAtFull
import AtFullSide.Face.ExecutableVerifierIsLeanVerifier
import Johnson.Goal.Description.ProofSeat
import Johnson.Goal.Description.KeySeat
import Johnson.Desc.Key.SlotIs

/-!
# The stored files are live; the plan tests pass; the lift to `leanVerifier` (4.4, L0, L1)

* `liveStored`: `Ledger.LiveStored`, upstream's `AtFullSide.Top.theLive_zFull`.
* `proofPlanOk`, `keyPlanOk`: `Ledger.PlanOk` for the proof file's and the key file's
  description at the stored files, from upstream's `pseat_name`/`kseat_name` and
  `planWord_none` (a plan test yes means no plan word).
* `tiePrem_stored'`, `accept_of_steps_stored'`: the tie premises and the lift with no premise left.
* L0 `execVerifier_eq`: our `execVerifier` is upstream's `executableVerifier` (`rfl`).
* L1 `execVerifier_eq_leanVerifier`: at the stored files it returns `leanVerifier`'s decision.
-/

namespace FlashVerify.Front

open FlashVerify.Contract
open VerifierAndGoals (PublicFiles storedPublicFiles asDescriptionFiles)

/-- Where the plan tests say yes, the plan's word is `none` (upstream
`LPFD.Full.planWord_of_planOk`'s proof, for any description type). -/
theorem planWord_none {Xi : Type} (G : VerifiableInference.Desc.FileDescription Xi)
    (h : G.planOk = true) : Ledger.PlanOk G := by
  unfold Ledger.PlanOk VerifiableInference.Desc.FileDescription.planWord
  rw [h]
  rfl

/-- **`LiveStored`.** -/
theorem liveStored : Ledger.LiveStored := AtFullSide.Top.theLive_zFull

/-- **The proof file's plan tests pass** at the stored files. -/
theorem proofPlanOk :
    ∃ F, ProofFile.onlineDescription OnBytes.secondHashFunction storedPublicFiles.pol
        storedPublicFiles.lay storedPublicFiles.KL = .ok F ∧ Ledger.PlanOk F := by
  obtain ⟨F, h1, h2, -⟩ := FlashProve.pseat_name storedPublicFiles liveStored
  exact ⟨F, h1, planWord_none F h2⟩

/-- **The key file's plan tests pass** at the stored files. -/
theorem keyPlanOk :
    ∃ X₀ m X N P,
      VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction storedPublicFiles.pol
        storedPublicFiles.KL (some storedPublicFiles.lay) = .ok X₀ ∧
      VerifiableInference.Desc.Key.madeAt X₀ storedPublicFiles.lay
        VerifiableInference.Desc.Key.fixedDigest = .ok m ∧
      VerifiableInference.Desc.Key.descAt X₀ storedPublicFiles.lay
        VerifiableInference.Desc.Key.fixedDigest =
          .ok (VerifiableInference.Desc.Key.descriptionFromSource X N P) ∧
      Ledger.PlanOk (VerifiableInference.Desc.Key.descriptionFromSource X N P) := by
  obtain ⟨X₀, m, X, N, P, h1, h2, h3, h4, -⟩ := FlashProve.kseat_name storedPublicFiles liveStored
  exact ⟨X₀, m, X, N, P, h1, h2, h3, planWord_none _ h4⟩

/-- **Every tie premise holds** at the stored files, with no premise left. -/
theorem tiePrem_stored' {B : FlashProve.FormBytes} {d : FlashProve.DecodedProof}
    (hd : FlashProve.decodeD cStored B = some d) :
    FlashProve.tiePremB (PV.Ride.letsThe.live Zk) storedPublicFiles _root_.Fmt.oracle B = true :=
  tiePrem_stored liveStored hd

/-- **The lift to `execVerifier`** with all four public-file facts closed. -/
theorem accept_of_steps_stored' {B : FlashProve.FormBytes}
    {commitment : VerifiableInference.Commitment} {prompt output : List VerifiableInference.Token}
    {d : FlashProve.DecodedProof}
    {s : VerifiableInference.OnPublicFiles.SlotsBehindCutD.FastSteps}
    (hd : FlashProve.decodeD cStored B = some d) (hs : stepsAt commitment prompt output d = some s)
    (hyes : s.yes = true) :
    execVerifier storedPublicFiles commitment prompt output B = some true :=
  accept_of_steps_stored liveStored hd hs hyes

/-- **L0.** Our `execVerifier` is upstream's `executableVerifier`. -/
theorem execVerifier_eq : execVerifier = VerifiableInference.executableVerifier := rfl

/-- **L1.** At the stored files, `execVerifier` returns `leanVerifier`'s decision. -/
theorem execVerifier_eq_leanVerifier (commitment : VerifiableInference.Commitment)
    (prompt output : List VerifiableInference.Token) (B : FlashProve.FormBytes) :
    execVerifier storedPublicFiles commitment prompt output B =
      some (VerifiableInference.leanVerifier VerifiableInference.storedSetup commitment prompt
        output B) :=
  VerifiableInference.executableVerifier_eq_leanVerifier_stored commitment prompt output B

end FlashVerify.Front
