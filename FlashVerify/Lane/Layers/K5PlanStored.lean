import FlashVerify.Lane.Layers.K5Plan
import Johnson.AtFull.Public.Join
import AtFullSide.Layout.Size

/-!
# Step 4.6 K5-3a (review fix): K5's `planOk` at the stored plans

At the stored files every one of the twelve attention plans `W.A[g]` has the written own rounds
`ownW` (upstream's `AtFull.Public.publicOfO_zFull_of_rest`, `Johnson/AtFull/Public/Join.lean`), and
`planOk` holds there by `decide` (`planOk_ownW`). The one premise is upstream's: the stored layout
file has 224975 bytes (`hsz`; proved upstream only in the side library,
`AtFullSide/Layout/Size.lean`, `lay_size`). Its oleans are built and only checking that file needs
the larger thread stack, so it is imported here and **`planOk_stored'`** is `planOk_stored` without
`hsz` (as K4PlanStored's `atStored_exists`).

A separate file from `K5Plan.lean`: importing `Join` there slows its `simp` proofs past the
type-class limit, and loads a large closure into every reader of `K5Plan`.
-/

namespace FlashVerify.Lane.Layers.K5
open VerifiableInference.Desc.First.Att.P

/-- The own rounds of every attention plan at the stored files (upstream's written arm
`AttK7Owners.armAW`, held by the kernel upstream): lt 10, lgk 3, 20 pairs, 4 layers, two score
segments. -/
def ownW : OnBytes.Params.AttentionRounds := OnBytes.Road.K4.Trial.AttK7Owners.armAW.2.1

/-- **`planOk` at the stored own rounds** (by `decide`). -/
theorem planOk_ownW (p : Par) (h : p.own = ownW) : planOk p = true := by
  rw [planOk_eq, h]
  decide

/-- **`planOk` at the stored plans `W.A[g]`, all twelve groups.** W is what `publicOfO` returns at
the stored files (upstream `publicOfO_zFull_of_rest`, whose one premise `hsz` is kept). -/
theorem planOk_stored (hsz : VerifierAndGoals.storedPublicFiles.lay.size = 224975) :
    ∃ W, VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok W ∧
      W.A.size = 12 ∧ ∀ g < 12, ∃ A, W.A[g]? = some A ∧ A.own = ownW ∧
        ∀ (l : Nat) (before : List (Nat × Nat)), planOk (parAt W l before A) = true := by
  obtain ⟨sc, wsLay, HLy, l, ps, layers, G, seenA, owner, e1, e2, e3, e4, e5, e6, e7, e8,
    ⟨h12, hall⟩, e10, hpub⟩ := AtFull.Public.publicOfO_zFull_of_rest hsz
  refine ⟨_, hpub, h12, fun g hg => ?_⟩
  have hgs : g < (OnBytes.Road.K4.Trial.AttL2.AOf ps.toArray seenA).size := by rw [h12]; exact hg
  refine ⟨(OnBytes.Road.K4.Trial.AttL2.AOf ps.toArray seenA)[g], Array.getElem?_eq_getElem hgs, ?_⟩
  have hm : ((OnBytes.Road.K4.Trial.AttL2.AOf ps.toArray seenA)[g], g) ∈
      (OnBytes.Road.K4.Trial.AttL2.AOf ps.toArray seenA).toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp
  have ho := congrArg (fun a => a.2.1) (hall _ hm).1
  exact ⟨ho, fun l before => planOk_ownW _ ho⟩

/-- **`planOk` at the stored plans `W.A[g]`, all twelve groups, no premise**: `planOk_stored` at
upstream's `lay_size` (side library, `AtFullSide/Layout/Size.lean`). -/
theorem planOk_stored' :
    ∃ W, VerifiableInference.PlanWritten.publicOfO OnBytes.secondHashFunction
        VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
        (some VerifierAndGoals.storedPublicFiles.lay) = .ok W ∧
      W.A.size = 12 ∧ ∀ g < 12, ∃ A, W.A[g]? = some A ∧ A.own = ownW ∧
        ∀ (l : Nat) (before : List (Nat × Nat)), planOk (parAt W l before A) = true :=
  planOk_stored Johnson.Unfolds.Layout.lay_size

end FlashVerify.Lane.Layers.K5
