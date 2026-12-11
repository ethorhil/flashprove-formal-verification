-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job1/Counts.lean).
import FlashVerify.Census.Total
import FlashVerify.Census.Draws

/-! Per-kind lane counts. Proof = upstream written cuts; key = the Census wanted
schedule (conditional live first-chain bridge); link = actual typed blocks.
No assertion here discharges the public-file/laid-description obligations. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace FlashVerify.Lane.Prep.Kinds
open VerifiableInference.Desc VerifiableInference.PlanWritten FlashVerify.Census

def stats (xs : List (KindName × Nat)) (k : KindName) : Nat × Nat × Nat :=
  let ys := xs.filter (fun x => x.1 == k)
  (ys.length, (ys.map (·.2)).sum, (ys.filter (fun x => x.2 == 0)).length)

def proofRows : List (KindName × Nat) :=
  (schedule cutFirstFull ++ schedule cutSharedFull ++ schedule cutSecondFull).map
    (fun x => (x.1.kind, x.2.1))
def keyRows : List (KindName × Nat) :=
  (keyFirst ++ keyShared ++ keyThird).map (fun x => (x.1.kind, x.2))
def linkRows : List (KindName × Nat) :=
  linkBlocks.map (fun b => (b.place.kind, b.rounds.length))

theorem proof_K1 : stats proofRows .K1 = (54, 108, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K2 : stats proofRows .K2 = (25, 50, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K3 : stats proofRows .K3 = (50, 43730, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K4 : stats proofRows .K4 = (12, 2018, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K5 : stats proofRows .K5 = (12, 1944, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K6 : stats proofRows .K6 = (1, 82, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K7 : stats proofRows .K7 = (1, 1, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K8 : stats proofRows .K8 = (25, 25, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K9 : stats proofRows .K9 = (75, 25, 50) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K10 : stats proofRows .K10 = (25, 238, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K11 : stats proofRows .K11 = (1, 22, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K12 : stats proofRows .K12 = (4, 122, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K13 : stats proofRows .K13 = (1, 20, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K14 : stats proofRows .K14 = (7, 4, 3) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_K15 : stats proofRows .K15 = (0, 0, 0) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem proof_frame : stats proofRows .frame = (81, 2, 79) := by
  unfold proofRows
  rw [proofFirst_tie, proofShared_tie, proofThird_tie]
  decide

theorem key_K1 : stats keyRows .K1 = (5, 10, 0) := by
  decide

theorem key_K2 : stats keyRows .K2 = (0, 0, 0) := by
  decide

theorem key_K3 : stats keyRows .K3 = (2, 18801, 0) := by
  decide

theorem key_K4 : stats keyRows .K4 = (0, 0, 0) := by
  decide

theorem key_K5 : stats keyRows .K5 = (0, 0, 0) := by
  decide

theorem key_K6 : stats keyRows .K6 = (0, 0, 0) := by
  decide

theorem key_K7 : stats keyRows .K7 = (0, 0, 0) := by
  decide

theorem key_K8 : stats keyRows .K8 = (0, 0, 0) := by
  decide

theorem key_K9 : stats keyRows .K9 = (0, 0, 0) := by
  decide

theorem key_K10 : stats keyRows .K10 = (0, 0, 0) := by
  decide

theorem key_K11 : stats keyRows .K11 = (0, 0, 0) := by
  decide

theorem key_K12 : stats keyRows .K12 = (4, 112, 0) := by
  decide

theorem key_K13 : stats keyRows .K13 = (1, 20, 0) := by
  decide

theorem key_K14 : stats keyRows .K14 = (7, 4, 3) := by
  decide

theorem key_K15 : stats keyRows .K15 = (0, 0, 0) := by
  decide

theorem key_frame : stats keyRows .frame = (16, 2, 14) := by
  decide

theorem link_K1 : stats linkRows .K1 = (1, 2, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K2 : stats linkRows .K2 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K3 : stats linkRows .K3 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K4 : stats linkRows .K4 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K5 : stats linkRows .K5 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K6 : stats linkRows .K6 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K7 : stats linkRows .K7 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K8 : stats linkRows .K8 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K9 : stats linkRows .K9 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K10 : stats linkRows .K10 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K11 : stats linkRows .K11 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K12 : stats linkRows .K12 = (1, 36, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K13 : stats linkRows .K13 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K14 : stats linkRows .K14 = (0, 0, 0) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_K15 : stats linkRows .K15 = (4, 3, 1) := by
  unfold linkRows
  rw [link_schedule]
  decide

theorem link_frame : stats linkRows .frame = (2, 0, 2) := by
  unfold linkRows
  rw [link_schedule]
  decide

/-- Classify each upstream driver site by its actual hear-list kind, not its name. -/
def siteKinds (after : Bool) : List (Option KindName) :=
  proofParts.zipIdx.flatMap fun (p, l) =>
    (if after then First.orderAfterOf p else First.orderOf p).map fun (h, _) =>
      (First.kindsBeforeBatching p (l == 0))[h]?

theorem sites_K1 : ((siteKinds false).filter (· == some .K1)).length = 0 ∧
    ((siteKinds true).filter (· == some .K1)).length = 0 := by decide +kernel

theorem sites_K2 : ((siteKinds false).filter (· == some .K2)).length = 0 ∧
    ((siteKinds true).filter (· == some .K2)).length = 0 := by decide +kernel

theorem sites_K3 : ((siteKinds false).filter (· == some .K3)).length = 113 ∧
    ((siteKinds true).filter (· == some .K3)).length = 0 := by decide +kernel

theorem sites_K4 : ((siteKinds false).filter (· == some .K4)).length = 24 ∧
    ((siteKinds true).filter (· == some .K4)).length = 12 := by decide +kernel

theorem sites_K5 : ((siteKinds false).filter (· == some .K5)).length = 48 ∧
    ((siteKinds true).filter (· == some .K5)).length = 0 := by decide +kernel

theorem sites_K6 : ((siteKinds false).filter (· == some .K6)).length = 4 ∧
    ((siteKinds true).filter (· == some .K6)).length = 0 := by decide +kernel

theorem sites_K7 : ((siteKinds false).filter (· == some .K7)).length = 0 ∧
    ((siteKinds true).filter (· == some .K7)).length = 0 := by decide +kernel

theorem sites_K8 : ((siteKinds false).filter (· == some .K8)).length = 25 ∧
    ((siteKinds true).filter (· == some .K8)).length = 50 := by decide +kernel

theorem sites_K9 : ((siteKinds false).filter (· == some .K9)).length = 0 ∧
    ((siteKinds true).filter (· == some .K9)).length = 0 := by decide +kernel

theorem sites_K10 : ((siteKinds false).filter (· == some .K10)).length = 0 ∧
    ((siteKinds true).filter (· == some .K10)).length = 0 := by decide +kernel

theorem sites_K11 : ((siteKinds false).filter (· == some .K11)).length = 1 ∧
    ((siteKinds true).filter (· == some .K11)).length = 0 := by decide +kernel

theorem sites_K12 : ((siteKinds false).filter (· == some .K12)).length = 0 ∧
    ((siteKinds true).filter (· == some .K12)).length = 0 := by decide +kernel

theorem sites_K13 : ((siteKinds false).filter (· == some .K13)).length = 0 ∧
    ((siteKinds true).filter (· == some .K13)).length = 0 := by decide +kernel

theorem sites_K14 : ((siteKinds false).filter (· == some .K14)).length = 0 ∧
    ((siteKinds true).filter (· == some .K14)).length = 0 := by decide +kernel

theorem sites_K15 : ((siteKinds false).filter (· == some .K15)).length = 0 ∧
    ((siteKinds true).filter (· == some .K15)).length = 0 := by decide +kernel

theorem sites_frame : ((siteKinds false).filter (· == some .frame)).length = 0 ∧
    ((siteKinds true).filter (· == some .frame)).length = 0 := by decide +kernel

end FlashVerify.Lane.Prep.Kinds
