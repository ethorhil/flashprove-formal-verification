import FlashVerify.Lane.Prox.K12SettleEnd
import Johnson.Desc.ReqLit.Full

/-! Stored dimensions for the deferred first-chain BASE claim. These numbers
come from the typed request and stage list, without an Honest-direction import.
The sizes below count retained field cells, not a chunk-fit certificate. -/
namespace FlashVerify.Lane.Prox.K12SettlePlan

open FlashVerify.E3
open OnBytes
open VerifiableInference
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

def closingKs : List Nat :=
  ((reqGroups PlanWritten.proofSizedFull.request).toList.take 25).map (·.k)

theorem closingKs_eq : closingKs = (List.range 25).map
    (fun i => if i % 2 = 1 then 7 else 8) := by decide +kernel

theorem closingKs_length : closingKs.length = 25 := by
  rw [closingKs_eq]
  simp

theorem closing_gamma_count : closingKs.sum = 188 := by decide +kernel

/-- A later switch carries main and rest in two rows. Its main cut still has
zero bits; the extra row-choice bit is folded by the later closing. -/
theorem closing_main_rows :
    ((reqGroups PlanWritten.proofSizedFull.request).toList.take 25).map
      (fun g => g.target.shape.mainRows) = 0 :: List.replicate 24 2 := by decide +kernel

theorem closing_main_row_bits :
    ((reqGroups PlanWritten.proofSizedFull.request).toList.take 25).map
      (fun g => switchRowBits g.target .main) = 0 :: List.replicate 24 1 := by decide +kernel

/-- One chi, epsilon, and the actual number of gammas at each closing. -/
def closingCells : Nat := 3 * (2 * closingKs.length + closingKs.sum)

theorem closingCells_eq : closingCells = 714 := by decide +kernel

def laterKs (i : Nat) : List Nat := closingKs.drop (i + 1)

theorem laterKs_length (i : Nat) : (laterKs i).length = 24 - i := by
  simp only [laterKs, List.length_drop, closingKs_length]
  omega

theorem last_link_no_later_closing : laterKs 24 = [] := by decide +kernel

/-- Native allocation of the individual later-closing coin circuits, excluding
the product combining their outputs. `K12SettleSchedule.coins_length` proves
the per-closing `4*k+4` formula. -/
def laterCoinCells (i : Nat) : Nat := ((laterKs i).map (fun k => 4 * k + 4)).sum

theorem first_link_coin_cells : laterCoinCells 0 = 816 := by decide +kernel

theorem all_link_coin_cells :
    ((List.range 25).map laterCoinCells).sum = 10224 := by decide +kernel

def stageKs : List Nat := K12Instances.proof_1_2.dropLast.map (·.k)

theorem stageKs_eq : stageKs = [1, 4, 3, 3, 4] := rfl

theorem stage_gamma_count : stageKs.sum = 15 := by decide +kernel

/-- The final low row bit is fixed to zero, not another transcript challenge. -/
theorem with_base_zero_count : stageKs.sum + 1 = 16 := by decide +kernel

def outputCells : Nat :=
  3 * (K12Instances.proof_1_2.getLastD default).C.l

theorem outputCells_eq : outputCells = 768 := by decide +kernel

/-- The settle-only core before history and any enclosing arm fields. -/
def bareCoreCells : Nat := 1 + outputCells + 25 * 32

theorem bareCoreCells_eq : bareCoreCells = 1569 := by decide +kernel

/-- Reusing one common carried closing history; suffixes are views, not copies. -/
theorem core_with_closings : bareCoreCells + closingCells = 2283 := by decide +kernel

end FlashVerify.Lane.Prox.K12SettlePlan
