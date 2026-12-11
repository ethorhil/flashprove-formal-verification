import FlashVerify.Lane.Batch.K13Tables
import FlashVerify.Lane.Batch.K13Alloc

/-! Local component widths, not a complete K13 proof cost or acceptance test. -/

open FlashVerify.Lane.Batch

#eval show IO Unit from do
  IO.println s!"code reader width: {K13Statement.codeCircuit.size}"
  IO.println s!"mask reader width: {K13Statement.maskCircuit.size}"
  IO.println s!"outer rows reader width: {K13Statement.rowsCircuit.size}"
  IO.println s!"join reader width (0 members): {(K13Statement.joinCircuit 0).size}"
  IO.println s!"join reader width (16 members): {(K13Statement.joinCircuit 16).size}"
  IO.println s!"search hit width (13 bits): {(K13Alloc.circuit 13 (by decide) true).size}"
  IO.println s!"search skip width (13 bits): {(K13Alloc.circuit 13 (by decide) false).size}"
  IO.println s!"pile arithmetic width (kCol = 18): {(K13Tables.pileComponent 18).width}"
  IO.println s!"PSC arithmetic width: {K13Tables.pscComponent.width}"
  IO.println s!"hiding arithmetic width: {K13Tables.hideComponent.width}"

-- A hit, a padded gap, an empty fuel budget, and exhaustion before a hit.
namespace K13CostTests

theorem search_hit : OnBytes.Blk.nextRealRow 3 3 8 2 = 2 := by decide
theorem search_gap : OnBytes.Blk.nextRealRow 3 3 8 3 = 8 := by decide
theorem search_empty : OnBytes.Blk.nextRealRow 3 3 0 3 = 3 := by decide
theorem search_exhausted : OnBytes.Blk.nextRealRow 3 3 2 3 = 5 := by decide

-- Semantic input negatives. These do not claim a full circuit/proof run.
theorem bad_codes : ¬ K13Statement.CodeSpec ⟨1, 1, 1, 2⟩ := by
  unfold K13Statement.CodeSpec
  decide
theorem closed_mask : ¬ K13Statement.MaskSpec ⟨1, 1, 1, 1, 0, 1, 0⟩ := by
  unfold K13Statement.MaskSpec
  decide
theorem empty_mask : ¬ K13Statement.MaskSpec ⟨1, 1, 0, 0, 0, 1, 0⟩ := by
  unfold K13Statement.MaskSpec
  decide
theorem duplicate_join : ¬ K13Statement.JoinSpec (n := 1)
    ⟨1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 7, #v[7]⟩ := by
  unfold K13Statement.JoinSpec
  decide

end K13CostTests

#print axioms K13CostTests.search_hit
#print axioms K13CostTests.search_gap
#print axioms K13CostTests.search_empty
#print axioms K13CostTests.search_exhausted
#print axioms K13CostTests.bad_codes
#print axioms K13CostTests.closed_mask
#print axioms K13CostTests.empty_mask
#print axioms K13CostTests.duplicate_join
