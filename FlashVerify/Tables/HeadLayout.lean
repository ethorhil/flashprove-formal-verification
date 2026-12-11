import FlashVerify.Tables.HeadStored
import FlashVerify.Tables.PlaceStored
import Johnson.AtFull.Head.LayoutAtFull

/-!
# The head layout returns at the stored files

Upstream's `AtFull.Head.layout_returns` (`Johnson/AtFull/Head/LayoutAtFull.lean:263`, the ledger's
premise p13; built on the build server, 7 Nov 2026) at our letters: `Stored.PWc` is upstream's `PW` (the same
`scanAt frameRef storedLines`), `Values.yFull` has lPd = 13 (`Values.lPd_W`) and FC words `tauFCw`
(`HeadStored.tauFC_stored`; upstream's `Hd.tauFCw` has the same body). This closes the premise of
`HeadStored.tableAt_FE/FC` and `PlaceS.head_place`.
-/

set_option maxRecDepth 100000

namespace FlashVerify.Tables.HeadLayout
open OnBytes OnBytes.Model OnBytes.Road.K4.Trial

theorem tauFCw_eq : FlashVerify.Tables.tauFCw = OnBytes.Road.Hd.tauFCw := rfl

/-- **The verifier's head layout returns at the stored files.** -/
theorem layout_stored :
    ∃ L, Head.layout (Verify.headShape Stored.PWc Values.yFull) Values.yFull.tauFC = .ok L := by
  have hT : Values.yFull.tauFC = OnBytes.Road.Hd.tauFCw := HeadStored.tauFC_stored.trans tauFCw_eq
  obtain ⟨L, hL, -⟩ := AtFull.Head.layout_returns (y := Values.yFull) Values.lPd_W hT
  exact ⟨L, hL⟩

end FlashVerify.Tables.HeadLayout
