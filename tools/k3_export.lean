import FlashVerify.Pilot.ExportK3
import Lean.Data.Json

/-!
Writes `slice-k3/out/k3.rs`: `exportK3 lab` at the label of `fixtures/k3/tie-rounds.json` (the
proof's first chain, `1179798785`), after checking that the padding row's dummy tie returns
(`K3Ensemble.padOk`). The input cells (`fixtures/k3/input.json`: 98 public, 138 prover) come from
`tools/k3_fixture.lean`. Run from the repo root: `lake env lean --tstack=262144 tools/k3_export.lean`.
-/

open Lean FlashVerify.Pilot.K3Ensemble FlashVerify.Pilot.ExportK3

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k3/tie-rounds.json"))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let lab ← IO.ofExcept (rs[2]!.getObjValAs? Nat "lab")
  IO.println s!"label {lab}; padding dummy tie returns, β ≠ 0: {padOk lab}"
  let inp ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k3/input.json"))
  let pub ← IO.ofExcept (inp.getObjValAs? (Array Nat) "public")
  let prv ← IO.ofExcept (inp.getObjValAs? (Array Nat) "prover")
  unless pub.size = 98 ∧ prv.size = 138 do
    throw (IO.userError s!"fixtures/k3/input.json: {pub.size} public, {prv.size} prover (want 98, 138)")
  IO.FS.createDirAll "slice-k3/out"
  exportK3 lab "slice-k3/out/k3.rs"
  IO.println "slice-k3/out/k3.rs written"

set_option maxHeartbeats 0 in
#eval main'
