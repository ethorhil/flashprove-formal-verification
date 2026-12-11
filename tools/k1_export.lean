import FlashVerify.Lane.Enc.K1RExport
import Lean.Data.Json

/-!
Writes `slice-k1/out/k1.rs`: `exportK1 lab r0 1 1` at the label and counter of
`fixtures/k1/payload.json` (`proof:c1:l0:p1`, label `1179798785`, counter 0), with the send circuit's roots constant `R0 = 0`
(the honest run passes for any `R0 < 2^32 - 2`; its value is a plan fact of `tie_send`) and the step's
padding row = the honest step row with `en = 0`. The input cells
(`fixtures/k1/input.json`: 98 public, 295 prover) come from `tools/k1_fixture.lean`.
Run from the repo root (build server): `lake env lean --tstack=262144 tools/k1_export.lean`.

**K1-Cr (rows).** Now `exportK1R … msK1`: the chunk on `Send.circuitRows` with the stand-in message
plans `Export.msK1`; the input has `295 + 6 nr` prover cells (`nr = cellsL msK1`). Paths: `K1_INPUT`
(default `fixtures/k1/input.json`), `K1_OUT` (default `slice-k1/out/k1.rs`).
-/

open Lean FlashVerify.Lane.Enc.K1Chunk.Export

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k1/payload.json"))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let lab ← IO.ofExcept (rs[0]!.getObjValAs? Nat "lab")
  let r0 ← IO.ofExcept (rs[0]!.getObjValAs? Nat "r")
  let inPath := (← IO.getEnv "K1_INPUT").getD "fixtures/k1/input.json"
  let outPath := (← IO.getEnv "K1_OUT").getD "slice-k1/out/k1.rs"
  let inp ← IO.ofExcept (Json.parse (← IO.FS.readFile inPath))
  let pub ← IO.ofExcept (inp.getObjValAs? (Array Nat) "public")
  let prv ← IO.ofExcept (inp.getObjValAs? (Array Nat) "prover")
  let nr := FlashVerify.Lane.Enc.Send.cellsL msK1
  unless pub.size = 98 ∧ prv.size = nPrv nr do
    throw (IO.userError s!"{inPath}: {pub.size} public, {prv.size} prover (want 98, {nPrv nr})")
  if let some dir := (System.FilePath.mk outPath).parent then IO.FS.createDirAll dir
  exportK1R lab r0 1 1 0 msK1 prv.toList outPath
  IO.println s!"label {lab}, r0 {r0}, nr {nr}: {outPath} written"

set_option maxHeartbeats 0 in
#eval main'
