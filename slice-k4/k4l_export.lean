import FlashVerify.Lane.Layers.K4LayerExport
import Lean.Data.Json

/-!
K4-C (whole layer step): export and harness input. Reads `fixtures/k4/layer.json` (written by
`slice-k4/k4l_fixture.lean`), writes `fixtures/k4/input-layer.json` (public: commitment 32, prompt 1,
output 1, digIn 32, digOut 32; prover: hint table `k4lin`, then per shape `k4l:<tag>`, 171 rows,
row `k` = position `k - 1`'s step hints where the plan puts that shape, else zeros), and with
`K4L_EXPORT=1` the Rust AIR `slice-k4/out/k4l.rs`. `lake env lean slice-k4/k4l_export.lean`.
-/

open Lean FlashVerify.Lane.Layers.K4L

def storedNums : Nums := ⟨10, 16, 7, 72, 9, 3, 26, 56, 32, 266, 23, 37, 26, 1, 24, 0, 18⟩

theorem storedOk : Stored storedNums := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k4/layer.json"))
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let r0 ← IO.ofExcept (j.getObjValAs? Nat "r0")
  let rows ← IO.ofExcept (j.getObjValAs? (List (List Nat)) "rows")
  let xIn ← IO.ofExcept (j.getObjValAs? (List Nat) "x_in")
  let dIn ← IO.ofExcept (j.getObjValAs? (List Nat) "dig_in")
  let dOut ← IO.ofExcept (j.getObjValAs? (List Nat) "dig_out")
  let mut prover : List Nat := xIn
  for s in List.finRange mS do
    let w := hW s
    for k in List.range 171 do
      let row : List Nat := if k = 0 then [] else
        match rows[k - 1]? with
        | some (sh :: cells) => if sh = s.val then cells else []
        | _ => []
      unless row.isEmpty || row.length == w do
        throw (IO.userError s!"shape {s.val} position {k - 1}: {row.length} hint cells, width {w}")
      prover := prover ++ (if row.isEmpty then List.replicate w 0 else row)
  unless prover.length == Export.proverW do
    throw (IO.userError s!"prover width {prover.length} ≠ {Export.proverW}")
  let pubC := List.replicate 32 0 ++ [0] ++ [0] ++ dIn ++ dOut
  let inp := Json.mkObj [("public", toJson pubC), ("prover", toJson prover), ("n", toJson 170),
    ("nP", toJson 1), ("nO", toJson 1), ("note", "written by slice-k4/k4l_export.lean")]
  IO.FS.writeFile "fixtures/k4/input-layer.json" (inp.compress ++ "\n")
  IO.println s!"input-layer.json: {pubC.length} public, {prover.length} prover cells"
  if (← IO.getEnv "K4L_EXPORT") == some "1" then
    if h : lab < 2 ^ 48 ∧ r0 + 171 < FlashVerify.Draw.P then
      IO.FS.createDirAll "slice-k4/out"
      let t0 ← IO.monoMsNow
      Export.exportK4L lab r0 1 1 (tableOf storedNums) (stored_shapes storedNums storedOk) h.1 h.2
        (stored_length storedNums storedOk) "slice-k4/out/k4l.rs"
      IO.println s!"slice-k4/out/k4l.rs written; export {(← IO.monoMsNow) - t0} ms"
    else throw (IO.userError "lab or r0 too large")

set_option maxHeartbeats 0 in
#eval main'
