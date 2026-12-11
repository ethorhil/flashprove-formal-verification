import FlashVerify.Pilot.ExportChunkVmEx
import Lean.Data.Json

/-!
The G2 worked example's fixture and export (the counter chunk, `Pilot.ChunkVmEx`), at `n = 4` steps,
`nP = nO = 1`, start value `v0 = 5`. Writes

* `fixtures/cnt/input.json`: the 98 public cells (commitment 32 bytes, all 0; prompt 1 cell, 0;
  output 1 cell, 0; digIn 32; digOut 32) and the 2 prover cells (hint table `cnt`, row 0:
  `[v0, 0]`, the chunk's first cut cells `(v, z)`). digIn/digOut are `Contract.stateHash` of the cut
  cells' canonical bytes (`Log.cellBytes`, 8 little-endian bytes per cell), the values
  `ChunkSpecR` names: before = `(v0, 0)`, after = `(v0 + n, 0)`;
* `slice-cnt/out/cnt.rs`: `exportCnt n nP nO`.

Run from the repo root: `lake env lean tools/cnt_fixture.lean`. Options (environment):
`CNT_N=<n>` exports and writes the fixture at `n` steps (`slice-cnt/out/cnt-n<n>.rs`,
`fixtures/cnt/n<n>/input.json`; n = 4 keeps the default paths); `CNT_EXTRA=<e>` writes only
`input-over<e>.json`, whose digOut is for `n + e` steps (the over-the-cap negative), no export.
-/

open Lean FlashVerify.Pilot.ExportChunkVmEx

def cutDigest (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

def main' : IO Unit := do
  let n := ((← IO.getEnv "CNT_N").bind String.toNat?).getD 4
  let extra := ((← IO.getEnv "CNT_EXTRA").bind String.toNat?).getD 0
  let dir := if n = 4 then "fixtures/cnt" else s!"fixtures/cnt/n{n}"
  let rs : System.FilePath := if n = 4 then "slice-cnt/out/cnt.rs" else s!"slice-cnt/out/cnt-n{n}.rs"
  let nP := 1
  let nO := 1
  let v0 := 5
  let x0 := [v0, 0]
  let x1 := [v0 + n + extra, 0]
  let pub := List.replicate 32 0 ++ List.replicate nP 0 ++ List.replicate nO 0
  let dIn := cutDigest x0
  let dOut := cutDigest x1
  unless dIn.length = 32 ∧ dOut.length = 32 do throw (IO.userError "digest length")
  let pubAll := pub ++ dIn ++ dOut
  let out := Json.mkObj [("public", toJson pubAll), ("prover", toJson x0),
    ("n", toJson n), ("nP", toJson nP), ("nO", toJson nO), ("v0", toJson v0), ("extra", toJson extra),
    ("note", "written by tools/cnt_fixture.lean: digIn = stateHash(cellBytes [v0, 0]), digOut = stateHash(cellBytes [v0 + n, 0])")]
  let file := if extra = 0 then "input.json" else s!"input-over{extra}.json"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/{file}" (out.compress ++ "\n")
  if extra ≠ 0 then
    IO.println s!"{dir}/{file}: digOut for {extra} step(s) over the cap; no export"
    return
  IO.println s!"input.json: {pubAll.length} public, {x0.length} prover cells; n {n} nP {nP} nO {nO} v0 {v0}"
  IO.FS.createDirAll "slice-cnt/out"
  let t0 ← IO.monoMsNow
  exportCnt n nP nO rs
  IO.println s!"{rs} written; export {(← IO.monoMsNow) - t0} ms"

set_option maxHeartbeats 0 in
#eval main'
