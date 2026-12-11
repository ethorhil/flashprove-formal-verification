import FlashVerify.Lane.Enc.K2ChunkExport
import Lean.Data.Json

/-!
Writes `slice-k2/out/k2-<i>.rs` (the AIR of position chunk `i` of `capCuts` at the stored K2 block,
`m` = 219 positions, cap 110, so `c = 2` chunks) and `slice-k2/out/k2-input-<i>.json` (that chunk's
98 public and 97 + (n + 1) · 415 prover cells), from `fixtures/k2/input.json`
(`tools/k2_fixture.lean`). `K2_CHUNK` picks `i` (default 1); `K2_IN` the fixture, `K2_TAG` a file-name prefix.
Run from the repo root: `K2_CHUNK=1 lake env lean --tstack=262144 tools/k2_export.lean`.
-/

open Lean FlashVerify.Lane.Enc.K2Chunk.Export

def main' : IO Unit := do
  let tag := (← IO.getEnv "K2_TAG").getD ""
  let i := ((← IO.getEnv "K2_CHUNK").bind String.toNat?).getD 1
  let inp ← IO.ofExcept (Json.parse (← IO.FS.readFile ((← IO.getEnv "K2_IN").getD "fixtures/k2/input.json")))
  let m ← IO.ofExcept (inp.getObjValAs? Nat "positions")
  let cap ← IO.ofExcept (inp.getObjValAs? Nat "cap")
  let roots ← IO.ofExcept (inp.getObjValAs? (List Nat) "roots")
  let chs ← IO.ofExcept (inp.getObjValAs? (Array Json) "chunks")
  let c := chs.size
  let ch := chs[i - 1]!
  let cutIn ← IO.ofExcept (ch.getObjValAs? (List Nat) "cut_in")
  let hints ← IO.ofExcept (ch.getObjValAs? (List (List Nat)) "hints")
  let pub ← IO.ofExcept (ch.getObjValAs? (List Nat) "public")
  let prv ← IO.ofExcept (ch.getObjValAs? (List Nat) "prover")
  let n := hints.length
  unless pub.length = 98 ∧ prv.length = 97 + (n + 1) * hintW ∧ roots.length = 32 * TK do
    throw (IO.userError s!"chunk {i}: {pub.length} public, {prv.length} prover (want 98, {97 + (n + 1) * hintW})")
  IO.FS.createDirAll "slice-k2/out"
  IO.FS.writeFile s!"slice-k2/out/k2-input-{tag}{i}.json"
    ((Json.mkObj [("public", toJson pub), ("prover", toJson prv)]).compress ++ "\n")
  exportK2 m cap c i cutIn (hints.headD [] ++ roots) s!"slice-k2/out/k2-{tag}{i}.rs"
  IO.println s!"chunk {i} of {c}: {n} positions; slice-k2/out/k2-{i}.rs and k2-input-{i}.json written"

set_option maxHeartbeats 0 in
#eval main'
