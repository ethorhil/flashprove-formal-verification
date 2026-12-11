import FlashVerify.Lane.Lookup.K3ChunkExport

/-!
K3-C (MS-1): writes `slice-k3c/out/k3c.rs`: K3C_PLACE=key (default): chunk 0 of `key:c1:l0:p2` cut at
K3C_C (default 512), `K3ChunkExport.exportKey`; K3C_PLACE=proof: the whole `proof:c1:l0:p2`,
`exportProof`. Run from the repo root: `lake env lean --tstack=262144 tools/k3_chunk_export.lean`.
-/

open FlashVerify.Lane.Lookup.K3ChunkExport

def main' : IO Unit := do
  let place := (← IO.getEnv "K3C_PLACE").getD "key"
  let c := ((← IO.getEnv "K3C_C").getD "512").toNat!
  IO.FS.createDirAll "slice-k3c/out"
  let t0 ← IO.monoMsNow
  if place == "key" then exportKey c "slice-k3c/out/k3c.rs" else exportProof "slice-k3c/out/k3c.rs"
  IO.println s!"slice-k3c/out/k3c.rs written: {place} (cut {c}) [{(← IO.monoMsNow) - t0} ms]"

set_option maxHeartbeats 0 in
#eval main'
