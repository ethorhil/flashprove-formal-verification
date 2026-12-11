import FlashVerify.Field.E3
import Lean.Data.Json

/- Runtime layout measurement of existing arithmetic kernels, not a proof
of their callers, routes, exponentiation, or the complete K8 tests. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
open FlashVerify.E3 Lean

def main : IO Unit := do
  let mul := mulMain (varFromOffset Pair 0)
  let madd := maddMain (varFromOffset Triple 0)
  let inv := invMain (varFromOffset Ext 0)
  let mut rows : Array Json := #[]
  for (name, width, locals, ops) in
      [("mul", 6, mul.localLength, (mul.operations 6).toFlat),
       ("madd", 9, madd.localLength, (madd.operations 9).toFlat),
       ("inverse", 3, inv.localLength, (inv.operations 3).toFlat)] do
    let cs := FlatOperation.constraints ops
    unless cs.all (fun c => c.degreeBound ≤ 3) &&
        (FlatOperation.interactions ops).isEmpty do
      throw (IO.userError s!"kernel degree/channel regression: {name}")
    rows := rows.push (Json.mkObj [("name", toJson name),
      ("inputs", toJson width), ("locals", toJson locals),
      ("main_width", toJson (width+locals)), ("constraints", toJson cs.length)])
  IO.FS.writeFile "fixtures/k8/kernel-layout.json" ((toJson rows).compress ++ "\n")
  IO.println (toJson rows).compress
