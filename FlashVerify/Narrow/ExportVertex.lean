import FlashVerify.Narrow.Vertex
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
`export_narrow N`: print the Rust AIR and witness program of the narrow vertex ensemble
(`Narrow.NVertex.ensemble`: vertex, blake2b_f, blake2b_g, xor64, bytes, byte_xor) for `N` public
tuples over Goldilocks, through CLean's lowering and Plonky3 printer.
-/

open FlashVerify.Narrow.NVertex

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

def main (args : List String) : IO Unit := do
  let n := (args.headD "103").toNat!
  match Backends.lower (ensemble (p := Code.pGold) n) 4000000000 with
  | .ok program => IO.print (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")
