import FlashVerify.Slice.Ensemble
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
`export_vertex N`: print the Rust AIR and witness program of the vertex ensemble for `N` public
tuples over Goldilocks, through CLean's own lowering and Plonky3 printer. Goldilocks primality is
FlashProve's `Code.pGold_prime` (Lucas test, no `native_decide`).
-/

open FlashVerify.Slice

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩

def main (args : List String) : IO Unit := do
  let n := (args.headD "103").toNat!
  match Backends.lower (ensemble (p := Code.pGold) n) 4000000000 with
  | .ok program => IO.print (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")
