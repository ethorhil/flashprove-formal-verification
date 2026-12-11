import FlashVerify.Narrow.TestExport
import Clean.Backends.Plonky3.Print
import Code.Field

/-! `export_g N`: print the Rust AIR of the G-chip test ensemble (`Narrow.TestExport.ensemble`) for
`N` public G facts over Goldilocks (measurement only). -/

open FlashVerify.Narrow.TestExport

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

def main (args : List String) : IO Unit := do
  let n := (args.headD "4").toNat!
  match Backends.lower (ensemble (p := Code.pGold) n) 4000000000 with
  | .ok program => IO.print (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")
