import FlashVerify.Merkle.ForestGen
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
`export_forest`: print the Rust AIR and witness program of the forest ensemble with witness
generation (`ForestGen.ensembleFTG`) for a small forest: N = 2 slots, a = 3 position bits,
depth d = 3, T = 1 tree, over Goldilocks.

Public input (`OMsgFT 2 3 1`, 134 cells, in this order): cfg (32 bytes), each slot's position as 3
bits (low first), each slot's leaf digest (32 bytes), the tree's root (32 bytes).
Prover input (hint table `walk`, 3 * 2 rows of 64 cells): row t * 2 + k = slot k's value at level t
(32 bytes) then its sibling's value at level t (32 bytes), t = 0 (leaves) … 2.
-/

open FlashVerify.Merkle.ForestGen

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩

def main (_args : List String) : IO Unit := do
  match Backends.lower (ensembleFTG (p := Code.pGold) (N := 2) (a := 3) (T := 1) 3 (by norm_num)
      (by rw [Code.pGold_eq]; norm_num) (by rw [Code.pGold_eq]; norm_num)) 4000000000 with
  | .ok program => IO.print (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")
