
import Clean.Backends.Plonky3.Print
import Clean.Examples.FemtoCairo.FlatAir
import Clean.Examples.FemtoCairo.FlatAirTestData
import Clean.Utils.Primes

section

open Examples.FemtoCairo
open Examples.FemtoCairo.Types
open Examples.FemtoCairo.FlatAirTestData

def main : IO Unit := do
  let ens := FlatAir.formalEnsemble testProgram testProgram_valid memorySize_lt
  match Backends.Plonky3.Print.ensembleToRust ens 1000 with
  | .ok rust => IO.print rust
  | .error error => throw (IO.userError error)
