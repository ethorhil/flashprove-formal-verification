
import Clean.Backends.Plonky3.Print
import Clean.Examples.FibonacciVm.Ensemble
import Clean.Utils.Primes

section

def main : IO Unit := do
  match Backends.Plonky3.Print.ensembleToRust (fibonacciEnsemble (p := pBabybear)) 100000
      with
  | .ok rust => IO.print rust
  | .error error => throw (IO.userError error)
