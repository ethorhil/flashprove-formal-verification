
import Clean.Backends.Plonky3.Print
import Clean.Examples.OpcodeVm.Ensemble
import Clean.Utils.Primes

section

def main : IO Unit := do
  match Backends.Plonky3.Print.ensembleToRust
      (OpcodeVm.formalEnsemble (p := pBabybear) OpcodeVm.exampleProgram
        OpcodeVm.exampleProgram_length) 1000 with
  | .ok rust => IO.print rust
  | .error error => throw (IO.userError error)
