import FlashVerify.Gadgets.Lookups
import Clean.Gadgets.Addition8.Addition8FullCarry

/-!
# One byte of addition with carry, channel lookup

`Gadgets.Addition8FullCarry.main` with the legacy `lookup ByteTable z` replaced by a pull from the
`bytes` channel lookup. Inputs, outputs and constraint order are unchanged.
-/

namespace FlashVerify.Add8
open Gadgets.Addition8FullCarry (Inputs Outputs)

variable {p : ℕ} [Fact p.Prime] [p_large_enough : Fact (p > 2^16 + 2^8)]

def main (input : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let z ← witness ((input.x + input.y + input.carryIn).val % 256).toField
  bytes.channel.pull z
  let carryOut ← witness ((input.x + input.y + input.carryIn).val / 256).toField
  assertBool carryOut
  assertZero (input.x + input.y + input.carryIn - z - carryOut * 256)
  return { z, carryOut }

end FlashVerify.Add8
