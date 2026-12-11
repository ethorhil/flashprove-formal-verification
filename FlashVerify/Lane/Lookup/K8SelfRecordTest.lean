import FlashVerify.Lane.Lookup.K8SelfTest
import Johnson.Desc.First.TailClaims.Equations
import Johnson.Desc.First.Batch.Add
import OnBytes.Model.TestTailRun

namespace FlashVerify.Lane.Lookup.K8Claims.Self.Test
open FlashVerify.E3 OnBytes OnBytes.Model
open VerifiableInference.Desc.First.TailClaims
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option stderrAsMessages false

def runRecord : IO Unit := do
  IO.eprintln "synthetic self-test: starting"
  let (tl0, F0) ← must TestTailRun.planned
  let tl := TestTailRun.afterMessages tl0
  let F := TestTailRun.afterDraw tl0 F0
  let g := TestTailRun.heard false tl0
  let pre := g.rows.toList.map fun a => ({ form := a } : VerifiableInference.Desc.Claim)
  let generated ← must (equations (F.nClaim + pre.length) tl (TestTailRun.funs false) F)
  let G ← must (VerifiableInference.Desc.K9.addList generated.2.1 (pre ++ generated.2.2))
  let kept := { generated.1 with lsTail := G.LS.extract generated.1.slotA generated.1.slotB }
  let (b, n) ← testRecord kept #[0,0,4] G
  IO.println s!"Self-test record PASS: upstream synthetic claims/add/selfTest; {b} batches; {n} constraint negatives."

#eval runRecord
end FlashVerify.Lane.Lookup.K8Claims.Self.Test
