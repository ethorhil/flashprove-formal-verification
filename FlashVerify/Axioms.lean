import FlashVerify.Axioms.Base
import FlashVerify.Axioms.Contract
import FlashVerify.Axioms.RunStack
import FlashVerify.Axioms.Boundary
import FlashVerify.Axioms.Census
import FlashVerify.Axioms.Compose
import FlashVerify.Axioms.Front
import FlashVerify.Axioms.Pilot
import FlashVerify.Axioms.State
import FlashVerify.Axioms.Lane.Encoding
import FlashVerify.Axioms.Lane.Lookup
import FlashVerify.Axioms.Lane.Layers
import FlashVerify.Axioms.Lane.Head
import FlashVerify.Axioms.Lane.Batch
import FlashVerify.Axioms.Lane.BatchQ
import FlashVerify.Axioms.Lane.Prox
import FlashVerify.Axioms.Lane.ProxStorage
import FlashVerify.Axioms.Lane.ArmTies
import FlashVerify.Axioms.Lane.KeyRecord
import FlashVerify.Axioms.Lane.RunFacts
import FlashVerify.Axioms.Lane.ClaimFrame

/-!
# Axiom audit

FlashProve's library allows only `propext`, `Classical.choice` and `Quot.sound`. `lake build` builds
this module, so one build prints every audited theorem's axioms. The `#print axioms` lines live in
`FlashVerify/Axioms/*.lean`, one file per area; each step-4.6 lane edits only its own
`FlashVerify/Axioms/Lane/<Lane>.lean` (orchestration S6), never this file.
-/
