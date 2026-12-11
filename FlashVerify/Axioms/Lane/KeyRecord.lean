import FlashVerify.Serial.KeyRecord

/-! Axiom audit for `Serial/KeyRecord.lean` (the key arm's chain-1 record behind one handle, ruling 250 B-key),
Composition (3), step 4.6.

A focused audit on the `Cut353.lean` pattern: its import closure is `KeyRecord`'s. Not imported by
`FlashVerify/Axioms.lean` (a shared file); the integrator may add it there. -/

#print axioms FlashVerify.Serial.KeyRecord.keyParting
#print axioms FlashVerify.Serial.KeyRecord.keyRelH
#print axioms FlashVerify.Serial.KeyRecord.keyRelH_core
#print axioms FlashVerify.Serial.KeyRecord.keyRelH_unique
#print axioms FlashVerify.Serial.KeyRecord.keySplit
#print axioms FlashVerify.Serial.KeyRecord.keyCb_inj
#print axioms FlashVerify.Serial.KeyRecord.keyRelHS
#print axioms FlashVerify.Serial.KeyRecord.keyRelHS_core
