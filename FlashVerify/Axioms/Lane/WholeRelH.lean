import FlashVerify.Serial.WholeRelH

/-! Axiom audit for `Serial/WholeRelH.lean` (the core behind one handle, ruling 126), Front 4.4, step 4.6.

A focused audit on the `Cut353.lean` pattern: its import closure is `WholeRelH`'s. Not imported by
`FlashVerify/Axioms.lean` (a shared file); the integrator may add it there. -/

#print axioms FlashVerify.Serial.wholeRelH
#print axioms FlashVerify.Serial.wholeRelH_core
#print axioms FlashVerify.Serial.wholeRelH_core_eq
#print axioms FlashVerify.Serial.wholeRelH_inv
#print axioms FlashVerify.Serial.wholeRelH_read
#print axioms FlashVerify.Serial.wholeRelH_unique
#print axioms FlashVerify.Serial.wholeRelH_frame
#print axioms FlashVerify.Serial.firstRelH
#print axioms FlashVerify.Serial.firstRelH_core
