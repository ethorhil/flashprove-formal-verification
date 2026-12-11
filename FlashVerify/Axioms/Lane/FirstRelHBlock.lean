import FlashVerify.Serial.FirstRelHBlock

/-! Axiom audit for `Serial/FirstRelHBlock.lean` (relF's lemmas on `firstRelH`, rulings 214 and 218),
Front 4.4 (4), step (1).

A focused audit on the `Cut353.lean` pattern: its import closure is `FirstRelHBlock`'s. Not imported by
`FlashVerify/Axioms.lean` (a shared file); the integrator may add it there. -/

#print axioms FlashVerify.Serial.firstRelH_core_eq
#print axioms FlashVerify.Serial.firstRelH_read
#print axioms FlashVerify.Serial.firstRelH_inv
#print axioms FlashVerify.Serial.firstRelH_unique
#print axioms FlashVerify.Serial.firstRelH_frame
#print axioms FlashVerify.Serial.firstRelH_frame_move
#print axioms FlashVerify.Serial.firstRelH_putRec
#print axioms FlashVerify.Serial.PutRecErasedCore
#print axioms FlashVerify.Serial.firstRelH_putRec_fn
