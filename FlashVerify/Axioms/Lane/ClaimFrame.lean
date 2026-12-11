import FlashVerify.Serial.ClaimFrame

/-! Axiom audit for `Serial/ClaimFrame.lean` (L1/L2/L3: how a chain-1 step carries `ClaimTie`; Lead 7 ruling 312),
Composition (4), step 4.6. A focused audit on the `Cut353.lean` pattern; not imported by `FlashVerify/Axioms.lean`
(a shared file): the integrator adds it there when `ClaimFrame` lands with its first citer. -/

#print axioms FlashVerify.Serial.ValueLaw.ClaimFrame
#print axioms FlashVerify.Serial.ValueLaw.claimTie_frame
#print axioms FlashVerify.Serial.ValueLaw.claimFrame_refl
#print axioms FlashVerify.Serial.ValueLaw.claimFrame_trans
#print axioms FlashVerify.Serial.ValueLaw.ClaimView
#print axioms FlashVerify.Serial.ValueLaw.frame_of_view
#print axioms FlashVerify.Serial.ValueLaw.ClaimStep
#print axioms FlashVerify.Serial.ValueLaw.claimTie_step
#print axioms FlashVerify.Serial.ValueLaw.claimStep_of_frame
