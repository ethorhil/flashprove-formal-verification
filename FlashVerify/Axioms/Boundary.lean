import FlashVerify.Contract.QBoundary

/-!
# Audit: the boundary-duty template (Composition, ruling 185)

`Contract/QBoundary.lean`: `Duty.boundary`, its cut-equation form, its span lemma, and the six per-boundary
constructors over the run frame `qB`. Each must print only `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms FlashVerify.Contract.JoinB.Duty.boundary
#print axioms FlashVerify.Contract.JoinB.Duty.boundaryAt
#print axioms FlashVerify.Contract.JoinB.boundary_span
#print axioms FlashVerify.Front.RunSt.QFrameData.tc12Duty
#print axioms FlashVerify.Front.RunSt.QFrameData.tc23Duty
#print axioms FlashVerify.Front.RunSt.QFrameData.tlDuty
#print axioms FlashVerify.Front.RunSt.QFrameData.lbDuty
#print axioms FlashVerify.Front.RunSt.QFrameData.c12Duty
#print axioms FlashVerify.Front.RunSt.QFrameData.c23Duty

-- the proof-side duties on the concrete steps of Front/BndSteps (ruling 186)
#print axioms FlashVerify.Contract.JoinB.segment_one_of_step
#print axioms FlashVerify.Contract.JoinB.Duty.boundaryStep
#print axioms FlashVerify.Front.RunSt.QFrameData.bnd_segment
#print axioms FlashVerify.Front.RunSt.QFrameData.lbDutyOfStep
#print axioms FlashVerify.Front.RunSt.QFrameData.c12DutyOfStep
#print axioms FlashVerify.Front.RunSt.QFrameData.c23DutyOfStep

-- any boundary on any step function, and the key side on its (not yet concrete) steps
#print axioms FlashVerify.Front.RunSt.QFrameData.bndDutyOfStep
#print axioms FlashVerify.Front.RunSt.QFrameData.tc12DutyOfStep
#print axioms FlashVerify.Front.RunSt.QFrameData.tc23DutyOfStep
#print axioms FlashVerify.Front.RunSt.QFrameData.tlDutyOfStep

-- the six duties on Q with its concrete boundary steps (Bnd.qSteps): instantiation discharged
#print axioms FlashVerify.Front.RunSt.QFrameData.tc12DutyQ
#print axioms FlashVerify.Front.RunSt.QFrameData.tc23DutyQ
#print axioms FlashVerify.Front.RunSt.QFrameData.tlDutyQ
#print axioms FlashVerify.Front.RunSt.QFrameData.lbDutyQ
#print axioms FlashVerify.Front.RunSt.QFrameData.c12DutyQ
#print axioms FlashVerify.Front.RunSt.QFrameData.c23DutyQ
