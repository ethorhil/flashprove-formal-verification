import FlashVerify.Contract.RunFacts
import FlashVerify.Contract.RunKeep
import FlashVerify.Contract.JoinTable

/-! Axiom audit for `Contract/RunFacts.lean` (the run's phase spans over `Q`, rulings 260/264, step 1),
Composition (3), step 4.6.

A focused audit on the `Cut353.lean` pattern: its import closure is `RunFacts`'s. Not imported by
`FlashVerify/Axioms.lean` (a shared file); the integrator may add it there. -/

#print axioms FlashVerify.Front.RunSt.Slot.armStep_inPhase
#print axioms FlashVerify.Front.RunSt.step_of_segment_one
#print axioms FlashVerify.Front.RunSt.phaseSpanOf
#print axioms FlashVerify.Front.RunSt.phaseSpanOfId
#print axioms FlashVerify.Front.RunSt.phaseSpanKey
#print axioms FlashVerify.Front.RunSt.phaseSpanLink
#print axioms FlashVerify.Front.RunSt.phaseSpanProof
#print axioms FlashVerify.Front.RunSt.phaseSpanProof_one_P
#print axioms FlashVerify.Front.RunSt.phaseSpanProof_one_live

-- step 2 (Composition (4)): posAt read backwards, the span family, phaseAt_of_inv
#print axioms FlashVerify.Front.RunSt.Layout.keyLo
#print axioms FlashVerify.Front.RunSt.Layout.keyHi
#print axioms FlashVerify.Front.RunSt.Layout.proofLo
#print axioms FlashVerify.Front.RunSt.Layout.proofHi
#print axioms FlashVerify.Front.RunSt.Layout.PosSpan
#print axioms FlashVerify.Front.RunSt.Layout.posAt_gt_fin
#print axioms FlashVerify.Front.RunSt.Layout.posAt_spec
#print axioms FlashVerify.Front.RunSt.Layout.posAt_key_span
#print axioms FlashVerify.Front.RunSt.Layout.posAt_link_span
#print axioms FlashVerify.Front.RunSt.Layout.posAt_proof_span
#print axioms FlashVerify.Front.RunSt.SpanIds
#print axioms FlashVerify.Front.RunSt.phaseSpanAt
#print axioms FlashVerify.Front.RunSt.phaseSpans
#print axioms FlashVerify.Front.RunSt.phaseAt_of_inv
#print axioms FlashVerify.Front.RunSt.phaseAt_of_inv_sum
#print axioms FlashVerify.Front.RunSt.spanIds_qSteps

-- steps 3-4 (Composition (4)): lifted chain families, the run family
#print axioms FlashVerify.Front.RunSt.Layout.proofEnd
#print axioms FlashVerify.Front.RunSt.Layout.keyHi_eq
#print axioms FlashVerify.Front.RunSt.Layout.proofHi_eq
#print axioms FlashVerify.Front.RunSt.ChainPos
#print axioms FlashVerify.Front.RunSt.ChainPos.trivial
#print axioms FlashVerify.Front.RunSt.liftR
#print axioms FlashVerify.Front.RunSt.chainFacts
#print axioms FlashVerify.Front.RunSt.inv_chainFacts
#print axioms FlashVerify.Front.RunSt.chainFacts_key
#print axioms FlashVerify.Front.RunSt.chainFacts_link
#print axioms FlashVerify.Front.RunSt.chainFacts_proof
#print axioms FlashVerify.Front.RunSt.chainFacts_keyEnd
#print axioms FlashVerify.Front.RunSt.chainFacts_linkEnd
#print axioms FlashVerify.Front.RunSt.chainFacts_proofEnd
#print axioms FlashVerify.Front.RunSt.runFacts
#print axioms FlashVerify.Front.RunSt.inv_runFacts
#print axioms FlashVerify.Front.RunSt.phaseAt_of_runFacts
#print axioms FlashVerify.Front.RunSt.chainFacts_of_runFacts

-- step 5 (Composition (4)): Contract/RunKeep.lean, keepOf and the block keepers
#print axioms FlashVerify.Front.RunSt.Slot.armStep_eq_some
#print axioms FlashVerify.Front.RunSt.lensKey_get
#print axioms FlashVerify.Front.RunSt.lensProof_get
#print axioms FlashVerify.Front.RunSt.keepOf
#print axioms FlashVerify.Front.RunSt.QFrameData.ofLocal
#print axioms FlashVerify.Front.RunSt.QFrameData.ofLocal_keep
#print axioms FlashVerify.Front.RunSt.keepOf_key_step
#print axioms FlashVerify.Front.RunSt.keepOf_link_step
#print axioms FlashVerify.Front.RunSt.keepOf_proof_step
#print axioms FlashVerify.Front.RunSt.keeps_key_block
#print axioms FlashVerify.Front.RunSt.keeps_link_block
#print axioms FlashVerify.Front.RunSt.keeps_proof_block

-- step 5-6 (Composition (4)): block makers and the identity positions, Contract/RunKeep.lean
#print axioms FlashVerify.Front.RunSt.IsBnd
#print axioms FlashVerify.Front.RunSt.phaseSpanAt_made
#print axioms FlashVerify.Front.RunSt.makesFor_phaseSpans_block
#print axioms FlashVerify.Front.RunSt.key_step_parts
#print axioms FlashVerify.Front.RunSt.link_step_parts
#print axioms FlashVerify.Front.RunSt.proof_step_parts
#print axioms FlashVerify.Front.RunSt.liftR_off_key
#print axioms FlashVerify.Front.RunSt.liftR_off_link
#print axioms FlashVerify.Front.RunSt.liftR_off_proof
#print axioms FlashVerify.Front.RunSt.makes_key_block
#print axioms FlashVerify.Front.RunSt.makes_link_block
#print axioms FlashVerify.Front.RunSt.makes_proof_block
#print axioms FlashVerify.Front.RunSt.makesFor_phaseSpans_none
#print axioms FlashVerify.Front.RunSt.phaseSpanAt_made_ne
#print axioms FlashVerify.Front.RunSt.liftR_lb_of_lE
#print axioms FlashVerify.Front.RunSt.liftR_total_of_fin
#print axioms FlashVerify.Front.RunSt.keeps_id
#print axioms FlashVerify.Front.RunSt.makes_lE
#print axioms FlashVerify.Front.RunSt.makes_fin

-- the join table (Composition (4), rulings 166/230): Contract/JoinTable.lean
#print axioms FlashVerify.Contract.JoinB.Meets.ofBreaksFrom
#print axioms FlashVerify.Contract.JoinB.Meets.ofBreaks
#print axioms FlashVerify.Contract.JoinB.joinTable
#print axioms FlashVerify.Front.RunSt.meets_run
#print axioms FlashVerify.Front.RunSt.meets_run_unit

-- the front (Composition (4)): Contract/RunKeep.lean
#print axioms FlashVerify.Front.RunSt.inv_runFacts_one
