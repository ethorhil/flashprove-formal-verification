import FlashVerify.Lane.Prox.K12ChunkSoundG

/-! Axiom audit for the guarded twin of `K12Chunk.chunkSoundR` over Gate C's `seqGR`
(`FlashVerify.Lane.Prox.K12ChunkSoundG`, rulings 188 Q1 and 252) and its wiring into Gate C's `hK`.
Full names only. The words-only `seqW` lemmas (`readPartW_some`, `stepW_some`, `stepW_base`,
`runFromW_base`, `segment_base`, `partsWords_of_runFrom`, `partsWords_of_segment`, `flatten_cons`,
`wholeWords_of_segment`, `stepViewW`) were deleted with `seqW` (ruling 252: one guard); their lines
are removed because the theorems no longer exist (grep of `FlashVerify/Axioms/**`: no other copy). -/

#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.stepGR_some
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.stepGR_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.runFromGR_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.segmentGR_base
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.partsWords_of_runFromGR
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.partsWords_of_segmentGR
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.wordsOK_flatten
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.wholeWords_of_segmentGR
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.whole_of_segmentGR
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.stEquivR_equivalence
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.stepViewGR
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.stepViewGRV
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.relVG
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.relVG_order
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.relVG_closed
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.chunkFwdRG
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.chunkSoundRG
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.TwinChunk.ens
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.hK_of_twin
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.k12Duty₁_sound_twin
#print axioms FlashVerify.Lane.Prox.K12ChunkSoundG.k12Duty₁_sound_ctx
