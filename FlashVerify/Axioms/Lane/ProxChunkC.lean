import FlashVerify.Lane.Prox.K12Boundary
import FlashVerify.Lane.Prox.K12Chunk
import FlashVerify.Lane.Prox.K12ChunkCarry
import FlashVerify.Lane.Prox.K12ChunkStageRel

/-! Axiom audit: Gate A2 (Lead 5 ruling 191). `K12Boundary` ported onto main from `prox/k12c-land` (`split`
without `hinj`, `split_inj`, `rel_read`; field `dest`) and its three importers `K12Chunk`, `K12ChunkCarry`,
`K12ChunkStageRel`. Full names; 21 public theorems (21/21 match k12c-land's aggregator by name).
Touched by Prox (8) prox8-ctx (rulings 252 Q2, 261): `K12ChunkValueLaw.Cells` gained the `RunCtxH` handle, and
`K12Chunk` imports it, so this file is in the gate to rebuild `K12Chunk` (a reverse dependent no other changed module
imports). -/

#print axioms FlashVerify.Lane.Prox.K12Boundary.array_head_rest
#print axioms FlashVerify.Lane.Prox.K12Boundary.split_inj
#print axioms FlashVerify.Lane.Prox.K12Boundary.rel_read
#print axioms FlashVerify.Lane.Prox.K12Chunk.entry_digest
#print axioms FlashVerify.Lane.Prox.K12Chunk.exit_digest
#print axioms FlashVerify.Lane.Prox.K12Chunk.cut_cells_pinned
#print axioms FlashVerify.Lane.Prox.K12Chunk.front_step
#print axioms FlashVerify.Lane.Prox.K12Chunk.whole_step
#print axioms FlashVerify.Lane.Prox.K12ChunkCarry.split_inj
#print axioms FlashVerify.Lane.Prox.K12ChunkCarry.rel_of_core_handle
#print axioms FlashVerify.Lane.Prox.K12ChunkCarry.canonical_afterJoin
#print axioms FlashVerify.Lane.Prox.K12ChunkCarry.rel_core
#print axioms FlashVerify.Lane.Prox.K12ChunkCarry.rel_read
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.handles_unique
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.storeOrder
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.transport
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.represent
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.read_view
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.read_delta
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.read_d0
#print axioms FlashVerify.Lane.Prox.K12ChunkStageRel.frame
