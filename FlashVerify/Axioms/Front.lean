import FlashVerify.Front.PublicFiles
import FlashVerify.Witness.LeafWriter
import FlashVerify.Witness.Encoder
import FlashVerify.Witness.RecIndex
import FlashVerify.Witness.Chains
import FlashVerify.Front.NonArm
import FlashVerify.Front.Live
import FlashVerify.Front.StartFrame

/-! Axiom audit, step 4.4 front (`Front.*`, `Witness.*`). -/

-- Step 4.4 (front tests, witness encoder, chain cutter)
#print axioms FlashVerify.Front.scopeStored
#print axioms FlashVerify.Front.cOf_size
#print axioms FlashVerify.Front.sevenOf_size
#print axioms FlashVerify.Front.cStoredSize
#print axioms FlashVerify.Front.sevenStoredSize
#print axioms FlashVerify.Front.tiePrem_stored
#print axioms FlashVerify.Front.accept_of_steps_stored
#print axioms FlashVerify.Front.shape_fills
#print axioms FlashVerify.Front.window_T
#print axioms FlashVerify.Front.shape_of_build
#print axioms FlashVerify.Front.stored_shape_of_build
#print axioms FlashVerify.Front.build_at_shape
#print axioms FlashVerify.Witness.undoes_map
#print axioms FlashVerify.Witness.undoes_nat
#print axioms FlashVerify.Witness.undoes_t3
#print axioms FlashVerify.Witness.undoes_itemL
#print axioms FlashVerify.Witness.undoes_rowL
#print axioms FlashVerify.Witness.undoes_treeL
#print axioms FlashVerify.Witness.undoes_roundL
#print axioms FlashVerify.Witness.rdLeaf_wrLeaf
#print axioms FlashVerify.Witness.keyRecOf_parts
#print axioms FlashVerify.Witness.laidOf_parts
#print axioms FlashVerify.Witness.decodeD_toBytes_eq
#print axioms FlashVerify.Witness.made_ok
#print axioms FlashVerify.Witness.frontB_of
#print axioms FlashVerify.Witness.decodeD_toBytes
#print axioms FlashVerify.Witness.decode_encode
#print axioms FlashVerify.Witness.encoder
#print axioms FlashVerify.Witness.witnessWellFormed_of_raw
#print axioms FlashVerify.Witness.exists_bytes
#print axioms FlashVerify.Witness.recIndex_eq_rowNo
#print axioms FlashVerify.Witness.recIndex_vtx
#print axioms FlashVerify.Witness.recOne_arr
#print axioms FlashVerify.Witness.arr_of_recMeans
#print axioms FlashVerify.Witness.recMeans_inj
#print axioms FlashVerify.Witness.map_mapIdx_eq
#print axioms FlashVerify.Witness.chainOf_msgs
#print axioms FlashVerify.Witness.chainsWithAt_msgs
#print axioms FlashVerify.Witness.chainsAreTheReaders
#print axioms FlashVerify.Witness.chainsWithAt_length

/-! Step 4.4 closed at the stored files; L0, L1 (`Front/Live.lean`). -/

#print axioms FlashVerify.Front.planWord_none
#print axioms FlashVerify.Front.liveStored
#print axioms FlashVerify.Front.proofPlanOk
#print axioms FlashVerify.Front.keyPlanOk
#print axioms FlashVerify.Front.tiePrem_stored'
#print axioms FlashVerify.Front.accept_of_steps_stored'
#print axioms FlashVerify.Front.execVerifier_eq
#print axioms FlashVerify.Front.execVerifier_eq_leanVerifier

/-! The first chain's start frame (`Front/StartFrame.lean`, Ledger `WrittenGroupsStart`). -/

#print axioms FlashVerify.Front.s₀_eq
#print axioms FlashVerify.Front.startFrame_eq
#print axioms FlashVerify.Front.writtenGroupsStart
#print axioms FlashVerify.Front.writtenGroups_start
