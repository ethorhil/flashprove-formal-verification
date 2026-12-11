import FlashVerify.Lane.Head.MerkleGrid.ForestExport
import FlashVerify.Lane.Head.MerkleGrid.VertexBlake
import FlashVerify.Arm.Forest

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Bridge: Head's `forestSide` gives the arm ties' `ForestSideL`

`FlashVerify.Arm.Forest` restates Head's `PathOK` as `PathOKA` and `ForestSide` at one carrier `L`
as `ForestSideL L Coll`. This file shows the two restatements are Head's own, so the arm ties can
use `forestSide hB` directly.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open TypedOracleCompiler.Iop TypedOracleCompiler.Compile.Batch Rom
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout

/-- The arm's `PathOKA` is Head's `PathOK` (same body). -/
theorem pathOKA_eq : FlashVerify.Arm.Forest.PathOKA = PathOK := rfl

/-- **Head's `forestSide` at the arm's carrier**: `ForestSideL L Coll` from the vertex-collision
reduction `hB`. -/
theorem forestSideL_of_head {Coll : Prop} (hB : ∀ c : ByteArray, VertexCollision c → Coll)
    {I X : Type} (L : BatchProtocolWithLeafBody I X) :
    FlashVerify.Arm.Forest.ForestSideL L Coll :=
  fun Fo cfg root d sl => forestSide hB Fo cfg root d sl

/-- **The arm ties' `hS` at the contract's disjunct, premise-free**: `vertexCollision_blake2b`
discharges `forestSideL_of_head`'s `hB`, so `ForestSideL L Blake2bCollision` holds for every
carrier with no hash-bridge hypothesis left. -/
theorem forestSideL_blake2b {I X : Type} (L : BatchProtocolWithLeafBody I X) :
    FlashVerify.Arm.Forest.ForestSideL L FlashVerify.Contract.Blake2bCollision :=
  forestSideL_of_head (fun _ => vertexCollision_blake2b) L

end FlashVerify.Lane.Head.MerkleGrid
