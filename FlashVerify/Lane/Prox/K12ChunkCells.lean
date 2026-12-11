import FlashVerify.Contract.Blob
import FlashVerify.Lane.Head.RoundChannel.Spec
import FlashVerify.Field.E3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! K12-C's physical cell blocks. Kept separate from the assembly so the
compact contract-18 relation can use the very same authenticated layout. -/
namespace FlashVerify.Lane.Prox.K12Chunk

open FlashVerify.Contract
open FlashVerify.E3 (Ext)

namespace RC
export FlashVerify.Lane.Head.RoundChannel (CarryCut)
end RC

/-- Encoding SW-0g's HistB cell block, with its public parameter width. -/
structure HistCells (width : Nat) (F : Type) where
  values : Vector F width
deriving ProvableStruct

/-- Metadata of CutCore. No raw form or dense mask vector is stored here. -/
structure CoreCells (layoutWidth keptCount : Nat) (F : Type) where
  g : F
  dest : F
  maskPresent : F
  maskId : F
  roots : F
  code : F
  maskCode : F
  layout : Vector F layoutWidth
  masks : F
  fresh : F
  keptIds : Vector F keptCount
  keptRows : F
  target : Ext F
deriving ProvableStruct

/-- Cut core, earlier-link and stage histories, own/taken roots and d[0]. -/
structure CutCells (layoutWidth keptCount histWidth stageWidth rootCount takenCount : Nat)
    (F : Type) where
  core : CoreCells layoutWidth keptCount F
  HistB : HistCells histWidth F
  stages : HistCells stageWidth F
  carry : RC.CarryCut rootCount F
  taken : Vector (Digest32 F) takenCount
  d0 : Digest32 F
deriving ProvableStruct

/-- Contract 17 also retains the K10 Delta handles, in public link order.
They supplement the single d[0] blob; no raw-form storage is introduced. -/
abbrev StageCells (layoutWidth keptCount histWidth stageWidth rootCount takenCount links : Nat) :=
  ProvablePair (CutCells layoutWidth keptCount histWidth stageWidth rootCount takenCount)
    (ProvableVector Digest32 links)

namespace StageCells
def cut {lw kc hw sw rc tc links : Nat} {F : Type}
    (x : StageCells lw kc hw sw rc tc links F) : CutCells lw kc hw sw rc tc F := x.1
def delta {lw kc hw sw rc tc links : Nat} {F : Type}
    (x : StageCells lw kc hw sw rc tc links F) : Vector (Digest32 F) links := x.2
end StageCells

end FlashVerify.Lane.Prox.K12Chunk
