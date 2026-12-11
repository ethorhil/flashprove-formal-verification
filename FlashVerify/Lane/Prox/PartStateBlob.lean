import FlashVerify.Lane.Prox.PartState
import FlashVerify.Contract.Blob

/-! The cut/blob adapter is separate so record arithmetic does not import the
full verifier statement through `Contract.Blob`. -/

namespace FlashVerify.Lane.Prox.PartState

open FlashVerify.E3

/-- The dense payload is stored once as a blob, with a caller-selected hash.
This does not claim that an opening circuit has been installed. -/
def denseBlob (n : Nat) : Contract.Ledger.BlobFor (Vector (Ext (F P)) n) :=
  Contract.Ledger.BlobFor.ofProvable (ProvableVector Ext n)

theorem dense_eq_or_collision (n : Nat) (H : Contract.CutHashI)
    (x y : Vector (Ext (F P)) n)
    (h : (denseBlob n).handle H x = (denseBlob n).handle H y) :
    x = y ∨ H.Collision := (denseBlob n).eq_or_collision H h

end FlashVerify.Lane.Prox.PartState
