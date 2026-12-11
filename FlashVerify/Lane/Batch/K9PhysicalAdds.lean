import FlashVerify.Lane.Batch.K9PhysicalSources
import FlashVerify.Lane.Batch.K9UpdateFold
import FlashVerify.Lane.Batch.K9CarrySteps

/-! The nested physical row program at the real upstream batching block. No Adds or
word-level output equality is a premise. The claims callback, its full state effects and its
rest frame remain the producing lanes' interface. This does not instantiate the enclosing
fixed-shape ChunkVm layout or its authenticated-source producer.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9PhysicalAdds

open FlashVerify.Contract FlashVerify.Serial
open VerifiableInference.Desc (Claim)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)

/-- Checked physical word outputs, actual-source bindings and checked guard cells at every
ordered fork give the actual addList return and Adds, with no semantic success premise. -/
theorem addList {f : OnBytes.Model.Fork} {cs : List Claim} (rows : K9NestedWords.Program f cs) :
    VerifiableInference.Desc.K9.addList f cs = .ok (K9AddRows.listWords f cs) ∧
      K9AddRows.Adds f cs rows.result ∧ rows.result = K9AddRows.listWords f cs :=
  rows.sound_words

theorem batch_step (p : VerifiableInference.Desc.K9.Where) (ft : Nat)
    {s : S} {a : K9Seq.Part} (ha : atS.get? s = some a)
    (i : K9Batch.DrawIn (F P)) (o : K9Batch.DrawCells (F P))
    (hr : K9Batch.Rel i.st a) (hs : K9Batch.Spec p.rows i o)
    (claims : S → Except String (List Claim × S)) {t : S} {b : K9Seq.Part}
    {cs : List Claim}
    (hc : claims (atS.set s (K9Batch.drawPart p.rows (K9Batch.eOf i.chi) a)) = .ok (cs, t))
    (hb : atS.get? t = some b) (rows : K9NestedWords.Program b.F cs)
    (ht : firstRest t = firstRest s) :
    blockStep ft (VerifiableInference.Desc.K9.batch atS p claims) s ([K9Batch.viewOf i.chi], []) =
      some (atS.set t { b with F := rows.result }) ∧
      firstRest (atS.set t { b with F := rows.result }) = firstRest s :=
  K9CarrySteps.batch_step p ft ha i o hr hs claims hc hb rows.sound.2 ht

end FlashVerify.Lane.Batch.K9PhysicalAdds
