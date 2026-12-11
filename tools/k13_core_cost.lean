import FlashVerify.Lane.Batch.K13Cost
import FlashVerify.Lane.Batch.K13ValueCore

/-! Opening census. Synthetic states test the serializer's actual size; these
are deliberately not called stored proof/key measurements. No hash is run. -/

open FlashVerify.Lane.Batch FlashVerify.Contract FlashVerify.Serial

def emptyRows (n : Nat) : K13Seq.ProofPart :=
  ({ groups := #[{ code := 0, rows := (List.replicate n ({} : OnBytes.Row)).toArray }] },
    {}, 0, none, .between)

def emptyKeyRows (n : Nat) : K13Seq.KeyPart :=
  let s := VerifiableInference.Desc.Key.chainStart {} ()
  K13Seq.keyPart { s with d := { s.d with st := (emptyRows n).1 } }

#eval show IO Unit from do
  let mut lines := #["K13 opening costs (synthetic serializer census; no proving run)"]
  for n in [0, 100, 2000, 3295] do
    let p := emptyRows n
    let cs := K13Cost.cells p
    let calls := K13Cost.proofOpening p
    lines := lines.push s!"empty group rows={n}: cells={cs}; preimageBytes={8 * cs}; \
      openingCalls={calls}; openingPlusRehash={2 * calls}"
    let q := emptyKeyRows n
    let keyCells := K13Cost.cells q
    let keyCalls := K13Cost.keyOpening q
    lines := lines.push s!"key empty group rows={n}: cells={keyCells}; preimageBytes={8 * keyCells}; \
      openingCalls={keyCalls}; openingPlusRehash={2 * keyCalls}"
  for n in [57, 120, 15998, 15999] do
    lines := lines.push s!"values-only payload={n}: preimageBytes={8 * n}; \
      openingCalls={K13Cost.compressions n}; openingPlusRehash={2 * K13Cost.compressions n}"
  let result := String.intercalate "\n" lines.toList ++ "\n"
  IO.FS.writeFile "../out/k13-turn6-cost.txt" result
  IO.print result

#print axioms FlashVerify.Lane.Batch.K13Cost.old_over_budget
#print axioms FlashVerify.Lane.Batch.K13Cost.budget_iff
#print axioms FlashVerify.Lane.Batch.K13ValueCore.hash_calls
