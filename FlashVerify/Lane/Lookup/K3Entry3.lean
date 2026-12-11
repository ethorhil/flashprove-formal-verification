import FlashVerify.Lane.Lookup.K3LaySeat
import FlashVerify.Lane.Lookup.K3LayRoom

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `Entry3`, K3-lay's entry condition (split out of `K3LayOwes`)

`K3ExitNs` needs `Entry3` and `K3LayOwes.fromK3Lay6_of_decide` needs `K3ExitNs.exit_ns` (to discharge
`FromK3Lay6.ns`), so the structure lives here, upstream of both, under the same name
`FlashVerify.Lane.Lookup.K3LayOwes.Entry3`.
-/

namespace FlashVerify.Lane.Lookup.K3LayOwes

open VerifiableInference.Desc.First (S)

/-- **K3-lay's entry, on the record before the decide** (both class (b)):
* `reply`: a next token was heard (`out.reply`), laid at the head link's first place by the reply
  block and carried by every block up to K3 (belongs to the reply block's exit + carries, Head/Batch);
* `left`: the ledger at K3's seat is the link's opened ledger `LeftQ p3.ns` (belongs to the chunk that
  opens segment 24's link, Layers/Batch; upstream has `opened_leftQ` only for links `< 24`). -/
structure Entry3 (p3 : VerifiableInference.Desc.First.Look.P) (s : S) : Prop where
  reply : s.out.reply.isSome = true
  left : ∀ F, s.fork? = some F → VerifiableInference.OnPublicFiles.LeftQ p3.ns F

end FlashVerify.Lane.Lookup.K3LayOwes
