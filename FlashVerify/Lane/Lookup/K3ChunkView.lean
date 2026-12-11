import FlashVerify.Lane.Lookup.K3Chunk
import FlashVerify.Lane.Lookup.K3LayCourse

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lane Lookup, card K3-C piece 4: the round view a K3-C step row determines

**What this file is for.** K3-C is the **chain half** of link 24's K3-calls block (`placeQ`'s
`roundStep` is upstream's `Fmt.Chain.queryW` at `formatHash`); K3-lay (`layQ`) is the **record
half**, and its witnesses are `Fmt.RoundView`s. `SeqSpec.Segment` quantifies its witnesses
existentially (`Contract/Compose.lean:54`), so two lenses at one offset get **independent**
witnesses and a K3-C segment on its own says nothing about which views `layQ` ate
(`docs/lane-notes/K3-piece4-sizing.md` §1).

The remedy is **not** to match the two witness types but to **derive** the view from the chain
witness, so that the block-local spec's step produces exactly one view per round and `LensDown`
(`Contract/LaneBnd.lean:557`) is dischargeable by construction rather than assumed. This file is
that derivation, at the value level: **`viewOfRow`**, the view a step row's own cells determine, and
the two facts `K3LayCourse` asks of a draw round, `DrawOk` and `DrawsOk`.

**Consumer, named before the fact was proved** (the 14 Nov ruling: a statement whose user binds the
premise as a variable closes nothing): the block-local spec's step for link 24's K3-calls block,
`docs/obligations.md` row *"`Lloc` for link 24's K3-calls block (`p3`)"*. Through it,
`K3LayCourse.course_of_rows`'s `hs.s1`, `.s2`, `.s5`, `.s9` — the four draw stages, whose `Spec`s
are exactly `DrawOk` / `DrawsOk`. **Those premises are not discharged by this file alone**: a
consumer must still know that its window `w` is `[viewOfRow h]`, and supplying that is the step's
job, not this file's.

**Scope.** Draw rounds only — the rounds that send no scalar and draw elements alone. That is what
`roundOf 0 k` means in `DrawOk` / `DrawsOk`, and it is why `hn : sh.n = 0` appears: with no message
words there are no scalars to read, so the view's items are empty and only the draws matter. The
rounds that *do* send scalars are the sumcheck stages, and they need HA-1's composites (blocker 3),
not this file.

`itemsOf` is a local copy of the K5 template (`Lane/Layers/K5GroupHear.lean:53`), deliberately not
imported: a Lookup file importing Layers would pull K5's whole closure into this lane's gate for
four lines. If a third lane wants it, it should move to a shared file rather than be copied again.
-/

namespace FlashVerify.Lane.Lookup.K3ChunkView

open FlashVerify.Contract
open FlashVerify.Narrow (Word)
open OnBytes (E)
open OnBytes.Model (Fork)
open VerifiableInference.Desc.Part.MaskedSum
open VerifiableInference.Desc.First.ProdV (elementsAlone)
open FlashVerify.Lane.Lookup.K3Chunk (Shape RH)
open FlashVerify.Lane.Lookup.K3LayCourse (DrawOk DrawsOk)

/-! ## 1. A message's words as a view's items -/

/-- A message's words as a view's items: triples as `.e`. A local copy of
`Lane/Layers/K5GroupHear.itemsOf` (see the header on why it is not imported). -/
def itemsOf : List UInt64 → List Fmt.ItemValue
  | a :: b :: c :: l => .e (a, b, c) :: itemsOf l
  | _ => []

/-! ## 2. The view a step row determines -/

/-- **The round view a K3-C step row's own cells determine**: the message words as items, and what
the round drew.

Built with `Fmt.RoundView`'s constructor rather than `Contract.roundViewOf`. `roundViewOf` filters
roots out of the items, and that filter is a no-op here because `itemsOf` emits only `.e` — but
proving so made the elaborator spend 20000 heartbeats failing to synthesize `Nonempty ByteArray`
(gate `chk-recursing-wu-9e9777-20261115-112008-19202`, two errors). The filter buys nothing on these
items, so it is not worth a `synthInstance.maxHeartbeats` raise. -/
def viewOfRow {n : ℕ} {e : Fmt.Entry} (h : RH n e (F P)) : Fmt.RoundView :=
  ⟨itemsOf (h.msg.toList.map wordOf), drawnOf h.drawn⟩

@[simp] theorem viewOfRow_vals {n : ℕ} {e : Fmt.Entry} (h : RH n e (F P)) :
    (viewOfRow h).vals = itemsOf (h.msg.toList.map wordOf) := rfl

@[simp] theorem viewOfRow_drawn {n : ℕ} {e : Fmt.Entry} (h : RH n e (F P)) :
    (viewOfRow h).drawn = drawnOf h.drawn := rfl

/-- A no-message row's items send no scalar.

Stated on the **unfolded** `itemsOf …` form, not on `(viewOfRow h).vals`. `viewOfRow_vals` is
`@[simp]`, so simp rewrites `(viewOfRow h).vals` away before a lemma stated on it can fire: gate
`chk-recursing-wu-9e9777-20261115-114956-25739` reported exactly that, as an unused simp argument
at the use site and an unsolved `scalars …` goal. A helper must be stated in the simp normal form
its caller will actually meet. -/
@[simp] theorem scalars_itemsOf_msg {e : Fmt.Entry} (h : RH 0 e (F P)) :
    scalars (itemsOf (h.msg.toList.map wordOf)) = some ([] : List E) := by
  have hnil : h.msg.toList = ([] : List (Word (F P))) :=
    List.eq_nil_of_length_eq_zero (by simp)
  rw [hnil]
  rfl

/-- The same on the view, for callers that have not unfolded it. -/
theorem scalars_viewOfRow {e : Fmt.Entry} (h : RH 0 e (F P)) :
    scalars (viewOfRow h).vals = some ([] : List E) := scalars_itemsOf_msg h

/-! ## 3. Elements alone, and the draws -/

/-- The drawn cells carry exactly `e.drawE` elements. -/
theorem drawnOf_elems_length {e : Fmt.Entry} {sealed : Bool} (d : DrawnCells e sealed (F P)) :
    (drawnOf d).elems.length = e.drawE := by
  simp [drawnOf]

/-- **Elements alone**: a shape that draws no position and no matrix entry gives a view whose draws
are elements alone. Both hypotheses are `rfl` at every K3 shape — `Fmt.Entry`'s `poss` and `trits`
default to 0 and `K3ChunkProof.ent` sets only `name`, `msg`, `drawE`, `drawNZ`. -/
theorem elementsAlone_viewOfRow {n : ℕ} {e : Fmt.Entry} (h : RH n e (F P))
    (hp : e.poss = 0) (ht : e.trits = 0) : elementsAlone [viewOfRow h] = true := by
  have hposs : (drawnOf h.drawn).poss = [] := by
    have hnil : h.drawn.poss.toList = ([] : List (F P)) :=
      List.eq_nil_of_length_eq_zero (by simp [hp])
    simp [drawnOf, hnil]
  have htrits : (drawnOf h.drawn).trits = [] := by
    have hnil : h.drawn.trits.toList = ([] : List (F P)) :=
      List.eq_nil_of_length_eq_zero (by simp [ht])
    simp [drawnOf, hnil]
  simp [elementsAlone, hposs, htrits]

/-- **The round read**: a no-message shape drawing `k` elements gives `roundOf 0 k`, with no scalar
sent and the row's own drawn elements out. -/
theorem roundOf_viewOfRow {e : Fmt.Entry} (h : RH 0 e (F P)) {k : ℕ} (hk : e.drawE = k) :
    roundOf 0 k (viewOfRow h) = some ([], (drawnOf h.drawn).elems.map E.ofTriple) := by
  have hlen : (drawnOf h.drawn).elems.length = k := by rw [drawnOf_elems_length, hk]
  simp [roundOf, hlen]

/-! ## 4. What `K3LayCourse` asks of a draw round -/

/-- **One draw view** (`K3LayCourse.DrawOk`, the body of `Spec1` and `Spec2`) from a K3-C step row:
a no-message shape drawing exactly one element, which draws no position or matrix entry, determines
a view that `drawV` eats. The ledger is unchanged, which is free: a draw round writes nothing. -/
theorem drawOk_of_row {e : Fmt.Entry} (h : RH 0 e (F P)) (F0 : Fork)
    (hk : e.drawE = 1) (hp : e.poss = 0) (ht : e.trits = 0) :
    ∃ x, DrawOk F0 [viewOfRow h] x F0 := by
  have hlen : ((drawnOf h.drawn).elems.map E.ofTriple).length = 1 := by
    rw [List.length_map, drawnOf_elems_length, hk]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
  refine ⟨x, viewOfRow h, [], rfl, elementsAlone_viewOfRow h hp ht, ?_, rfl⟩
  rw [roundOf_viewOfRow h hk, hx]

/-- **One view of `k` draws** (`K3LayCourse.DrawsOk`, the body of `Spec5` and `Spec9`) from a K3-C
step row. Same shape as `drawOk_of_row` with the draw count left open. -/
theorem drawsOk_of_row {e : Fmt.Entry} (h : RH 0 e (F P)) (F0 : Fork) {k : ℕ}
    (hk : e.drawE = k) (hp : e.poss = 0) (ht : e.trits = 0) :
    DrawsOk k F0 [viewOfRow h] ((drawnOf h.drawn).elems.map E.ofTriple).toArray F0 :=
  ⟨viewOfRow h, [], (drawnOf h.drawn).elems.map E.ofTriple, rfl,
    elementsAlone_viewOfRow h hp ht, roundOf_viewOfRow h hk, rfl, rfl⟩

end FlashVerify.Lane.Lookup.K3ChunkView
