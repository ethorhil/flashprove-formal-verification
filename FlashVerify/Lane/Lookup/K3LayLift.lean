import FlashVerify.Lane.Lookup.K3EdgeEntry
import FlashVerify.Lane.Lookup.K3LayRefine

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay lift: from the K2→K3 edge facts to `layQ'`'s start, and K3-lay's exit fact for K6

`K3EdgeEntry.K3EdgeFacts p3 T V s` holds on the record `s` at the chain block edge after place 339.
Here:

* `startOf s c`: `layQ'`'s start state from the edge record (`rcd := s`, no views, nothing used,
  stage 0, course values `c` with `F0` set to the record's fork);
* `inv_of_edge`: that state satisfies `K3LayRefine.Inv`;
* `owes_of_edge`: a `layQ'` segment over K3-lay's whole span from `startOf s c` ends in a record
  with K6's `FromK3Lay6` AND `reqOk T V` (field (7) handed on);
* `owes_of_edge_startOk`: the same at K6's numbers (`T := 2 ^ X.hS.lt`, `V := X.hS.V`), i.e.
  Head's `K6Start.StartIn6 X t'.rcd` (`startOk X s = s.reqOk (2 ^ X.hS.lt) X.hS.V`, by `rfl`).

Open (class (b), owner the K3 block owner's entry cut): that the block's local run at K3-lay's
first position is `startOf s c` for the edge record `s`. See `docs/lane-notes/K3-lay-lift.md`.
-/

namespace FlashVerify.Lane.Lookup.K3LayLift

open FlashVerify.Contract
open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3
open VerifiableInference.Desc.K3 (seatCalls)
open FlashVerify.Lane.Lookup.K3LaySeat (seatSh)
open FlashVerify.Lane.Lookup.K3LayOwes (FromK3Lay6 Entry3)
open FlashVerify.Lane.Lookup.K3LayRefine (CW LayS' Inv inv_start layQ' segment_decide' owes_lay')
open FlashVerify.Lane.Lookup.K3EdgeEntry (K3EdgeFacts entry3_of_edge k3LayEntry_of_edge
  reqOk_of_decide)

/-! ## 1. The start state -/

/-- **`layQ'`'s start state from the edge record** `s`: no views, nothing used, no stage checked,
the course values `c` with `F0` the record's fork (`c.F0` if the record has none; under
`K3EdgeFacts.opened` it has one). The other course values are free: stage `j` writes its own. -/
def startOf (s : S) (c : CW) : LayS' S :=
  ⟨s, [], 0, 0, { c with F0 := s.fork?.getD c.F0 }⟩

@[simp] theorem startOf_rcd (s : S) (c : CW) : (startOf s c).rcd = s := rfl
@[simp] theorem startOf_rs (s : S) (c : CW) : (startOf s c).rs = [] := rfl
@[simp] theorem startOf_used (s : S) (c : CW) : (startOf s c).used = 0 := rfl
@[simp] theorem startOf_stage (s : S) (c : CW) : (startOf s c).stage = 0 := rfl

/-- The start state's `F0` is the record's fork. -/
theorem startOf_F0 {s : S} (c : CW) {F : Fork} (hF : s.fork? = some F) :
    (startOf s c).cw.F0 = F := by
  show s.fork?.getD c.F0 = F
  rw [hF]
  rfl

/-- Under the edge facts, `F0` is the fork from `opened` (and it is the head's `a.F`). -/
theorem startOf_F0_of_edge {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (c : CW) (e : K3EdgeFacts p3 T V s) :
    s.fork? = some (startOf s c).cw.F0 := by
  obtain ⟨F, hF⟩ := e.opened
  rw [startOf_F0 c hF]
  exact hF

/-- The start state satisfies `layQ'`'s invariant (for any face). -/
theorem inv_startOf (f : Face) (s : S) (c : CW) : Inv f (startOf s c) :=
  inv_start f _ rfl rfl

/-- **The edge facts give an invariant start state** for `layQ'`. -/
theorem inv_of_edge (f : Face) {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (c : CW) (_e : K3EdgeFacts p3 T V s) : Inv f (startOf s c) :=
  inv_startOf f s c

/-- The edge facts give K3's decide premise on the start state's record. -/
theorem entry3_startOf {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (c : CW) (e : K3EdgeFacts p3 T V s) : Entry3 p3 (startOf s c).rcd :=
  entry3_of_edge e

/-- The edge facts give K3-lay's entry facts on the start state's record. -/
theorem k3LayEntry_startOf {p3 : VerifiableInference.Desc.First.Look.P} {T V : Nat} {s : S}
    (c : CW) (e : K3EdgeFacts p3 T V s) : K3LayFinish.K3LayEntry p3 (startOf s c).rcd :=
  k3LayEntry_of_edge e

/-! ## 2. K3-lay's exit fact for K6 -/

/-- **K3-lay's exit fact from the edge**: a `layQ'` segment over K3-lay's whole span (positions
`0 … n + 1`) from `startOf s c`, with `s` satisfying the edge facts, ends in a record with K6's
`FromK3Lay6` and with `reqOk T V` (field (7), kept by K3's decide).
Premises `hp hs hX hcensus ht` (class (c)) as in `K3LayOwes.fromK3Lay6_of_decide`. -/
theorem owes_of_edge {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ) {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {T V : Nat} {s : S} (c : CW) (e : K3EdgeFacts p3 T V s) {t' : LayS' S}
    (hseg : (layQ' (seatCalls claim) p3 h3 n).Segment 0 (n + 1) (startOf s c) t') :
    FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP t'.rcd ∧
      t'.rcd.reqOk T V = true := by
  refine ⟨owes_lay' claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ (startOf s c) t' rfl rfl
    (entry3_startOf c e) hseg, ?_⟩
  obtain ⟨rs, hd⟩ := segment_decide' (seatCalls claim) p3 h3 n (Nat.zero_le n)
    (inv_startOf (faceOf h3) s c) hseg
  exact reqOk_of_decide claim p3 hd e.req

/-- **K3-lay's exit fact at K6's numbers**: with the edge facts at `T := 2 ^ X.hS.lt`,
`V := X.hS.V`, the exit record satisfies K6's `FromK3Lay6` and `startOk X` (Head's
`K6Start.StartIn6 X t'.rcd`). -/
theorem owes_of_edge_startOk {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
    (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP n : ℕ) {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    (hns : X.H.ns = nsP) {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {s : S} (c : CW) (e : K3EdgeFacts p3 (2 ^ X.hS.lt) X.hS.V s) {t' : LayS' S}
    (hseg : (layQ' (seatCalls claim) p3 h3 n).Segment 0 (n + 1) (startOf s c) t') :
    FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP t'.rcd ∧
      VerifiableInference.Desc.Kinds.Head.startOk X t'.rcd = true :=
  owes_of_edge claim X p h6 iU3 p3 lt lPd nsP n hp hs hX hcensus ht hns hZ hXZ c e hseg

end FlashVerify.Lane.Lookup.K3LayLift
