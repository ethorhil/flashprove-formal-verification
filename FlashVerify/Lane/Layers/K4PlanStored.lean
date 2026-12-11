import FlashVerify.Lane.Layers.K4LayerFacts
import Johnson.AtFull.Public.Join
import AtFullSide.Layout.Size
import Johnson.Road.K4.RefInScope
import Johnson.Road.K4.RowHead.FrontOfHead
import Johnson.Road.K4.C.PublicLight
import Johnson.Road.K4.C.LaidPub
import Johnson.Road.K4.C.JoinBOf
import Johnson.Road.K4.C.Free.FreeReads
import Johnson.Road.K4.C.PansBPlan
import Johnson.Road.K4.C.Free.FreePlan
import Johnson.Road.K4.C.ClaimsBPlan
import Johnson.P5J.VocabAtHead

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- as upstream's K4 laws: no default table of scales -/
attribute [-instance] Inst.Model.Scl.ref

/-!
# K4-C: the class (c) premises of `decide_of_chunk` at the stored files

`K4LayerFacts.decide_of_chunk` takes three public-file premises (class c): the plan's test
`hP : PlanB p.P p.hp p.g` (`K4HearIff`), the group `hg : p.g = 0` and the stored numbers
`hst : Stored (numsOf p.P p.hp)`. Here they are proved at **K4's first block of the stored public
files** (`AtStored p`: `p.P` and `p.hp` are the layers' record and group 0's plan of what
`publicOf` returns at `VerifierAndGoals.storedPublicFiles`, `p.g = 0`; upstream's `LaidK4` fields
`P`, `hp`, `grp`).

Route (no full-size `decide` of the plan test; upstream: "the test on the plan is dear"). Everything
is first proved at **any public files in the goals' scope** (`InScope Z`, `readFiles Z = .ok pp`,
`publicOf Z.pol Z.KL lay = .ok X`), as upstream's `DearX` does under its head hypothesis `AtMgA`,
whose proofs use only these three of its fields:
* `covers` from `refPub_in_scope` (`RefPub.covers`);
* the light tests (`planNumsB`, `funOpen`, the reads' array, `tablesB`, `pointsB`) from upstream's
  closed facts `Free.free*` through `withPlans_public` (`twinsS`, `lightS`);
* `laidLayers_of_layout`, `joinB_of`, `pansB_plan`, `claimsB_plan` at the record `RefPub.lines`
  (the layout's return, `Switches`, `Sized`, `LinesAre`, …) with `Free.freeReads`/`Free.freePlan`;
* **`Stored`**: one new closed fact by the same road (`testStored`: at the closed values of
  upstream's `afterN`, by `kernel_rfl`, one kernel evaluation of the layers' makers as in each of
  upstream's `Free/*`; `blindStored` by `rfl`; `after_letters`, `plans_closed`).

Then at the stored files: `InScope` and `readFiles` are upstream's `filesRead.full`. That `AtStored`
is inhabited (`atStored_exists`): `publicOfO_zFull_of_rest` at upstream's `lay_size`
(`AtFullSide/Layout/Size.lean`, a side-library theorem; built, imported here).

* **`planB_stored`**, **`g_stored`**, **`stored_stored`**; **`decide_of_chunk_stored`**:
  `decide_of_chunk` with `hP`, `hg`, `hst` replaced by `AtStored p`.
-/

namespace FlashVerify.Lane.Layers.K4L

section PlanFacts

open OnBytes OnBytes.Model
open OnBytes.Model.Layer (Pub HPlan2 Scales)
open OnBytes.Model.Verify (Public publicOf)
open OnBytes.Road.K4 (withPlans withPlans_public refPub_in_scope)
open OnBytes.Road.K4.C (setP laidLayers_of_layout joinB_of pansB_plan claimsB_plan)
open OnBytes.Road.K4.Closed (afterN scC wC after_letters plans_closed)
open OnBytes.Desc.First.K4 (Par rounds blockAtC covers)
open OnBytes.Desc.First.K4.Rt (k4Takes planNumsB joinB pointsB)
open OnBytes.Desc.First.K4.RtPub (hearPB hearB tablesAt matsAt tablesB pansB claimsB blankEnv
  nclpOf)
open VerifiableInference.PlanWritten (publicSteps_of)
open VerifiableInference.Desc.First.Look (laidLayers)

/-! ## 1. The stored numbers as one closed fact (upstream's `Free/*` road) -/

/-- `Stored` as a Bool. -/
def storedB (x : Nums) : Bool :=
  x.lt == 10 && x.zl == 16 && x.tl == 7 && x.ns == 72 && x.lNI == 3 && x.muV == 26 && x.np == 56 &&
    x.no == 32 && x.nE == 266 && x.lamS == 23 && x.sE == 37 && x.muH == 26 && x.llm == 1 &&
    x.muH2 == 24 && x.lk == 18

theorem stored_of_B {x : Nums} (h : storedB x = true) : Stored x := by
  simp only [storedB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- The test: group 0 has a plan, and its numbers are the stored ones. -/
def testStored : Pub → Array HPlan2 → Bool :=
  fun L G => (G[0]?).any fun hp => storedB (numsOf L hp)

/-- It has one value with upstream's letters laid in and without them. -/
theorem blindStored (e1 e2 eF : Nat) (pub : Array Nat) (sc : Scales) (rope : Array Nat) (W : WsLay)
    (L : Pub) (G : Array HPlan2) :
    testStored (setP L e1 e2 eF pub sc rope W) G = testStored L G := rfl

/-- **It holds at closed values** (one kernel evaluation, as upstream's `closedNums`). -/
theorem closedStored : afterN 0 0 0 #[] scC #[] wC testStored = true := by
  kernel_rfl

theorem allStored (e1 e2 eF : Nat) (pub : Array Nat) (sc : Scales) (rope : Array Nat) (W : WsLay) :
    afterN e1 e2 eF pub sc rope W testStored = true :=
  after_letters e1 e2 eF pub #[] sc scC rope #[] W wC (blindStored e1 e2 eF pub sc rope W)
    closedStored

/-- **The fact at upstream's four letters.** -/
theorem freeStored (v : VerifierAndGoals.FreeLines) (pub : Array Nat) (sc : Layer.Scales)
    (rope : Array Nat) : withPlans v pub sc rope testStored = true :=
  plans_closed (f := testStored) (fun e1 e2 eF W => allStored e1 e2 eF pub sc rope W)

/-! ## 2. At any public files in the goals' scope -/

section Scope

variable {Z : VerifierAndGoals.PublicFiles} {pp : Inst.Model.ScalesAndPolicy} {lay : Option ByteArray}
  {X : Public} (hZ : VerifierAndGoals.InScope Z = true) (hR : VerifierAndGoals.readFiles Z = .ok pp)
  (hX : publicOf Z.pol Z.KL lay = .ok X)
include hZ hR hX

/-- A test true at upstream's twins (all letters) is true at what `publicOf` returns. -/
theorem twinsS (f : Pub → Array HPlan2 → Bool)
    (hf : ∀ v pub sc rope, withPlans v pub sc rope f = true) : f X.layers X.G = true :=
  withPlans_public (OnBytes.Road.Hd.scan_of_scope hZ hR hX) (publicSteps_of hX) f (hf _)

/-- The same at each of the twelve groups' plans. -/
theorem twinsAllS (T : Pub → HPlan2 → Nat → Bool)
    (hT : ∀ v pub sc rope, withPlans v pub sc rope
      (fun L G => (List.range 12).all fun g => (G[g]?).any fun hp => T L hp g) = true)
    {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) : T X.layers hp g = true := by
  have t := List.all_eq_true.1 (twinsS hZ hR hX _ hT) g (List.mem_range.2 hg)
  rw [hG] at t
  exact t

/-- **The stored numbers**, at group 0's plan. -/
theorem storedS {hp : HPlan2} (hG : X.G[0]? = some hp) : Stored (numsOf X.layers hp) := by
  have t := twinsS hZ hR hX testStored freeStored
  unfold testStored at t
  rw [hG, Option.any_some] at t
  exact stored_of_B t

/-- Group 0 has a plan. -/
theorem planS : ∃ hp, X.G[0]? = some hp := by
  have t := twinsS hZ hR hX testStored freeStored
  unfold testStored at t
  cases hG : X.G[0]? with
  | none =>
    rw [hG] at t
    cases t
  | some hp => exact ⟨hp, rfl⟩

/-- Upstream's `light_head` at the scope (the same ten clauses). -/
theorem lightS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) :
    planNumsB X.layers hp g = true ∧
      X.layers.y.h.la ≤ X.layers.y.fo.dT ∧
      X.layers.y.h.lt ≤ X.layers.y.fo.dT ∧
      (X.layers.y.fo.calls.size == X.layers.y.calls.size) = true ∧
      (Forest.planeCols X.layers.y.fo X.layers.y.h.lmb).toBool = true ∧
      Forest.elems X.layers.y.fo + k4Takes X.layers hp g ≤ hp.ns ∧
      hp.tl.funOpen = true ∧ (hp.tl.ix.U.getD 2 none).isSome = true ∧
      tablesB X.layers hp g = true ∧
      ((tablesAt X.layers g).any fun r => pointsB X.layers g r.2.1) = true := by
  have a := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freeNums hg hG
  have b := twinsS hZ hR hX _ OnBytes.Road.K4.C.Free.freeDepth
  have c := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freeSlots hg hG
  have d := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freeTables hg hG
  have e := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freePoints hg hG
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b c d
  exact ⟨a, b.1.1.1, b.1.1.2, b.1.2, b.2, c, d.1.1, d.1.2, d.2, e⟩

/-- The host's count of the padding keys is the layout's (upstream `laidKeys_head`). -/
theorem laidKeysS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) :
    laidLayers X.layers = some X.layers.y.fo.pub := by
  obtain ⟨s0, hL, -⟩ := (refPub_in_scope hZ hR hX hg).lines hp hG
  have L := hL X.layers.tokv
  exact laidLayers_of_layout (P := X.layers) L.hy L.S L.Z L.hN

/-- Each call's factor in the join is there (upstream `joinB_head`). -/
theorem joinBS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) {iU3 : ℕ}
    (hu : hp.tl.ix.U.getD 2 none = some iU3)
    {rr : List Layer.TableAt × List (Layer.TableAsk × List (ℕ × ℕ)) × ℕ}
    (ht : tablesAt X.layers g = some rr) : joinB X.layers hp g iU3 rr.1 = true := by
  obtain ⟨s0, hL, -⟩ := (refPub_in_scope hZ hR hX hg).lines hp hG
  have L := hL X.layers.tokv
  have f := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freeReads hg hG
  rw [hu, ht, Option.any_some, Option.any_some, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at f
  have hl := ht
  unfold OnBytes.Desc.First.K4.RtPub.tablesAt matsAt at hl
  have hm : (X.layers.tails.getD g {}).mats.map (fun M => (M.m, M.k)) =
      OnBytes.Road.matsR X.layers.y g := L.hmats
  rw [hm] at hl
  exact joinB_of (P := X.layers) L.hy L.S L.h4 L.hg L.hrd hl f.1 f.2

/-- The panels' test at the blank environment (upstream `pansB_head`). -/
theorem pansBS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) {iU3 : ℕ}
    (hu : hp.tl.ix.U.getD 2 none = some iU3)
    {rr : List Layer.TableAt × List (Layer.TableAsk × List (ℕ × ℕ)) × ℕ}
    (ht : tablesAt X.layers g = some rr) :
    pansB X.layers (blankEnv X.layers hp g iU3 rr.1) hp.lamS (nclpOf hp g) = true := by
  obtain ⟨s0, hL, -⟩ := (refPub_in_scope hZ hR hX hg).lines hp hG
  have L := hL X.layers.tokv
  have f := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freeReads hg hG
  rw [hu, ht, Option.any_some, Option.any_some, Bool.and_eq_true, bne_iff_ne,
    decide_eq_true_eq] at f
  have p := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freePlan hg hG
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at p
  have hl := ht
  unfold OnBytes.Desc.First.K4.RtPub.tablesAt matsAt at hl
  have hm : (X.layers.tails.getD g {}).mats.map (fun M => (M.m, M.k)) =
      OnBytes.Road.matsR X.layers.y g := L.hmats
  rw [hm] at hl
  exact pansB_plan (P := X.layers) L.hy L.S L.h4 L.hg L.hrd L.hN hl f.1 f.2 p.1.1 p.1.2 p.2

/-- The weight claims' test (upstream `claimsB_head`). -/
theorem claimsBS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) :
    claimsB X.layers hp g = true := by
  obtain ⟨s0, hL, -⟩ := (refPub_in_scope hZ hR hX hg).lines hp hG
  have L := hL X.layers.tokv
  have p := twinsAllS hZ hR hX _ OnBytes.Road.K4.C.Free.freePlan hg hG
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at p
  have v := P5J.vocab_in_scope hZ hR hX
  exact claimsB_plan (P := X.layers) L.hy L.S L.h4 L.hg L.hrd L.hN L.Z L.Zw L.hsL L.hlw
    (by
      show X.P.h.V = X.layers.V
      rw [v.1, v.2.2]) p.1.1 p.1.2

/-- **K4's plan test `PlanB` at each group's plan, in the goals' scope.** -/
theorem planBS {g : ℕ} (hg : g < 12) {hp : HPlan2} (hG : X.G[g]? = some hp) :
    FlashVerify.Lane.Layers.K4.PlanB X.layers hp g = true := by
  obtain ⟨a1, -, -, -, -, -, a7, a8, a9, a10⟩ := lightS hZ hR hX hg hG
  have hCo : covers X.layers = true := (refPub_in_scope hZ hR hX hg).covers
  have hCl := claimsBS hZ hR hX hg hG
  have aL := laidKeysS hZ hR hX hg hG
  obtain ⟨iU3, hu⟩ := Option.isSome_iff_exists.mp a8
  unfold tablesB at a9
  cases ht : tablesAt X.layers g with
  | none =>
    rw [ht] at a9
    cases a9
  | some rr =>
    rw [ht, Option.any_some] at a9 a10
    have hPJ := pansBS hZ hR hX hg hG hu ht
    have hJ := joinBS hZ hR hX hg hG hu ht
    have hH : hearPB X.layers hp g = true := by
      unfold hearPB hearB
      rw [a7, hu, ht]
      simp only [Option.any_some, Bool.true_and, Bool.and_eq_true]
      exact ⟨⟨⟨a9, hPJ⟩, hCl⟩, a10⟩
    unfold FlashVerify.Lane.Layers.K4.PlanB
    rw [hCo, a1, hH, hu, ht, aL]
    simp only [Option.any_some, hJ, beq_self_eq_true, Bool.and_self]

end Scope

/-! ## 3. At K4's first block of the stored files -/

/-- **K4's first block at the stored public files** (class c, the instance): `p.P` is the layers'
record and `p.hp` group 0's plan of what `publicOf` returns at `VerifierAndGoals.storedPublicFiles`;
`p.g = 0` (upstream's `LaidK4` fields `P`, `hp`, `grp` at `g = 0`). The other fields of `p` (name,
link, piece, …) are free: no test here reads them. -/
def AtStored (p : Par) : Prop :=
  ∃ W : Public, publicOf VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
      (some VerifierAndGoals.storedPublicFiles.lay) = .ok W ∧
    p.P = W.layers ∧ W.G[0]? = some p.hp ∧ p.g = 0

/-- **The stored block's group is 0.** -/
theorem g_stored {p : Par} (h : AtStored p) : p.g = 0 := by
  obtain ⟨_, _, _, _, hg⟩ := h
  exact hg

/-- **`PlanB` at the stored block.** -/
theorem planB_stored {p : Par} (h : AtStored p) :
    FlashVerify.Lane.Layers.K4.PlanB p.P p.hp p.g = true := by
  obtain ⟨W, hW, hP, hG, hg⟩ := h
  obtain ⟨hZ, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  rw [hP, hg]
  exact planBS hZ hR hW (by decide) hG

/-- **The stored block's 15 plan numbers.** -/
theorem stored_stored {p : Par} (h : AtStored p) : Stored (numsOf p.P p.hp) := by
  obtain ⟨W, hW, hP, hG, -⟩ := h
  obtain ⟨hZ, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  rw [hP]
  exact storedS hZ hR hW hG

/-- **`AtStored` is inhabited**: `publicOf` returns at the stored files (upstream
`publicOfO_zFull_of_rest` at the side library's `lay_size`), and group 0 has a plan there. -/
theorem atStored_exists : ∃ (W : Public) (hp : HPlan2),
    publicOf VerifierAndGoals.storedPublicFiles.pol VerifierAndGoals.storedPublicFiles.KL
      (some VerifierAndGoals.storedPublicFiles.lay) = .ok W ∧ W.G[0]? = some hp := by
  obtain ⟨sc, wsLay, HLy, l, ps, layers, G, seenA, owner, -, -, -, -, -, -, -, -, -, -, hpub⟩ :=
    AtFull.Public.publicOfO_zFull_of_rest Johnson.Unfolds.Layout.lay_size
  have hW := (VerifiableInference.PlanWritten.publicOfO_older _ _ _).symm.trans hpub
  obtain ⟨hZ, pp, hR, -⟩ := VerifierAndGoals.filesRead.full
  obtain ⟨hp, hG⟩ := planS hZ hR hW
  exact ⟨_, hp, hW, hG⟩

/-- So some K4 parameters are at the stored block. -/
theorem atStored_some : ∃ p : Par, AtStored p := by
  obtain ⟨W, hp, hW, hG⟩ := atStored_exists
  exact ⟨{ name := "", link := 0, piece := 3, before := [], P := W.layers, hp := hp, g := 0 },
    W, hW, rfl, hG, rfl⟩

end PlanFacts

open FlashVerify.Contract
open OnBytes.Model (Fork)
open OnBytes.Desc.First.K4 (Par rounds blockAtC)

/-- **Chunk accepts ⇒ K4's decision says yes, at the stored block**: `decide_of_chunk` with its
class (c) premises `hg`, `hst`, `hP` discharged by `AtStored p` (`g_stored`, `stored_stored`,
`planB_stored`). The other premises: (a) `hc`; (b) `hx`, the seat `hw`/`ha`/`hfo`, the ledger's room
`hR`, K3-C's `hK`/`hM`, the request's tokens `hTk`. -/
theorem decide_of_chunk_stored {nP nO : ℕ} (p : Par) (hS : AtStored p)
    {lab r0 : ℕ} (c : ChunkPub nP nO (F P))
    (hc : ChunkSpecR RL (cutsL lab r0 (rounds p.P p.hp p.g)) sbL (fun _ _ => True) (fun _ _ => True)
      0 c)
    (x : LC (F P)) (hx : digestOf c.digIn = stateHash (sbL.enc x))
    (S : VerifiableInference.Desc.First.S) (cols : List (List (ℕ × List UInt64)))
    {a : VerifiableInference.Desc.First.LayOwn} {fo : OnBytes.Model.Forest.Heard} {k : ℕ}
    (hw : S.noneWaits = true) (ha : S.here = .lay a) (hfo : a.fo = some fo)
    (hR : D6.Ret.Room a.F (OnBytes.Desc.First.K4.Rt.k4Takes p.P p.hp p.g + k))
    (hK : FlashVerify.Lane.Layers.K4.FromK3Look p.P fo a.F)
    (hM : FlashVerify.Lane.Layers.K4.FromK3Merged p.P fo)
    (hTk : OnBytes.Desc.First.K4.RtPub.tokensFit { p.P with tokv := S.tokv } p.g = true) :
    (∃ (x' : LC (F P)) (W : ℕ → List UInt64 × ℕ) (vs : List Fmt.RoundView) (o : OnBytes.Model.Layer.Own)
        (G : Fork), digestOf c.digOut = stateHash (sbL.enc x') ∧
      vrun lab r0 49 (rounds p.P p.hp p.g) W 0 (rounds p.P p.hp p.g).length (rhoOf x) =
        some (rhoOf x', vs) ∧
      (blockAtC p).decide S vs cols = .ok (FlashVerify.Lane.Layers.K4.laidS S a o G) ∧
      FlashVerify.Lane.Layers.K4.HearRuns { p.P with tokv := S.tokv } p.hp p.g o ∧
        D6.Ret.Room G k) ∨ HashCollision :=
  decide_of_chunk p (g_stored hS) (stored_stored hS) c hc x hx S cols hw ha hfo (planB_stored hS) hR
    hK hM hTk

end FlashVerify.Lane.Layers.K4L
