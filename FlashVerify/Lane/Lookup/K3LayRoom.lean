import FlashVerify.Lane.Lookup.K3ForK4
import Johnson.Desc.Part.MaskedSumFree
import OnBytes.K.Kc.Returns.FlReturns
import Johnson.Desc.Kinds.HeadLaw
import Johnson.Desc.Kinds.Law.Returns
import Johnson.Desc.Kinds.Law.K6PubNumbers
import Johnson.Desc.First.Look.K3LeftItem
import Johnson.Top.H.K3Via.BridgeProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- As in K3Place: `Cb.instNonemptyPGD` loops on `Nonempty` goals; nothing here needs it. -/
attribute [-instance] Cb.instNonemptyPGD

/-!
# Lane Lookup, K3-lay → K6: the room half of `FromK3Lay6`

K6 (Head lane, `K6Hear.FromK3Lay6`) needs at its entry `Room6 lt lPd (L.ledger s)`:
`WellLaid ∧ Fresh (41 + 8 lt + 4 lPd)` of the record's ledger. Here:

* **`course_room`** (K3-C's exit `Room`): K3's course (`K3Place.Course`) takes room for the face's
  slots and `m` more at the ledger in front and leaves room for `m` (`D6.Ret.Room`) at the ledger
  behind. Upstream's general laws only (`MaskedSum.whole_freeAbove`/`hear_freeAbove`,
  `hear_keeps`/`whole_keeps`, `ProdV.run_succ_spec`); no honest-run premise.
* **`room6_of_room`**: `Room F n` with `41 + 8 lt + 4 lPd ≤ n` gives `Room6 lt lPd F` (`Room6`
  restated with K6Hear's body, lane/head).
* **`room_of_leftQ`**: the link's opened ledger (`LeftQ ns`, upstream) with `next + k ≤ ns` has
  `Room k`.
* **`decideVia_first`**: the K3 block's decide (`decideVia`) checks `F.next = p.first`.
* **`lay_room`**, **`lay_room6`**: an accepted K3 decide from a seat ledger that is sized, free
  from `next` on and has `p.first + elems h + m ≤ ns` lays a ledger with `Room m` (`Room6` at
  `m = 41 + 8 lt + 4 lPd`).
* **`head_room_of_pub`**: upstream's public test `k6PubC` (closed at the stored files by
  `InScope.k6Pub_in_scope`) gives `p3.first + elems h3 + takesOf … ≤ p3.ns` at segment 24's
  lookup on the calls: the amount K6 needs is a public-file fact.

Where the room comes from: docs/lane-notes/K3-lay-room.md.
-/

namespace FlashVerify.Lane.Lookup.K3LayRoom

open OnBytes (E zeroE)
open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape Heard elems)
open OnBytes.PscRun (Sized FreeAbove Filled)
open VerifiableInference.Desc.K3 (Hr HeardV Face faceOf drawsV openV sumV)
open VerifiableInference.Desc.K3.Law (hearVia)
open VerifiableInference.Desc.First.ProdV (run Carried)

/-! ## 1. K3's course keeps the room (`D6.Ret.Room`) -/

/-- A text that keeps the ledger sized, free from its next slot on, and of its number of slots. -/
def KeepsFA {α : Type} (x : Hr α) : Prop :=
  ∀ (F : Fork) (rs : List Fmt.RoundView) (a : α) (G : Fork) (r : List Fmt.RoundView),
    Sized F → FreeAbove F → x F rs = some (a, G, r) → Sized G ∧ FreeAbove G ∧ G.ns = F.ns

theorem KeepsFA.andThen {α β : Type} {x : Hr α} {k : α → Hr β} (hx : KeepsFA x)
    (hk : ∀ a, KeepsFA (k a)) : KeepsFA (Hr.andThen x k) := by
  intro F rs b G r hS hA h
  obtain ⟨a, G1, r1, h1, h2⟩ := (K3Place.andThen_some x k F rs (b, G, r)).1 h
  obtain ⟨s1, a1, n1⟩ := hx F rs a G1 r1 hS hA h1
  obtain ⟨s2, a2, n2⟩ := hk a G1 r1 b G r s1 a1 h2
  exact ⟨s2, a2, n2.trans n1⟩

theorem KeepsFA.bind {α β : Type} {x : Hr α} {k : α → Hr β} (hx : KeepsFA x)
    (hk : ∀ a, KeepsFA (k a)) : KeepsFA (x >>= k) := by
  rw [K3Place.bind_eq]
  exact hx.andThen hk

theorem KeepsFA.ret {α : Type} (a : α) : KeepsFA (pure a : Hr α) := by
  intro F rs b G r hS hA h
  rw [K3Place.pure_eq] at h
  simp only [Hr.ret, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, -⟩ := h
  exact ⟨hS, hA, rfl⟩

theorem KeepsFA.foldlM {α β : Type} (f : β → α → Hr β) (hf : ∀ b a, KeepsFA (f b a)) :
    ∀ (l : List α) (init : β), KeepsFA (l.foldlM f init)
  | [], init => KeepsFA.ret init
  | a :: l, init => by
    rw [List.foldlM_cons]
    exact (hf init a).bind fun b => KeepsFA.foldlM f hf l b

theorem whole_fa {C : Aff} {k : VerifiableInference.Desc.Part.MaskedSum.Call}
    {endTerm : List E → List E → E} {F G : Fork} {rs : List Fmt.RoundView}
    {hd : VerifiableInference.Desc.Part.MaskedSum.Heard} {row : Aff} (hS : Sized F)
    (hA : FreeAbove F) (hw : VerifiableInference.Desc.Part.MaskedSum.whole C k endTerm F rs =
      some (hd, row, G)) : Sized G ∧ FreeAbove G ∧ G.ns = F.ns := by
  have hl := VerifiableInference.Desc.Part.MaskedSum.whole_keeps hw
  exact ⟨hl.sized hS, (VerifiableInference.Desc.Part.MaskedSum.whole_freeAbove hS hA hw).1, hl.ns⟩

theorem sumV_fa (C : Aff) (k : VerifiableInference.Desc.Part.MaskedSum.Call)
    (endTerm : List E → List E → E) : KeepsFA (sumV C k endTerm) := by
  intro F rs x G r hS hA h
  unfold sumV at h
  split at h
  · simp at h
  · split at h
    · rename_i hd row G' hw
      split at h
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]
        exact whole_fa hS hA hw
    · simp at h

theorem drawsV_fa (n : ℕ) : KeepsFA (drawsV n) := by
  intro F rs x G r hS hA h
  obtain ⟨_, _, _, -, -, -, -, hGF⟩ := (K3Parts.drawsV_eq n F G rs r x).1 h
  subst hGF
  exact ⟨hS, hA, rfl⟩

theorem drawV_fa : KeepsFA VerifiableInference.Desc.K3.drawV := by
  intro F rs x G r hS hA h
  unfold VerifiableInference.Desc.K3.drawV at h
  split at h
  · rename_i y G' rest hd
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]
      exact drawsV_fa 1 F rs y G' rest hS hA hd
    · simp at h
  · simp at h

theorem openV_fa (C : Aff) (vs : List VerifiableInference.Desc.Part.MaskedSum.Var) :
    KeepsFA (openV C vs) := by
  intro F rs x G r hS hA h
  unfold openV at h
  split at h
  · simp at h
  · obtain ⟨⟨h1, G1⟩, hy, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    rw [← he.2.1]
    have hl := VerifiableInference.Desc.Part.MaskedSum.hear_keeps hy
    exact ⟨hl.sized hS, VerifiableInference.Desc.Part.MaskedSum.hear_freeAbove hS hA hy, hl.ns⟩

theorem run_fa (m0 : ℕ) (orders : ℕ → List ℕ) : ∀ (n : ℕ) (s s' : Carried) (F G : Fork)
    (rs rest : List Fmt.RoundView), Sized F → FreeAbove F →
    run m0 n orders s F rs = some (s', G, rest) → Sized G ∧ FreeAbove G ∧ G.ns = F.ns
  | 0, s, s', F, G, rs, rest, hS, hA, h => by
    rw [VerifiableInference.Desc.First.ProdV.run_zero] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    exact ⟨hS, hA, rfl⟩
  | n + 1, s, s', F, G, rs, rest, hS, hA, h => by
    obtain ⟨s1, F1, r1, h1, h2⟩ := VerifiableInference.Desc.First.ProdV.run_succ_spec h
    obtain ⟨o, hl, -⟩ := VerifiableInference.Desc.First.ProdV.turn_spec h2
    obtain ⟨a1, b1, c1⟩ := run_fa m0 orders n s s1 F F1 rs r1 hS hA h1
    obtain ⟨hd, line, sx, hw, -⟩ := VerifiableInference.Desc.First.ProdV.level_spec hl
    obtain ⟨a2, b2, c2⟩ := whole_fa a1 b1 hw
    exact ⟨a2, b2, c2.trans c1⟩

theorem keys_fa {f : Face} {xs : List (ℕ × ℕ)} {Cs : List Aff} {rows : Array Aff} {F : Fork}
    {rs : List Fmt.RoundView} {y : K3Keys.Out} {H : Fork} {rest : List Fmt.RoundView}
    (hK : K3Keys.Keys f xs Cs rows F rs y H rest) :
    Sized F → FreeAbove F → Sized H ∧ FreeAbove H ∧ H.ns = F.ns := by
  induction hK with
  | nilL => exact fun hS hA => ⟨hS, hA, rfl⟩
  | nilR => exact fun hS hA => ⟨hS, hA, rfl⟩
  | cons x xs C Cs rows F rs k G rs' y H rest hr _ ih =>
    intro hS hA
    obtain ⟨a1, b1, c1⟩ := run_fa _ _ _ _ _ _ _ _ _ hS hA hr
    obtain ⟨a2, b2, c2⟩ := ih a1 b1
    exact ⟨a2, b2, c2.trans c1⟩

theorem partsV_fa : ∀ (n : ℕ) (rows : Array Aff) (C : Aff),
    KeepsFA (VerifiableInference.Desc.K3.partsV n rows C)
  | 0, rows, C => by
    simp only [VerifiableInference.Desc.K3.partsV]
    exact KeepsFA.ret _
  | n + 1, rows, C => by
    simp only [VerifiableInference.Desc.K3.partsV]
    exact KeepsFA.bind (sumV_fa _ _ _) fun w =>
      KeepsFA.bind (partsV_fa n _ _) fun x => KeepsFA.ret _

theorem tieV_fa (w : ℕ) (a : E) : KeepsFA (VerifiableInference.Desc.K3.tieV w a) := by
  unfold VerifiableInference.Desc.K3.tieV
  refine KeepsFA.bind (sumV_fa _ _ _) fun x => KeepsFA.bind ?_ fun s => KeepsFA.ret _
  apply KeepsFA.foldlM
  intro s _
  exact KeepsFA.bind (sumV_fa _ _ _) fun y => KeepsFA.ret _

/-- **K3's course keeps the room** (K3-C's exit `Room`): from room for the face's slots and `m`
more at the ledger in front, room for `m` at the ledger behind (no honest-run premise; upstream's
general `MaskedSum.whole_freeAbove`/`hear_freeAbove`). -/
theorem course_room {f : Face} {F G : Fork} {rs : List Fmt.RoundView} {g : HeardV}
    (hc : K3Place.Course f F rs g G []) {m : ℕ} (hR : D6.Ret.Room F (f.slots + m)) :
    D6.Ret.Room G m := by
  obtain ⟨theta, F4, rs4, h4, alpha, F5, rs5, h5, tie, F6, rs6, h6, pr, F7, rs7, h7, rho, F8, rs8,
    h8, ks, F9, rs9, hks, -, table, F10, rs10, htab, -, leaves, F11, rs11, hop, r5, F12, rs12, hdr,
    bits, F13, rs13, hsum, hnext, -, -, hG, -⟩ := hc
  have s3 : Sized (K3Place.F3 F) := hR.sized
  have a3 : FreeAbove (K3Place.F3 F) := hR.free
  have k4 : Sized F4 ∧ FreeAbove F4 ∧ F4.ns = (K3Place.F3 F).ns := by
    split at h4
    · exact drawV_fa _ _ _ _ _ s3 a3 h4
    · simp only [Option.some.injEq, Prod.mk.injEq] at h4
      obtain ⟨-, rfl, -⟩ := h4
      exact ⟨s3, a3, rfl⟩
  obtain ⟨a4, b4, c4⟩ := k4
  obtain ⟨a5, b5, c5⟩ := drawV_fa _ _ _ _ _ a4 b4 h5
  obtain ⟨a6, b6, c6⟩ := tieV_fa _ _ _ _ _ _ _ a5 b5 h6
  obtain ⟨a7, b7, c7⟩ := partsV_fa _ _ _ _ _ _ _ _ a6 b6 h7
  obtain ⟨a8, b8, c8⟩ := drawsV_fa _ _ _ _ _ _ a7 b7 h8
  obtain ⟨a9, b9, c9⟩ := keys_fa ((K3Keys.keysV_iff _ _ _ _ _ _ _ _ _).1 hks) a8 b8
  obtain ⟨a10, b10, c10⟩ := run_fa _ _ _ _ _ _ _ _ _ a9 b9 htab
  obtain ⟨a11, b11, c11⟩ := openV_fa _ _ _ _ _ _ _ a10 b10 hop
  obtain ⟨a12, b12, c12⟩ := drawsV_fa _ _ _ _ _ _ a11 b11 hdr
  obtain ⟨a13, b13, c13⟩ := sumV_fa _ _ _ _ _ _ _ _ a12 b12 hsum
  subst hG
  have hns : F13.ns = F.ns := by
    rw [c13, c12, c11, c10, c9, c8, c7, c6, c5, c4]; rfl
  have hf := hR.fits
  exact ⟨a13, by rw [hns, hnext]; omega, b13⟩

/-! ## 2. `Room6` (K6's entry form) from `Room` -/

open VerifiableInference.Desc.Kinds.Head.Law (WellLaid Fresh)

/-- K6Hear's `Room6` (lane/head, `FlashVerify/Lane/Head/K6Hear.lean`), body copied: the ledger is
well laid and has room `41 + 8 lt + 4 lPd` from `next` on. -/
def Room6 (lt lPd : ℕ) (F0 : Fork) : Prop := WellLaid F0 ∧ Fresh F0 (41 + 8 * lt + 4 * lPd)

theorem getD_true_of_lt {a : Array Bool} {j : ℕ} (hj : j < a.size) :
    a.getD j true = a.getD j false := by
  simp [Array.getD, hj]

/-- **`Room` gives `Room6`**: `Sized` is `WellLaid` reordered, and `free` on the marks below `ns`
is `FreeIn`. -/
theorem room6_of_room {lt lPd n : ℕ} {F : Fork} (hR : D6.Ret.Room F n)
    (hn : 41 + 8 * lt + 4 * lPd ≤ n) : Room6 lt lPd F := by
  obtain ⟨⟨hv, hm, hg⟩, hfit, hfree⟩ := hR
  refine ⟨⟨hg, hv, hm⟩, by omega, le_refl _, hg, fun j hj1 hj2 => ?_⟩
  have h1 := hfree j hj1
  unfold Filled at h1
  rw [getD_true_of_lt (by omega)]
  simpa using h1

/-- The link's opened ledger (`LeftQ ns`: sized, `ns` slots, free from `next` up to `ns`) is free
from `next` on. -/
theorem freeAbove_of_leftQ {n : ℕ} {F : Fork} (h : VerifiableInference.OnPublicFiles.LeftQ n F) :
    FreeAbove F := by
  obtain ⟨hS, -, hf⟩ := h
  intro j hj
  unfold Filled
  by_cases hjs : j < F.gotF.size
  · have h1 := hf j hj (by rw [← hS.2.2]; exact hjs)
    rw [getD_true_of_lt hjs] at h1
    simp [h1]
  · simp [Array.getD, hjs]

/-- **The link's opened ledger has room** `k` when `next + k ≤ ns`. -/
theorem room_of_leftQ {n k : ℕ} {F : Fork} (h : VerifiableInference.OnPublicFiles.LeftQ n F)
    (hk : F.next + k ≤ n) : D6.Ret.Room F k :=
  ⟨h.1, by have := h.2.1; omega, freeAbove_of_leftQ h⟩

/-! ## 3. The K3 decide lays a ledger with room -/

/-- **`decideVia` checks the seat ledger's `next`**: an accept lays a `hearVia` return from a
ledger whose `next` is the place's `first`. -/
theorem decideVia_first {S Cl : Type} (seat : VerifiableInference.Desc.K3.Seat S Cl)
    (p : VerifiableInference.Desc.First.Look.P) (s s' : S) (rs : List Fmt.RoundView)
    (h : VerifiableInference.Desc.K3.Law.decideVia seat p s rs = .ok s') :
    ∃ (F G : Fork) (fo : Heard), seat.fork s = some F ∧ F.next = p.first ∧
      hearVia p F rs = some (fo, G) ∧ s' = seat.put s fo G := by
  unfold VerifiableInference.Desc.K3.Law.decideVia at h
  obtain ⟨F, hF, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, -, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, -, h⟩ := K3ForK4.bind_ok h
  obtain ⟨_, hn, h⟩ := K3ForK4.bind_ok h
  obtain ⟨x, hx, h⟩ := K3ForK4.bind_ok h
  have hb : (F.next == p.first) = true := by
    cases hc : (F.next == p.first)
    · simp [VerifiableInference.Desc.need, hc] at hn
    · rfl
  exact ⟨F, x.2, x.1, K3ForK4.named_ok hF, beq_iff_eq.1 hb, K3ForK4.named_ok hx,
    (Except.ok.inj h).symm⟩

/-- **K3's lay leaves room** (the room half of K3-lay's owed fact): an accepted K3 decide from a
seat ledger that is sized, free from `next` on, and has `p.first + elems h + m ≤ ns`, lays
`hearVia`'s ledger with `Room m`. -/
theorem lay_room {S Cl : Type} (seat : VerifiableInference.Desc.K3.Seat S Cl)
    {p : VerifiableInference.Desc.First.Look.P} {h : Shape} (hs : p.shape = some h)
    {s s' : S} {rs : List Fmt.RoundView}
    (hd : VerifiableInference.Desc.K3.Law.decideVia seat p s rs = .ok s')
    {F : Fork} (hF : seat.fork s = some F) (hS : Sized F) (hA : FreeAbove F) {m : ℕ}
    (hfit : p.first + elems h + m ≤ F.ns) :
    ∃ (fo : Heard) (G : Fork), hearVia p F rs = some (fo, G) ∧ s' = seat.put s fo G ∧
      D6.Ret.Room G m := by
  obtain ⟨F', G, fo, hF', hfirst, hv, hput⟩ := decideVia_first seat p s s' rs hd
  have e : F' = F := Option.some.inj (hF'.symm.trans hF)
  rw [e] at hfirst hv
  refine ⟨fo, G, hv, hput, ?_⟩
  obtain ⟨h', hs', -, -, g, hc, -⟩ := (K3Place.hearVia_iff p F rs fo G).1 hv
  have hh : h' = h := Option.some.inj (hs'.symm.trans hs)
  subst hh
  refine course_room hc ⟨hS, ?_, hA⟩
  rw [VerifiableInference.Desc.K3.slots_eq]
  omega

/-- `lay_room` in K6's form. -/
theorem lay_room6 {S Cl : Type} (seat : VerifiableInference.Desc.K3.Seat S Cl)
    {p : VerifiableInference.Desc.First.Look.P} {h : Shape} (hs : p.shape = some h)
    {s s' : S} {rs : List Fmt.RoundView}
    (hd : VerifiableInference.Desc.K3.Law.decideVia seat p s rs = .ok s')
    {F : Fork} (hF : seat.fork s = some F) (hS : Sized F) (hA : FreeAbove F) {lt lPd : ℕ}
    (hfit : p.first + elems h + (41 + 8 * lt + 4 * lPd) ≤ F.ns) :
    ∃ (fo : Heard) (G : Fork), hearVia p F rs = some (fo, G) ∧ s' = seat.put s fo G ∧
      Room6 lt lPd G := by
  obtain ⟨fo, G, hv, hput, hR⟩ := lay_room seat hs hd hF hS hA hfit
  exact ⟨fo, G, hv, hput, room6_of_room hR (le_refl _)⟩

/-! ## 4. The amount is a public-file fact (segment 24, the lookup on the calls) -/

/-- **Upstream's public test `k6PubC` gives the room K6 needs** behind segment 24's lookup on the
calls: `p3.first + elems h3 + takesOf … ≤ p3.ns`; `takesOf _ = 41 + 8 Norm.lt + 4 Norm.lPd` (`rfl`).
`k6PubC X = true` at the stored files is `InScope.k6Pub_in_scope` (class c). -/
theorem head_room_of_pub (X : OnBytes.Model.Verify.Public)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    {p3 : VerifiableInference.Desc.First.Look.P} {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3) :
    p3.first + elems h3 +
      VerifiableInference.Desc.Kinds.Head.Law.takesOf (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) ≤ p3.ns := by
  obtain ⟨-, -, -, -, -, p8, sh8, -, -, hall⟩ :=
    VerifiableInference.Desc.Kinds.Head.Law.k6Pub_says X hX
  obtain ⟨e, r, -⟩ := hall p3 h3 hp hs
  omega

/-- **K3-lay's `Room6` at segment 24** (the room half of `FromK3Lay6`): at the lookup on the calls
`p3` of segment 24, an accepted K3 decide from the link's opened ledger (`LeftQ p3.ns`, class b:
the link's opening) lays a ledger with `Room6 lt lPd` (`ht`: `rfl` at K6's `lt`, `lPd`), given upstream's public test
`k6PubC` (class c). -/
theorem lay_room6_head {S Cl : Type} (seat : VerifiableInference.Desc.K3.Seat S Cl)
    (X : OnBytes.Model.Verify.Public)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    {p3 : VerifiableInference.Desc.First.Look.P} {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3) {s s' : S} {rs : List Fmt.RoundView}
    (hd : VerifiableInference.Desc.K3.Law.decideVia seat p3 s rs = .ok s')
    {F : Fork} (hF : seat.fork s = some F) (hL : VerifiableInference.OnPublicFiles.LeftQ p3.ns F)
    {lt lPd : ℕ} (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf (VerifiableInference.Desc.Kinds.Head.parOf X.hS
          (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd) :
    ∃ (fo : Heard) (G : Fork), hearVia p3 F rs = some (fo, G) ∧ s' = seat.put s fo G ∧
      Room6 lt lPd G := by
  have hpub := head_room_of_pub X hX hp hs
  rw [ht] at hpub
  exact lay_room6 seat hs hd hF hL.1 (freeAbove_of_leftQ hL) (by rw [hL.2.1]; exact hpub)

end FlashVerify.Lane.Lookup.K3LayRoom
