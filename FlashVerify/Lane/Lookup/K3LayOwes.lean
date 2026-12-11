import FlashVerify.Lane.Lookup.K3LaySeat
import FlashVerify.Lane.Lookup.K3LayRoom
import FlashVerify.Lane.Lookup.K3Entry3
import FlashVerify.Lane.Lookup.K3ExitNs
import FlashVerify.Contract.LaneLens

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3-lay's owed fact: `FromK3Lay6` at the end of K3's head-calls lay

Notes: `docs/lane-notes/K3-lay-owes.md`.

K6 (lane/head `K6Hear.FromK3Lay6`) needs, of the record at its entry, the seat (`Head.given … = .ok g`)
and the room (`Room6 lt lPd` of the record's ledger). Both are laid by K3's decide at the head link's
calls place (segment 24, `seatCalls`). This file joins the seat half (`K3LaySeat.given_decide`) and the
room half (`K3LayRoom.lay_room6_head`):

1. `fromK3Lay6_of_decide`: the core theorem, on the record `S`.
2. `owes_local`: the same in local terms over any K3 local spec `L3` whose record is `rec3 : L3.σ → S`
   and whose segment is the decide (4.4's L_c ruling: no post-block state is mentioned).
3. `k3LayOwes`: a `Join.K3LayOwes` for any handover whose `FromK3Lay6` is this one.

Every premise, with its class: (a) circuit check, (b) earlier chunk's guarantee, (c) public-file fact.
-/

namespace FlashVerify.Lane.Lookup.K3LayOwes

open OnBytes.Model (Aff Fork)
open OnBytes.Model.Forest (Shape Heard)
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K3 (seatCalls)
open VerifiableInference.Desc.K3.Law (decideVia)
open FlashVerify.Lane.Lookup.K3LaySeat (seatSh given_decide decideVia_calls put_calls)
open FlashVerify.Lane.Lookup.K3LayRoom (Room6 lay_room6_head)
open FlashVerify.Lane.Lookup.K3ExitNs (exit_ns)

/-! ## 0. K6's form, restated with identical bodies (lane/head `K6Hear.FromK3Lay6`, swap by `rfl`) -/

/-- **What K6 reads of the record** (body as lane/head `K6Hear.FromK3Lay6 p L lt lPd nsP s`). -/
structure FromK3Lay6 {T : Type} (p : VerifiableInference.Desc.Kinds.Head.Par)
    (L : VerifiableInference.Desc.Kinds.Head.Seat T) (lt lPd nsP : ℕ) (s : T) : Prop where
  seat : ∃ g, VerifiableInference.Desc.Kinds.Head.given p L s = .ok g
  room : Room6 lt lPd (L.ledger s)
  ns : (L.ledger s).ns = nsP

/-! ## 1. The core theorem -/

/-- **K3's decide at segment 24's calls place lays what K6 reads.**
Premises and classes:
* `hd` (a): the decide accepts (K3-lay's spec step; the circuit's guarantee, owner Lookup);
* `he` (b): `Entry3` (see there);
* `hp`, `hs` (c): `p3` is the stored plan's lookup on the calls of segment 24 with shape `h3`;
* `hX` (c): `k6PubC X = true`, closed at the stored files by upstream
  `Head.Law.InScope.k6Pub_in_scope`;
* `hcensus` (c): `seatSh p h3 = true ∧ 0 < h3.v` at the stored head plan `p` and the place's shape:
  the `K3SeatCensus` fact (by `decide`, owner Lookup, Sonnet worker);
* `ht` (c, definitional): `takesOf (parOf X.hS (workOf X)) = 41 + 8 lt + 4 lPd`, `rfl` at K6's
  instance. -/
theorem fromK3Lay6_of_decide {Cl : Type} (claim : Aff → Cl)
    (X : OnBytes.Model.Verify.Public) (p : VerifiableInference.Desc.Kinds.Head.Par)
    (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
    {p3 : VerifiableInference.Desc.First.Look.P} {h3 : Shape}
    (hp : VerifiableInference.Desc.First.Look.placeAt X 24 false = some p3)
    (hs : p3.shape = some h3)
    (hX : VerifiableInference.Desc.Kinds.Head.Law.k6PubC X = true)
    (hcensus : seatSh p h3 = true ∧ 0 < h3.v)
    {lt lPd : ℕ}
    (ht : VerifiableInference.Desc.Kinds.Head.Law.takesOf
      (VerifiableInference.Desc.Kinds.Head.parOf X.hS
        (VerifiableInference.Desc.Kinds.Head.Law.workOf X)) = 41 + 8 * lt + 4 * lPd)
    {Z : VerifierAndGoals.PublicFiles} {lay : Option ByteArray}
    (hZ : VerifierAndGoals.InScope Z = true)
    (hXZ : OnBytes.Model.Verify.publicOf Z.pol Z.KL lay = .ok X)
    {s s' : S} {rs : List Fmt.RoundView} (he : Entry3 p3 s)
    (hd : decideVia (seatCalls claim) p3 s rs = .ok s') :
    FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd X.H.ns s' := by
  refine ⟨given_decide claim p3 p h6 iU3 s s' rs h3 hs hcensus.2 hcensus.1 he.reply hd, ?_, exit_ns claim h6 iU3 hZ hXZ hp he hd⟩
  obtain ⟨F, -, -, hF, hn, -, -, -, -⟩ := decideVia_calls claim p3 s s' rs hd
  obtain ⟨fo, G, -, hput, hR⟩ :=
    lay_room6_head (seatCalls claim) X hX hp hs hd (F := F) hF (he.left F hF) ht
  have hG : s'.fork? = some G := by
    rw [hput]
    exact (put_calls s F G fo hF hn).1
  have hl : (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3).ledger s' = G := by
    show s'.fork?.getD {} = G
    rw [hG]
    rfl
  rw [hl]
  exact hR

/-! ## 2. Local terms (4.4's L_c ruling) -/

section Local

variable {Cl : Type} (claim : Aff → Cl) (X : OnBytes.Model.Verify.Public)
  (p : VerifiableInference.Desc.Kinds.Head.Par) (h6 : OnBytes.Model.Head.Shape) (iU3 : ℕ)
  (p3 : VerifiableInference.Desc.First.Look.P) (lt lPd nsP : ℕ)

/-- **The predicate K3 owes, on its local state** (`rec3` reads the record out of K3's local state):
`FromK3Lay6` at the stored head seat. Mentions K3's local state only. -/
def Owes {σ : Type} (rec3 : σ → S) (t : σ) : Prop :=
  FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP (rec3 t)

/-- **K3-lay's owed fact in local terms.** Over any local spec `L3` with record `rec3` and a span
`a … b` whose segments are the decide at `p3` (`hlay`, class (a): K3-lay's local step spec, owner
Lookup's K3-lay chunk, not yet built), every segment from an `Entry3` state ends in `Owes`. Proved at
the block's end cut; no post-block chain state appears (the carry to `k₆` is the block owner's
`Carry`, class (b)). The (c) premises are as in `fromK3Lay6_of_decide`. -/
theorem owes_local {h3 : Shape}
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
    {L3 : FlashVerify.Contract.SeqSpec} (rec3 : L3.σ → S) (a b : ℕ)
    (hlay : ∀ t t', L3.Segment a b t t' →
      ∃ rs, decideVia (seatCalls claim) p3 (rec3 t) rs = .ok (rec3 t')) :
    ∀ t t', Entry3 p3 (rec3 t) → L3.Segment a b t t' → Owes p h6 iU3 lt lPd nsP rec3 t' := by
  intro t t' he hseg
  obtain ⟨rs, hd⟩ := hlay t t' hseg
  have := fromK3Lay6_of_decide claim X p h6 iU3 hp hs hX hcensus ht hZ hXZ he hd
  subst hns
  exact this

/-! ## 3. The `K3LayOwes` record for a handover -/

/-- **`Join.K3LayOwes` from the core theorem**, for any handover `h` whose record is `S`, whose
`FromK3Lay6` is this one at the stored head seat (`hFr`, `rfl` once lane/head's is swapped in), and
whose K3 lens reads the record (`hrec`, class (c) of the lens: K3-lay writes the record). The K3
span `lpos lo … lpos k₆` must be the decide (`hlay`, class (a)). -/
def k3LayOwes {h3 : Shape}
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
    {Q L3 L6 : FlashVerify.Contract.SeqSpec} (h : FlashVerify.Contract.Join.Handover Q L3 L6 S)
    (hFr : ∀ s, h.FromK3Lay6 s ↔
      FromK3Lay6 p (VerifiableInference.Desc.Kinds.Head.seatAt h6 iU3) lt lPd nsP s)
    (rec3 : L3.σ → S) (hrec : ∀ s, h.recOf s = rec3 (h.ℓ3.get s))
    (hlay : ∀ t t', L3.Segment (h.ℓ3.lpos h.ℓ3.lo) (h.ℓ3.lpos h.k₆) t t' →
      ∃ rs, decideVia (seatCalls claim) p3 (rec3 t) rs = .ok (rec3 t')) :
    FlashVerify.Contract.Join.K3LayOwes h (fun t => Entry3 p3 (rec3 t)) where
  rec3 := rec3
  hrec := hrec
  owes t t' he hseg :=
    (hFr _).2 (owes_local claim X p h6 iU3 p3 lt lPd nsP hp hs hX hcensus ht hns hZ hXZ rec3 _ _ hlay t t' he hseg)

end Local

end FlashVerify.Lane.Lookup.K3LayOwes
