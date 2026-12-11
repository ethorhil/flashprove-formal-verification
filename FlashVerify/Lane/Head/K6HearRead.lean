import FlashVerify.Lane.Head.K6HeardCoef
import FlashVerify.Lane.Head.K6Chunk
import FlashVerify.Lane.Head.RoundChannel.DrawsCanonical
import Johnson.Desc.Kinds.Law.K6Returns

/-!
# K6's hearing at rounds READ by RC-1: `Canonical`'s draws half discharged

`K6HeardCoef.hearAt6_decide` / `forms6_decide` take `Canonical rs` with `rs` a free binder, and
before this file neither had a caller. This file composes them with K6's read, in the form
`K6Chunk.k6_blockStep` takes it: `readRounds … = some (rs, c')` and `K6Decided … (rs.map noDigest) …`.
At those rounds `Canonical`'s draws half is a theorem (`canonical_noDigest_of_readRounds`, from the
draw rules), so only its **vals half** (`.e` items of the witness's values: Prox's third of `wordsOK`,
or a `canonicalWord` check) is left as a hypothesis, beside `hearAt6_decide`'s own `hW`, `hlt`, `hG`.

**Scope.** These are compositions, not closures: they move the draws half out of the premise list for
any consumer that holds K6's read. They have no consumer of their own yet.
-/

namespace FlashVerify.Lane.Head.K6HearRead

open VerifiableInference.Desc
open VerifiableInference.Desc.Kinds
open VerifiableInference.Desc.Kinds.Head
open VerifiableInference.Desc.Kinds.Head.Law
open FlashVerify.Contract (ChainCarry)
open FlashVerify.Lane.Head.RoundChannel (readRounds canonical_noDigest_of_readRounds)
open FlashVerify.Lane.Head.K6Chunk (K6Decided k6_decided_iff)
open FlashVerify.Lane.Head.K6HeardCoef (hearAt6_decide forms6_decide)
open FlashVerify.Lane.Head.K6FormOK (HearAt6 EntsFit6 Counts6 Forms6)
open First (S)

local notation "Cl" => VerifiableInference.Desc.Claim

/-- **`HearAt6` at K6's read rounds**: `hearAt6_decide` with its `Canonical` premise reduced to the
vals half. -/
theorem hearAt6_read (h : OnBytes.Model.Head.Shape) (iU3 work link piece : ℕ) (look : K3.Seat S Cl)
    (lab : ℕ) {c c' : ChainCarry} {ws : List (List Fmt.ItemValue × ℕ)}
    {s0 s : S} {rs : List Fmt.RoundView} {g : Given} {bh : Behind} {x : Places}
    (hrd : readRounds lab c (kindWithJoin look (seatAt h iU3) link piece (parOf h work)).rounds ws =
      some (rs, c'))
    (hdec : K6Decided (seatAt h iU3) (parOf h work) s0 (rs.map noDigest) s)
    (hv : ∀ r ∈ rs, ∀ y, Fmt.ItemValue.e y ∈ r.vals → OnBytes.okE (OnBytes.E.ofTriple y) = true)
    (hW : WellLaid ((seatAt h iU3).ledger s0))
    (hlt : lettersAt (parOf h work) (seatAt h iU3) s = .ok (g, bh, x))
    (hG : ((seatAt h iU3).ledger s).next ≤ FlashVerify.Contract.P) : HearAt6 g bh :=
  hearAt6_decide h iU3 work link piece look
    ((k6_decided_iff look (seatAt h iU3) link piece (parOf h work) s0 s _).mpr hdec) hW
    (canonical_noDigest_of_readRounds hrd hv) hlt hG

/-- **`Forms6` at K6's read rounds**: `forms6_decide` with the same reduction. -/
theorem forms6_read (h : OnBytes.Model.Head.Shape) (iU3 work link piece : ℕ) (look : K3.Seat S Cl)
    (lab : ℕ) {c c' : ChainCarry} {ws : List (List Fmt.ItemValue × ℕ)}
    {s0 s : S} {rs : List Fmt.RoundView} {g : Given} {bh : Behind} {x : Places}
    (hrd : readRounds lab c (kindWithJoin look (seatAt h iU3) link piece (parOf h work)).rounds ws =
      some (rs, c'))
    (hdec : K6Decided (seatAt h iU3) (parOf h work) s0 (rs.map noDigest) s)
    (hv : ∀ r ∈ rs, ∀ y, Fmt.ItemValue.e y ∈ r.vals → OnBytes.okE (OnBytes.E.ofTriple y) = true)
    (hW : WellLaid ((seatAt h iU3).ledger s0))
    (hlt : lettersAt (parOf h work) (seatAt h iU3) s = .ok (g, bh, x))
    (hG : ((seatAt h iU3).ledger s).next ≤ FlashVerify.Contract.P)
    (HE : EntsFit6 g bh x) (HN : Counts6 g bh x) : Forms6 g bh x :=
  forms6_decide h iU3 work link piece look
    ((k6_decided_iff look (seatAt h iU3) link piece (parOf h work) s0 s _).mpr hdec) hW
    (canonical_noDigest_of_readRounds hrd hv) hlt hG HE HN

/-! ## `hG` from the ledger's `ns` (Head's link (i) of three)

`hG` (the ledger's `next ≤ P` at K6's exit) splits into: (i) the hearing takes its count inside the
ledger's room, so the returned ledger's `next ≤ ns` — Head's, below; (ii) the ledger's `ns` is the
stored plan's `X.H.ns` — producer is K3-lay's exit (open which part owes it); (iii) `X.H.ns ≤ P` —
Batch's stored-sizes family (upstream `plan_in_scope` gives `X.H.ns = 3570`). Here (ii)+(iii) arrive
as the one hypothesis `hns : ledger.ns ≤ P`. -/

/-- **`HearAt6` at K6's read rounds, `hG` replaced by the room and `ns`.** Link (i) is upstream's
`Law.k6_takes` (`K6Returns.lean:133`: at the stored seat, behind a passed plan test, the hearing takes
exactly `41 + 8 lt + 4 lPd` slots, `lt` read at `(parOf h work).sizes`), with `Fresh` (that many are
free from `next`); so the exit ledger's `next ≤ ns`, and `hns` (links (ii)+(iii)) gives `≤ P`.
Hypotheses: the plan test `hplan`, `WellLaid`/`Fresh` at entry (K6's `Room6`, from K3-lay's exit),
`hns`, and as before the vals half and `hlt`. -/
theorem hearAt6_room (h : OnBytes.Model.Head.Shape) (iU3 work link piece : ℕ) (look : K3.Seat S Cl)
    (lab : ℕ) {c c' : ChainCarry} {ws : List (List Fmt.ItemValue × ℕ)}
    {s0 s : S} {rs : List Fmt.RoundView} {g : Given} {bh : Behind} {x : Places}
    (hrd : readRounds lab c (kindWithJoin look (seatAt h iU3) link piece (parOf h work)).rounds ws =
      some (rs, c'))
    (hdec : K6Decided (seatAt h iU3) (parOf h work) s0 (rs.map noDigest) s)
    (hv : ∀ r ∈ rs, ∀ y, Fmt.ItemValue.e y ∈ r.vals → OnBytes.okE (OnBytes.E.ofTriple y) = true)
    (hplan : (parOf h work).ok = true)
    (hW : WellLaid ((seatAt h iU3).ledger s0))
    (hf : letI : Sizes := (parOf h work).sizes
      Fresh ((seatAt h iU3).ledger s0) (41 + 8 * Norm.lt + 4 * Norm.lPd))
    (hlt : lettersAt (parOf h work) (seatAt h iU3) s = .ok (g, bh, x))
    (hns : ((seatAt h iU3).ledger s0).ns ≤ FlashVerify.Contract.P) : HearAt6 g bh := by
  have hd := (k6_decided_iff look (seatAt h iU3) link piece (parOf h work) s0 s _).mpr hdec
  have hc := canonical_noDigest_of_readRounds hrd hv
  obtain ⟨g', y, H, F, left, s1, s2, hg, -, hh, hle, e1, e2, he⟩ :=
    (K6Step.k6_decide look (seatAt h iU3) link piece (parOf h work) s0 s _).mp hd
  obtain rfl : left = [] := List.isEmpty_iff.mp hle
  have t := k6_takes h iU3 work hplan hW g' hg hh
  have hnext : F.next ≤ ((seatAt h iU3).ledger s0).ns := by
    have h1 := t.next
    have h2 := hf.1
    omega
  obtain ⟨-, hH, hgv, -⟩ := seatBack_at h iU3 work s0 g' _ [] F H _ s1 s2 hg hW hc hh e1 e2
  rw [← he] at hH hgv
  obtain ⟨hg2, H', hH', rfl⟩ := K6HeardCoef.lettersAt_heard hlt
  rw [hgv, hg] at hg2
  cases hg2
  rw [hH] at hH'
  cases hH'
  exact ⟨_, F, _, [], H, hW, hh, rfl, Nat.le_trans hnext hns⟩

end FlashVerify.Lane.Head.K6HearRead
