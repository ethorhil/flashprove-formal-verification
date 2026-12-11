import FlashVerify.Lane.Layers.K5Seat
import Johnson.Desc.First.Att.K5Returns
import Johnson.Desc.Part.MaskedSumTie
import FlashVerify.Contract.State

/-!
# Step 4.6 K5-C: K5's hearing succeeds (the completeness direction)

K5-2 (`K5Rounds.lean`) and upstream's `K5Shape.lean` give one direction: where K5's `hear` returns,
the rounds have the declared shape. A chunk's completeness needs the other one: an honest prover's
rounds make `hear`, and so K5's `decide`, say yes. Upstream has it as `hear_iff`
(`Att/K5Returns.lean`) under the premise `PartReturns` (the masked sumcheck refuses only a shape),
and proves that premise in `Part/MaskedSumTie.lean` (`partReturns`). Here the two are put together,
and carried to K5's decision at the live seat (`K5Seat.decide_iff`):

* **`hear_succeeds`**: under `planOk`, a ledger whose three arrays have their size (`Sized`) and
  whose slots from `F.next` on are free for the stretch (`Free F F.next (slotsOf (script p.own))`),
  rounds of the declared shape (`Fits`, entry for entry: so many canonical scalars, so many drawn
  elements) make `hear` return with every round used and no lead.
* **`hear_some_iff`**: with that room, `hear` returns exactly at the declared shape.
* **`decide_succeeds`**: at the live seat `seatSO`, with nothing owed, an attention link whose
  lookup is laid and whose hearing is not, no mark, and that room: `decide` says yes, and lays
  `laid s a h G` with `hear`'s own record and ledger.
* **`decide_ok_iff_fits`**: under the same seat conditions, `decide` says yes exactly when the
  rounds have the declared shape. So the value the prover sends never bears on K5's yes; only the
  shape does (upstream's reading of `hear_iff`, at the seat).
* **`blockStep_iff`** (any seat): K5's block step (`Contract.blockStep`, the arm's position) says
  yes exactly when `roundsFit`, no column is handed over (`groupsOf_rounds`: K5 stores and opens
  nothing), and `decide` says yes on the rounds without their sealed digest.
  **`blockStep_seat_iff`**: at the live seat with room, exactly when `roundsFit` and `Fits`.
* The stored-plan facts (1072 slots, 162 rounds) are checked by `#eval` and kept in
  `K5Chain.lean` (not committed with this file; see docs/lane-notes/K5-C.md).

`Sized` and `Free` are facts the arm state carries (upstream: "facts that the fold must carry");
they stay premises here, as in upstream.
-/

namespace FlashVerify.Lane.Layers.K5

open OnBytes OnBytes.Model
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn)
open VerifiableInference.Desc.Part.MaskedSum (Fits Free)
open OnBytes.Model.Road (Sized)

/-- **K5's hearing succeeds** on rounds of the declared shape, from a ledger with room. -/
theorem hear_succeeds (p : Par) (hp : planOk p = true) {F : Fork} {rs : List Fmt.RoundView}
    (hz : Sized F) (hfree : Free F F.next (slotsOf (script p.own)))
    (hfit : Fits ((rounds p).map (·.entry)) rs) :
    ∃ h G, hear p.own (F, rs, 0) = some (h, G, [], 0) :=
  hear_returns VerifiableInference.Desc.Part.MaskedSum.partReturns p hp hz hfit hfree

/-- **The hearing returns exactly at the declared shape** (from a ledger with room). -/
theorem hear_some_iff (p : Par) (hp : planOk p = true) {F : Fork} {rs : List Fmt.RoundView}
    (hz : Sized F) (hfree : Free F F.next (slotsOf (script p.own))) :
    (∃ h G, hear p.own (F, rs, 0) = some (h, G, [], 0)) ↔ Fits ((rounds p).map (·.entry)) rs :=
  hear_iff VerifiableInference.Desc.Part.MaskedSum.partReturns p hp hz hfree

/-- The seat's conditions for K5's decision, apart from the hearing. -/
structure SeatOk (s : S) (a : AttOwn) : Prop where
  owed : s.noneWaits = true ∨ s.rowsOwed = none
  here : s.here = .att a
  laidLookup : a.g.isSome = true
  notHeard : a.heard5 = none
  noMark : s.failed = none

/-- **K5's decision says yes** at the live seat, on rounds of the declared shape. -/
theorem decide_succeeds (p : Par) (hp : planOk p = true) {s : S} {a : AttOwn}
    {rs : List Fmt.RoundView} (hs : SeatOk s a) (hz : Sized a.F)
    (hfree : Free a.F a.F.next (slotsOf (script p.own)))
    (hfit : Fits ((rounds p).map (·.entry)) rs) :
    ∃ h G, hear p.own (a.F, rs, 0) = some (h, G, [], 0) ∧
      decide seatSO p s rs = .ok (laid s a h G) := by
  obtain ⟨h, G, hh⟩ := hear_succeeds p hp hz hfree hfit
  exact ⟨h, G, hh, (decide_iff p s _ rs).2
    ⟨hs.owed, a, h, G, hs.here, hs.laidLookup, hs.notHeard, hs.noMark, hh, rfl⟩⟩

/-- **K5's decision says yes exactly at the declared shape**, under the seat's conditions. -/
theorem decide_ok_iff_fits (p : Par) (hp : planOk p = true) {s : S} {a : AttOwn}
    {rs : List Fmt.RoundView} (hs : SeatOk s a) (hz : Sized a.F)
    (hfree : Free a.F a.F.next (slotsOf (script p.own))) :
    (∃ s', decide seatSO p s rs = .ok s') ↔ Fits ((rounds p).map (·.entry)) rs := by
  constructor
  · rintro ⟨s', hd⟩
    obtain ⟨-, a', h, G, ha', -, -, -, hh, -⟩ := (decide_iff p s s' rs).1 hd
    rw [hs.here] at ha'
    cases ha'
    exact (hear_some_iff p hp hz hfree).1 ⟨h, G, hh⟩
  · intro hfit
    obtain ⟨h, G, -, hd⟩ := decide_succeeds p hp hs hz hfree hfit
    exact ⟨_, hd⟩


/-- Upstream's `noDigest` (a round without its sealed digest). -/
abbrev noDigestK5 : Fmt.RoundView → Fmt.RoundView := VerifiableInference.Desc.noDigest

/-! ## K5's block as the arm's position (`Contract.blockStep`)

K5's declared rounds store and open nothing, so the block step reads no column: it says yes
exactly when the rounds fit (`roundsFit`), no column is handed over, and `decide` (shown the rounds
without the sealed digest) says yes. -/

open VerifiableInference.Desc (Block roundsFit groupsOf noDigest need named) in
/-- K5's declared rounds own no column group. -/
theorem groupsOf_rounds (ft : Nat) (p : Par) (ds : List Fmt.Drawn) : groupsOf ft (rounds p) ds = [] := by
  unfold rounds
  generalize entriesOf 0 (script p.own) = es
  induction es generalizing ds with
  | nil => cases ds <;> rfl
  | cons e es ih =>
    cases ds with
    | nil => rfl
    | cons R Rs => exact (ih Rs)

open VerifiableInference.Desc (Block roundsFit groupsOf noDigest need named) in
/-- **K5's block step** (any seat, any claims): the rounds fit, no column, and `decide` says yes. -/
theorem blockStep_iff {S' Cl : Type} (ft : Nat) (seat : Seat S')
    (claims : List (String × (Nat → S' → Except String (List Cl × S')))) (p : Par) (s s' : S')
    (rs : List Fmt.RoundView) (cols : List VerifiableInference.Desc.OpenedColumn) :
    FlashVerify.Contract.blockStep ft (attentionKind seat claims p) s (rs, cols) = some s' ↔
      roundsFit (rounds p) rs = true ∧ cols = [] ∧
        VerifiableInference.Desc.First.Att.P.decide seat p s (rs.map noDigest) = .ok s' := by
  unfold FlashVerify.Contract.blockStep Block.step
  show (match (do
      need "the rounds" (roundsFit (rounds p) rs)
      let groups := groupsOf ft (rounds p) (rs.map (·.drawn))
      let want := groups.flatMap id
      let got := cols.take want.length
      need "the columns" (got.map (fun c => (c.1, c.2.1, c.2.2.length)) == want)
      let s' ← VerifiableInference.Desc.First.Att.P.decide seat p s (rs.map noDigest)
      pure (s', want.length) : Except String (S' × Nat)) with
    | .ok (s', k) => if k = cols.length then some s' else none
    | .error _ => none) = some s' ↔ _
  rw [groupsOf_rounds]
  cases hr : roundsFit (rounds p) rs with
  | false => simp [need, bind, Except.bind]
  | true =>
    cases hd : VerifiableInference.Desc.First.Att.P.decide seat p s (rs.map noDigest) with
    | error e => simp [need, bind, Except.bind]
    | ok t =>
      simp only [need, bind, Except.bind, pure, Except.pure, if_true, List.flatMap_nil,
        List.length_nil, List.take_zero, List.map_nil, beq_self_eq_true, true_and, Except.ok.injEq]
      constructor
      · intro h
        by_cases hc : 0 = cols.length
        · rw [if_pos hc] at h
          exact ⟨List.eq_nil_of_length_eq_zero hc.symm, Option.some.inj h⟩
        · rw [if_neg hc] at h; cases h
      · rintro ⟨rfl, rfl⟩
        rfl

/-- The sealed digest is not part of a round's shape. -/
theorem fits_noDigest : ∀ (es : List Fmt.Entry) (rs : List Fmt.RoundView),
    Fits es (rs.map noDigestK5) ↔ Fits es rs
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | _ :: es, _ :: rs => and_congr Iff.rfl (fits_noDigest es rs)

open VerifiableInference.Desc (roundsFit) in
/-- **K5's block step at the live seat, completeness and soundness in one**: under the seat's
conditions and a ledger with room, the step on `(rs, [])` says yes exactly when the rounds fit
(`roundsFit`) and have the declared shape (`Fits`). -/
theorem blockStep_seat_iff {Cl : Type} (ft : Nat)
    (claims : List (String × (Nat → S → Except String (List Cl × S)))) (p : Par) (hp : planOk p = true)
    {s : S} {a : AttOwn} (rs : List Fmt.RoundView) (hs : SeatOk s a) (hz : Sized a.F)
    (hfree : Free a.F a.F.next (slotsOf (script p.own))) :
    (∃ s', FlashVerify.Contract.blockStep ft (attentionKind seatSO claims p) s (rs, []) = some s') ↔
      roundsFit (rounds p) rs = true ∧ Fits ((rounds p).map (·.entry)) rs := by
  simp only [blockStep_iff, true_and]
  constructor
  · rintro ⟨s', hr, hd⟩
    exact ⟨hr, (fits_noDigest _ rs).1 ((decide_ok_iff_fits p hp hs hz hfree).1 ⟨s', hd⟩)⟩
  · rintro ⟨hr, hf⟩
    obtain ⟨s', hd⟩ := (decide_ok_iff_fits p hp hs hz hfree).2 ((fits_noDigest _ rs).2 hf)
    exact ⟨s', hr, hd⟩

end FlashVerify.Lane.Layers.K5
