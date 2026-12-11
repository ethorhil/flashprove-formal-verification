import Johnson.Desc.First.Att.K5Shape
import Johnson.Desc.First.Att.SeatN

/-!
# Step 4.6 K5-3b: K5's `decide` without the driver: seat, left-over, `claimsOkAtO`

Upstream `decide` (`First/Att/K5AttentionKind.lean:191`) runs five tests: "K5.owed", "K5.ledger",
"K5.hear", "K5.left-over", "K5.lay". Upstream `decide_lays` (`K5Shape.lean`) says its yes for any
seat. Here it is worked out at the live seat `seatSO` (`SeatO.lean`) on the first chain's state
`First.S`, as a frame:

* `owed_none_iff`, `ledger_some_iff`, `lay_some_iff`: the seat's three fields in plain terms
  (`lay` needs an open attention link, a lookup already laid, no hearing laid yet, no mark).
* `decide_iff`: `decide seatSO p s rs = .ok s'` iff nothing waits, the link is attention `a`
  with lookup laid, no `heard5`, no mark, `hear p.own (a.F, rs, 0) = some (h, G, [], 0)`, and
  `s'` is `s` with `rowsOwed := none`, ledger `G`, `heard5 := some h`.
* `decide_frame`: behind `decide`, every field of the state but `rowsOwed` and the link's `F`,
  `heard5` is as in front (statement, book, roots, failed, check, out, req, and every other field
  of the attention link).
* `left_over_never`: with as many rounds as `rounds p`, "K5.left-over" never comes (upstream).
* `claimsOkAtO_iff`: the claims' plan test, as its three upstream parts.

The driver `hear` is K5-2's (`K5Rounds.lean`); here it stays opaque.
-/

namespace FlashVerify.Lane.Layers.K5
open OnBytes OnBytes.Model
open VerifiableInference.Desc.First.Att.P
open VerifiableInference.Desc.First (S AttOwn Here)

theorem owed_none_iff (s : S) :
    seatSO.owed s = none ↔ s.noneWaits = true ∨ s.rowsOwed = none := by
  simp only [seatSO]
  split <;> simp_all

theorem ledger_some_iff (s : S) (F : Fork) :
    seatSO.ledger s = some F ↔ ∃ a : AttOwn, s.here = .att a ∧ a.F = F := by
  simp only [seatSO]
  split <;> simp_all

/-- The state `lay` leaves. -/
def laid (s : S) (a : AttOwn) (h : Heard) (G : Fork) : S :=
  { s with rowsOwed := none, here := .att { a with F := G, heard5 := some h } }

theorem lay_some_iff (s s' : S) (h : Heard) (G : Fork) :
    seatSO.lay s h G = some s' ↔ ∃ a : AttOwn, s.here = .att a ∧ a.g.isSome = true ∧
      a.heard5 = none ∧ s.failed = none ∧ s' = laid s a h G := by
  rcases s with ⟨st, book, roots, ro, fl, ck, out, here, req⟩
  cases here with
  | att a =>
    rcases a with ⟨L, F, tl, g, pl, sc, d, x, t, lh, h5⟩
    cases g with
    | none =>
      have e : seatSO.lay ⟨st, book, roots, ro, fl, ck, out, .att ⟨L, F, tl, none, pl, sc, d, x, t, lh, h5⟩, req⟩
        h G = none := rfl
      rw [e]; simp
    | some g =>
      cases h5 with
      | some h0 =>
        have e : seatSO.lay ⟨st, book, roots, ro, fl, ck, out,
          .att ⟨L, F, tl, some g, pl, sc, d, x, t, lh, some h0⟩, req⟩ h G = none := by
          cases fl <;> rfl
        rw [e]; simp
      | none =>
        cases fl with
        | some m =>
          have e : seatSO.lay ⟨st, book, roots, ro, some m, ck, out,
            .att ⟨L, F, tl, some g, pl, sc, d, x, t, lh, none⟩, req⟩ h G = none := rfl
          rw [e]; simp
        | none =>
          have e : seatSO.lay ⟨st, book, roots, ro, none, ck, out,
            .att ⟨L, F, tl, some g, pl, sc, d, x, t, lh, none⟩, req⟩ h G =
              some (laid ⟨st, book, roots, ro, none, ck, out,
                .att ⟨L, F, tl, some g, pl, sc, d, x, t, lh, none⟩, req⟩
                ⟨L, F, tl, some g, pl, sc, d, x, t, lh, none⟩ h G) := rfl
          rw [e]
          constructor
          · intro e'
            exact ⟨_, rfl, rfl, rfl, rfl, (Option.some.inj e').symm⟩
          · rintro ⟨a, ha, -, -, -, rfl⟩
            cases ha
            rfl
  | between => exact ⟨fun e => (nomatch e), fun ⟨_, ha, _⟩ => (nomatch ha)⟩
  | lay _ => exact ⟨fun e => (nomatch e), fun ⟨_, ha, _⟩ => (nomatch ha)⟩
  | head _ => exact ⟨fun e => (nomatch e), fun ⟨_, ha, _⟩ => (nomatch ha)⟩
  | fin _ => exact ⟨fun e => (nomatch e), fun ⟨_, ha, _⟩ => (nomatch ha)⟩
  | mem _ => exact ⟨fun e => (nomatch e), fun ⟨_, ha, _⟩ => (nomatch ha)⟩

/-- **K5's decision at the live seat.** -/
theorem decide_iff (p : Par) (s s' : S) (rs : List Fmt.RoundView) :
    decide seatSO p s rs = .ok s' ↔ (s.noneWaits = true ∨ s.rowsOwed = none) ∧
      ∃ (a : AttOwn) (h : Heard) (G : Fork), s.here = .att a ∧ a.g.isSome = true ∧
        a.heard5 = none ∧ s.failed = none ∧ hear p.own (a.F, rs, 0) = some (h, G, [], 0) ∧
        s' = laid s a h G := by
  rw [decide_lays, owed_none_iff]
  constructor
  · rintro ⟨ho, F, h, G, hl, hh, hy⟩
    obtain ⟨a, ha, rfl⟩ := (ledger_some_iff s F).1 hl
    obtain ⟨a', ha', hg, h5, hf, rfl⟩ := (lay_some_iff s s' h G).1 hy
    rw [ha] at ha'
    cases ha'
    exact ⟨ho, a, h, G, ha, hg, h5, hf, hh, rfl⟩
  · rintro ⟨ho, a, h, G, ha, hg, h5, hf, hh, rfl⟩
    exact ⟨ho, a.F, h, G, (ledger_some_iff s _).2 ⟨a, ha, rfl⟩, hh,
      (lay_some_iff s _ h G).2 ⟨a, ha, hg, h5, hf, rfl⟩⟩

/-- **Frame of `decide`**: only `rowsOwed`, the link's ledger and `heard5` turn. -/
theorem decide_frame {p : Par} {s s' : S} {rs : List Fmt.RoundView} (hd : decide seatSO p s rs = .ok s') :
    s'.st = s.st ∧ s'.book = s.book ∧ s'.roots = s.roots ∧ s'.failed = s.failed ∧ s'.check = s.check ∧
      s'.out = s.out ∧ s'.req = s.req ∧ s'.rowsOwed = none ∧
      ∃ (a : AttOwn) (h : Heard) (G : Fork), s.here = .att a ∧ hear p.own (a.F, rs, 0) = some (h, G, [], 0) ∧
        s'.here = .att { a with F := G, heard5 := some h } ∧ s'.heard5? = some h := by
  obtain ⟨_, a, h, G, ha, _, _, _, hh, rfl⟩ := (decide_iff p s s' rs).1 hd
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, a, h, G, ha, hh, rfl, rfl⟩

/-- With as many rounds as `rounds p`, the hearing leaves no round over. -/
theorem left_over_never (p : Par) (s : S) (rs : List Fmt.RoundView) (hl : rs.length = (rounds p).length) :
    decide seatSO p s rs ≠ .error "K5.left-over" :=
  decide_not_left_over seatSO p s rs hl

/-- The claims' plan test, in its three upstream parts. -/
theorem claimsOkAtO_iff (A : Attention.Plan) :
    claimsOkAtO A = true ↔ padKeyOk (parCOf A).geo = true ∧ (parCOf A).geo.lt ≤ 16 ∧
      dryOk (parCOf A) (((A.seam.Fp.trees[A.iU3]?).map (·.K)).getD 0) (padOfO A.fs)
        (VerifiableInference.Desc.First.Look.planesOk A.fs A.S.cf.lmb) A.fs.dT = true := by
  simp [claimsOkAtO, claimsOk, Bool.and_eq_true, and_assoc]

end FlashVerify.Lane.Layers.K5
