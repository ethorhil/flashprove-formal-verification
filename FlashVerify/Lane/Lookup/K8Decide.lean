/-
K8-6: the decision of K8's draw block (`Desc/First/K8/Hear.lean:138`, `decide`), with the drawn
trits `cfF` abstract.

`decide` on one round passes exactly when the seven checks before the draw hold
((a) parts closed, (b) nothing owed, (c) not drawn, (d)-(f) the record's matrices, rows, columns
and combinations are the place's, (t) `tabs`), and then its result is `seat.lay` of the drawn trits
and the place's first columns. The trits enter only through `lay`: the checks read the record and
the place alone. So a chunk can check `Pre` on the carried record and leave `cfF` as the recipe
`trits ρ_K8` (contract 16.2 rule 1; lane note K8-0), recomputed in the door chunk.
-/
import Johnson.Desc.First.K8.Hear

namespace FlashVerify.Lane.Lookup.K8Decide

open VerifiableInference.Desc
open VerifiableInference.Desc.First.K8

variable {S Cl : Type}

/-- The checks before the draw: (a), (b), (c), (d), (e), (f), (t). They read the record and the
place only, never a drawn value. -/
def Pre (seat : Seat S) (p : Par) (s : S) : Prop :=
  seat.closed s = true ∧ seat.nothingOwed s = true ∧ seat.drawn s = false ∧
    seat.matrices s = p.ks.length ∧ seat.ks s = p.ks ∧ seat.ms s = p.ms ∧
    seat.tau s = p.tau ∧ seat.tabs s = tabs p

instance (seat : Seat S) (p : Par) (s : S) : Decidable (Pre seat p s) := by
  unfold Pre; infer_instance

/-- **K8-6.** On one round, `decide` is: the checks, then `lay` of the drawn trits. -/
theorem decide_one (seat : Seat S) (p : Par) (s : S) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hpre : Pre seat p s) :
    ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s [r] gs =
      seat.lay s r.drawn.trits.toArray (firstColumns p) := by
  obtain ⟨ha, hb, hc, hd, he, hm, hf, ht⟩ := hpre
  simp [approximateRangeProofDrawKind, ha, hb, hc, hd, he, hm, hf, ht]

/-- If any check fails, `decide` refuses, whatever was drawn. -/
theorem decide_refuses (seat : Seat S) (p : Par) (s : S) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hpre : ¬ Pre seat p s) :
    ∃ e, ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s [r] gs = .error e := by
  unfold Pre at hpre
  simp only [approximateRangeProofDrawKind]
  by_cases ha : seat.closed s = true <;> simp [ha] at hpre ⊢
  by_cases hb : seat.nothingOwed s = true <;> simp [hb] at hpre ⊢
  by_cases hc : seat.drawn s = true <;> simp [hc] at hpre ⊢
  by_cases hd : seat.matrices s = p.ks.length <;> simp [hd] at hpre ⊢
  by_cases he : seat.ks s = p.ks <;> simp [he] at hpre ⊢
  by_cases hm : seat.ms s = p.ms <;> simp [hm] at hpre ⊢
  by_cases hf : seat.tau s = p.tau <;> simp [hf] at hpre ⊢
  simp [hpre]

/-- The full characterisation: `decide` on one round gives `s'` iff the checks hold and `lay` of the
drawn trits gives `s'`. -/
theorem decide_ok_iff (seat : Seat S) (p : Par) (s s' : S) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) :
    ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s [r] gs = .ok s' ↔
      Pre seat p s ∧ seat.lay s r.drawn.trits.toArray (firstColumns p) = .ok s' := by
  by_cases hpre : Pre seat p s
  · rw [decide_one seat p s r gs hpre]; exact ⟨fun h => ⟨hpre, h⟩, fun h => h.2⟩
  · obtain ⟨e, he⟩ := decide_refuses (Cl := Cl) seat p s r gs hpre
    rw [he]; exact ⟨fun h => (by cases h), fun h => absurd h.1 hpre⟩

/-- `cfF` abstract: two views of the round with the same trits give the same decision (nothing else
of the round, and no opened column, is read). -/
theorem decide_trits_only (seat : Seat S) (p : Par) (s : S) (r r' : Fmt.RoundView)
    (gs gs' : List (List (Nat × List UInt64))) (h : r.drawn.trits = r'.drawn.trits) :
    ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s [r] gs =
      ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s [r'] gs' := by
  simp [approximateRangeProofDrawKind, h]

/-- Any other number of rounds is refused. -/
theorem decide_not_one (seat : Seat S) (p : Par) (s : S) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (h : rs.length ≠ 1) :
    ∃ e, ((approximateRangeProofDrawKind (Cl := Cl) seat) p).decide s rs gs = .error e := by
  match rs, h with
  | [], _ => exact ⟨_, rfl⟩
  | _ :: _ :: _, _ => exact ⟨_, rfl⟩
  | [_], h => exact absurd rfl h

end FlashVerify.Lane.Lookup.K8Decide
