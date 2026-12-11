import FlashVerify.Serial.FirstChainRel
import FlashVerify.Lane.Batch.K9Seq

/-!
# K9's full-state carried relation

This refines 4.4's `FirstBlockRel`, retaining its entire statement/live state and serialized
rest. The extra 16 cells are the draw view, tied to the actual `atS` part, including the actual
moments and empty-ledger Bools. Neither flag is assumed true. There is no cut inside this
relation: it is usable throughout the draw/adds/door interval of chunk C.

`CC`/`absCore` is the enclosing chunk's full core layout. This file does not claim to implement
that layout's decoder or its entry/exit hash circuit. `transport` exposes the remaining view
and core transport duties explicitly; the rest/log transport at every `atS.set` is proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Carry

open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)

abbrev Cells := ProvablePair (FirstBlockRel CC absCore).Cells K9Batch.DrawCells

/-- All upstream fields remain represented by the base relation; the extra cells are only a
view, never a substitute for the statement, the fork arrays, or the link context. -/
def rel : StateRelR S where
  Cells := Cells CC absCore
  Rel x s := (FirstBlockRel CC absCore).rel.Rel x.1 s ∧
    ∃ p, atS.get? s = some p ∧ K9Batch.Rel x.2 p
  unique x s t hs ht := (FirstBlockRel CC absCore).rel.unique x.1 s t hs.1 ht.1

theorem cells_size : ProvableType.size (rel CC absCore).Cells = ProvableType.size CC + 36 := by
  change ProvableType.size CC + 20 + 16 = _
  omega

theorem core {x : (rel CC absCore).Cells (F P)} {s : S} (h : (rel CC absCore).Rel x s) :
    absCore x.1.1 = firstCore s := wholeRel_core CC absCore firstParting h.1

theorem part {x : (rel CC absCore).Cells (F P)} {s : S} (h : (rel CC absCore).Rel x s) :
    ∃ p, atS.get? s = some p ∧ K9Batch.Rel x.2 p := h.2

/-- The two flags are the upstream Bools on the represented part, even when they are false. -/
theorem flags {x : (rel CC absCore).Cells (F P)} {s : S} (h : (rel CC absCore).Rel x s) :
    ∃ p, atS.get? s = some p ∧
      x.2.momentsOk = K9Batch.bitOf (K9Batch.momentsOk p.L) ∧
      x.2.ledgerEmpty = K9Batch.bitOf (VerifiableInference.Desc.K9.ledgerEmpty p.F) := by
  obtain ⟨p, hp, hr⟩ := h.2
  exact ⟨p, hp, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem putLink_rest (s : S) (L : OnBytes.Model.LinkCtx) :
    firstRest (s.putLink L) = firstRest s := by
  unfold S.putLink
  split <;> try rfl
  split <;> rfl

theorem putFork_rest (s : S) (f : OnBytes.Model.Fork) :
    firstRest (s.putFork f) = firstRest s := by
  unfold S.putFork
  split <;> try rfl
  split <;> rfl

/-- All K9 writes through `atS` preserve 4.4's rest, including book, roots, out and request. -/
theorem set_rest (s : S) (p : K9Seq.Part) : firstRest (atS.set s p) = firstRest s := by
  change firstRest ((s.putLink p.L).putFork p.F) = firstRest s
  rw [putFork_rest, putLink_rest]

/-- Transport through draw, additions or door once the row has checked its full output core and
draw view. These are cell-layout duties; neither upstream success nor either guard is assumed. -/
theorem transport {x : (rel CC absCore).Cells (F P)} {s : S}
    (h : (rel CC absCore).Rel x s) (p : K9Seq.Part) (c : CC (F P))
    (v : K9Batch.DrawCells (F P))
    (hc : absCore c = firstCore (atS.set s p))
    (hv : ∃ q, atS.get? (atS.set s p) = some q ∧ K9Batch.Rel v q) :
    (rel CC absCore).Rel ((c, x.1.2), v) (atS.set s p) :=
  ⟨wholeRel_frame CC absCore firstParting h.1 (set_rest s p) c hc, hv⟩

/-- The actual draw step, on the full state. Its output core is behind the unchanged rest log.
Round binding to the transcript remains Head/RC-1's duty in the enclosing chunk. -/
theorem draw_step (p : VerifiableInference.Desc.K9.Where) (ft : ℕ) (hrows : p.rows + 1 < P)
    {x : (rel CC absCore).Cells (F P)} {s : S} (h : (rel CC absCore).Rel x s)
    (chi : E3.Ext (F P)) (o : K9Batch.DrawCells (F P))
    (hs : K9Batch.Spec p.rows ⟨x.2, chi⟩ o) :
    ∃ q, atS.get? s = some q ∧
      blockStep ft (VerifiableInference.Desc.K9.drawAlone (Cl := VerifiableInference.Desc.Claim)
        atS p) s ([K9Batch.viewOf chi], []) =
        some (atS.set s (K9Batch.drawPart p.rows (K9Batch.eOf chi) q)) ∧
      K9Batch.Rel o (K9Batch.drawPart p.rows (K9Batch.eOf chi) q) ∧
      firstRest (atS.set s (K9Batch.drawPart p.rows (K9Batch.eOf chi) q)) = firstRest s := by
  obtain ⟨q, hq, hr⟩ := h.2
  obtain ⟨hstep, hout⟩ := K9Batch.draw_step atS p hrows ft hq hr hs
  exact ⟨q, hq, hstep, hout, set_rest s _⟩

end FlashVerify.Lane.Batch.K9Carry
