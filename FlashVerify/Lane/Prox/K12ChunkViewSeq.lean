import FlashVerify.Lane.Prox.K12ChunkViewRel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-! A local adapter to the equality-only MS-1 interface. Successful quotient
segments lift to executable RAW segments from any ordered representative.
Thus equivalence never replaces the `Runs` required by the arm theorem.
All witnesses are the original sequence witnesses. -/
namespace FlashVerify.Lane.Prox.K12ChunkViewSeq

open FlashVerify.Contract K12ChunkViewRel

variable (Q : SeqSpec) (E : Q.σ → Q.σ → Prop) (he : Equivalence E)
  (StoreOrder : Q.σ → Prop)

/-- Local per-part congruence interface (K12-CI). This concerns one actual
executable step with the SAME witness, not a circuit or a whole-run premise. -/
structure StepView : Prop where
  order_step : ∀ k s w t, StoreOrder s → Q.step k s w = some t → StoreOrder t
  step_view : ∀ k s t w s', StoreOrder s → StoreOrder t → E s t →
    Q.step k s w = some s' → ∃ t', Q.step k t w = some t' ∧ E s' t'

/-- Ordered execution is only a semantic restriction. Order is already a
conjunct of the cut relation and is preserved by the part proofs. -/
noncomputable def ordered : SeqSpec where
  σ := Ordered Q.σ StoreOrder
  ω := Q.ω
  len := Q.len
  inh := Q.inh
  step k s w := by
    classical
    exact (Q.step k s.val w).bind fun t =>
      if ht : StoreOrder t then some ⟨t, ht⟩ else none

theorem ordered_step (ci : StepView Q E StoreOrder) (k : Nat)
    (s : Ordered Q.σ StoreOrder) (w : Q.ω k) (t : Q.σ)
    (ht : Q.step k s.val w = some t) :
    (ordered Q StoreOrder).step k s w = some ⟨t, ci.order_step k s.val w t s.property ht⟩ := by
  classical
  simp only [ordered, ht, Option.bind_some, dif_pos (ci.order_step k s.val w t s.property ht)]

def cls (s : Ordered Q.σ StoreOrder) : Quotient (orderedSetoid E he StoreOrder) :=
  Quotient.mk _ s

theorem mapped_step_eq (ci : StepView Q E StoreOrder) (k : Nat) (w : Q.ω k)
    (s t : Ordered Q.σ StoreOrder) (hst : E s.val t.val) :
    ((ordered Q StoreOrder).step k s w).map (cls Q E he StoreOrder) =
      ((ordered Q StoreOrder).step k t w).map (cls Q E he StoreOrder) := by
  cases hs : Q.step k s.val w with
  | none =>
    cases ht : Q.step k t.val w with
    | none => simp [ordered, hs, ht]
    | some t' =>
      obtain ⟨s', h, _⟩ := ci.step_view k t.val s.val w t' t.property s.property (he.symm hst) ht
      rw [hs] at h
      contradiction
  | some s' =>
    obtain ⟨t', ht, he'⟩ := ci.step_view k s.val t.val w s' s.property t.property hst hs
    rw [ordered_step Q E StoreOrder ci k s w s' hs,
      ordered_step Q E StoreOrder ci k t w t' ht]
    exact congrArg some (Quotient.sound he')

/-- A well-defined executable step on view classes, using only K12-CI's
per-part congruence. This is a semantic proof adapter; no quotient is exported
as a circuit cell or witness. -/
noncomputable def seq (ci : StepView Q E StoreOrder) : SeqSpec where
  σ := Quotient (orderedSetoid E he StoreOrder)
  ω := Q.ω
  len := Q.len
  inh := Q.inh
  step k q w := Quotient.lift
    (fun s => ((ordered Q StoreOrder).step k s w).map (cls Q E he StoreOrder))
    (fun s t hst => mapped_step_eq Q E he StoreOrder ci k w s t hst) q

theorem step_class (ci : StepView Q E StoreOrder) (k : Nat)
    (s : Ordered Q.σ StoreOrder) (w : Q.ω k) :
    (seq Q E he StoreOrder ci).step k (cls Q E he StoreOrder s) w =
      ((ordered Q StoreOrder).step k s w).map (cls Q E he StoreOrder) := rfl

/-- A successful class step executes on the supplied raw representative. -/
theorem lift_step (ci : StepView Q E StoreOrder) (k : Nat)
    (s : Ordered Q.σ StoreOrder) (w : Q.ω k)
    (q : (seq Q E he StoreOrder ci).σ)
    (h : (seq Q E he StoreOrder ci).step k (cls Q E he StoreOrder s) w = some q) :
    ∃ t : Ordered Q.σ StoreOrder, Q.step k s.val w = some t.val ∧ cls Q E he StoreOrder t = q := by
  classical
  rw [step_class] at h
  cases ht : Q.step k s.val w with
  | none => simp [ordered, ht] at h
  | some t =>
    have ho := ci.order_step k s.val w t s.property ht
    rw [ordered_step Q E StoreOrder ci k s w t ht] at h
    exact ⟨⟨t, ho⟩, rfl, Option.some.inj h⟩

/-- Crucially, the result is a raw run from `s`, not merely a run from some
representative in its class. This is enough for forward ChunkSpecR. -/
theorem lift_runFrom (ci : StepView Q E StoreOrder)
    (ws : ∀ k, Q.ω k) : ∀ (n k : Nat) (s : Ordered Q.σ StoreOrder)
    (q : (seq Q E he StoreOrder ci).σ),
    (seq Q E he StoreOrder ci).runFrom ws k n (cls Q E he StoreOrder s) = some q →
    ∃ t : Ordered Q.σ StoreOrder, Q.runFrom ws k n s.val = some t.val ∧
      cls Q E he StoreOrder t = q
  | 0, k, s, q, h => ⟨s, rfl, Option.some.inj h⟩
  | n + 1, k, s, q, h => by
    obtain ⟨q', hstep, hrest⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s', hs', hq'⟩ := lift_step Q E he StoreOrder ci k s (ws k) q' hstep
    rw [← hq'] at hrest
    obtain ⟨t, ht, hq⟩ := lift_runFrom ci ws n (k + 1) s' q hrest
    refine ⟨t, ?_, hq⟩
    simp only [SeqSpec.runFrom, hs', Option.bind_some]
    exact ht

theorem lift_segment (ci : StepView Q E StoreOrder) (a b : Nat)
    (s : Ordered Q.σ StoreOrder) (q : (seq Q E he StoreOrder ci).σ)
    (h : (seq Q E he StoreOrder ci).Segment a b (cls Q E he StoreOrder s) q) :
    ∃ t : Ordered Q.σ StoreOrder, Q.Segment a b s.val t.val ∧ cls Q E he StoreOrder t = q := by
  obtain ⟨ws, hw⟩ := h
  obtain ⟨t, ht, hq⟩ := lift_runFrom Q E he StoreOrder ci ws (b - a) a s q hw
  exact ⟨t, ⟨ws, ht⟩, hq⟩

/-- Raw cuts retain their public positions in the class sequence. -/
def cuts (ci : StepView Q E StoreOrder) {N : Nat} (cs : Cuts Q N) :
    Cuts (seq Q E he StoreOrder ci) N where
  pos := cs.pos
  zero := cs.zero
  last := cs.last
  mono := cs.mono

end FlashVerify.Lane.Prox.K12ChunkViewSeq
