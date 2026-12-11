import FlashVerify.Lane.Prox.K12ChunkAssembly
import FlashVerify.Lane.Prox.K12ChunkViewParts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-! Forward soundness on RAW states for an E-parametric relation, via the
legacy MS-1 compatibility bridge. Concrete Rows/Ends/local producers and
Closure are still K12-C duties, as in K12ChunkAssembly. This file does not
turn those implementation duties into external hypotheses. -/
namespace FlashVerify.Lane.Prox.K12ChunkViewSound

open FlashVerify.Contract FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVmM K12ChunkViewRel
open Air.Flat

section Forward
variable {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (R : StateRelE Q.σ E)
  {nP nO N L : Nat} (cs : Cuts Q N) (sb : StateBytes R.Cells L)
  (Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)

/-- Contract 18's forward clause. The endpoint relation is up to E, but
the execution between the endpoints remains an actual raw Q.Segment. -/
def Forward (c : ChunkPub nP nO (F P)) : Prop :=
  ∀ (x : R.Cells (F P)) (s : Q.σ),
    digestOf c.digIn = stateHash (sb.enc x) → R.Rel x s →
      (∃ (y : R.Cells (F P)) (t : Q.σ),
        digestOf c.digOut = stateHash (sb.enc y) ∧ R.Rel y t ∧
        Q.Segment (cs.pos i.val) (cs.pos (i.val + 1)) s t ∧
        (i.val + 1 = N → Finish c.pub y)) ∨ HashCollision

/-- `Forward` is exactly the shared (contract 18, E-parametric) `ChunkSpecR`'s
forward clause. -/
theorem forward_of_chunkSpecR (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (c : ChunkPub nP nO (F P)) (h : ChunkSpecR R cs sb Start Finish i c) :
    Forward R cs sb Finish i c := h.2

/-- At a non-first global cut (the lead's rule: K12's chunks are never the run's
first chunk, which is 4.7's), `Forward` is the whole shared `ChunkSpecR`. -/
theorem chunkSpecR_of_forward (Start : PubIn nP nO (F P) → R.Cells (F P) → Prop)
    (hi : i.val ≠ 0) (c : ChunkPub nP nO (F P)) (h : Forward R cs sb Finish i c) :
    ChunkSpecR R cs sb Start Finish i c :=
  ⟨fun h0 => (hi h0).elim, h⟩

end Forward

section Bridge
variable {Q : SeqSpec} {E : Q.σ → Q.σ → Prop} (he : Equivalence E)
  (StoreOrder : Q.σ → Prop) (ci : K12ChunkViewSeq.StepView Q E StoreOrder)
  (R : StateRelE Q.σ E)
  (order : ∀ x s, R.Rel x s → StoreOrder s)
  (closed : ∀ x s t, R.Rel x s → StoreOrder t → E s t → R.Rel x t)
  {nP nO N L : Nat} (cs : Cuts Q N) (sb : StateBytes R.Cells L)
  (Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop) (i : Fin N)

include order closed

/-- Convert the actual MS-1 class spec to forward soundness on every raw
input represented by the cells. No entry handle preimage is needed. -/
theorem forward_of_quotient (c : ChunkPub nP nO (F P))
    (h : ChunkSpecR (quotientRel he StoreOrder R)
      (K12ChunkViewSeq.cuts Q E he StoreOrder ci cs) sb Start Finish i c) :
    Forward R cs sb Finish i c := by
  intro x s hd hr
  let s0 : Ordered Q.σ StoreOrder := ⟨s, order x s hr⟩
  have hq := quotient_intro he StoreOrder R x s0 hr
  rcases h.2 x (K12ChunkViewSeq.cls Q E he StoreOrder s0) hd hq with
    ⟨y, q, hy, hrq, hseg, hfin⟩ | hc
  · obtain ⟨t, ht, hqt⟩ := K12ChunkViewSeq.lift_segment Q E he StoreOrder ci
      (cs.pos i.val) (cs.pos (i.val + 1)) s0 q hseg
    rw [← hqt] at hrq
    have hrt : R.Rel y t.val := quotient_elim he StoreOrder R closed y t hrq
    exact Or.inl ⟨y, t.val, hy, hrt, ht, hfin⟩
  · exact Or.inr hc

variable {C : TypeMap} [ProvableType C]
  {RC : C (F P) → (K12ChunkViewSeq.seq Q E he StoreOrder ci).σ → Prop}
  {ρ : Nat → Nat} {n : Nat} {name : String}
  (K : MKind nP nO (quotientRel he StoreOrder R)
    (K12ChunkViewSeq.cuts Q E he StoreOrder ci cs) sb Start Finish i C RC ρ n name 9 10)
  {balance : Balance (F P)} (base : SoundEnsemble (F P) (ChunkPub nP nO) balance)

/-- Relation/sequence adapter for the assembled VM, still conditional on
concrete K12-C Rows/Ends and channel closure. Its conclusion is the raw-state
forward clause, not merely class reachability. -/
theorem chunkSoundR (closure : K12ChunkAssembly.Closure K base) :
    (K12ChunkAssembly.ensemble K base closure).ensemble.Soundness balance (fun _ _ => True)
      (Forward R cs sb Finish i) := by
  intro c heights ha hs
  exact forward_of_quotient he StoreOrder ci R order closed cs sb Start Finish i c
    (K12ChunkAssembly.chunkSoundR K base closure c heights ha hs)

end Bridge

section Parts
open VerifiableInference.Desc VerifiableInference.Desc.K12

variable (E : T12 → T12 → Prop) (he : Equivalence E) (StoreOrder : T12 → Prop)
  (ft : Nat) (ci : K12ChunkViewParts.CI E StoreOrder ft) (inst : K12Kind.Instance) (lab : Nat)

/-- The per-part K12-CI specs provide all of the view-sequence congruence
needed by MS-1; the counter/roots/rho component is transported by K12-C. -/
noncomputable def partSeq : SeqSpec :=
  K12ChunkViewSeq.seq (K12ChunkSeq.seq inst lab ft) (K12ChunkViewParts.stateEquiv E)
    (K12ChunkViewParts.state_equivalence E he) (K12ChunkViewParts.stateOrder StoreOrder)
    (K12ChunkViewParts.stepView E StoreOrder ft ci inst lab)

/-- View-level whole-part execution yields actual K12Kind.PartSteps from
the caller's raw state. This targets the whole-part semantic sequence;
contract 17's physical deferred BASE schedule still needs its refinement. -/
theorem partSteps_of_segment
    (s : Ordered K12ChunkSeq.State (K12ChunkViewParts.stateOrder StoreOrder))
    (q : (partSeq E he StoreOrder ft ci inst lab).σ)
    (h : (partSeq E he StoreOrder ft ci inst lab).Segment 0
      (partSeq E he StoreOrder ft ci inst lab).len
      (K12ChunkViewSeq.cls (K12ChunkSeq.seq inst lab ft) (K12ChunkViewParts.stateEquiv E)
        (K12ChunkViewParts.state_equivalence E he) (K12ChunkViewParts.stateOrder StoreOrder) s) q) :
    ∃ t : Ordered K12ChunkSeq.State (K12ChunkViewParts.stateOrder StoreOrder),
      K12ChunkViewSeq.cls (K12ChunkSeq.seq inst lab ft) (K12ChunkViewParts.stateEquiv E)
        (K12ChunkViewParts.state_equivalence E he) (K12ChunkViewParts.stateOrder StoreOrder) t = q ∧
      ∃ ws, ∃ p : K12Kind.Parts inst ft ws s.val.test, p.last = t.val.test := by
  obtain ⟨t, ht, hq⟩ := K12ChunkViewSeq.lift_segment (K12ChunkSeq.seq inst lab ft)
    (K12ChunkViewParts.stateEquiv E) (K12ChunkViewParts.state_equivalence E he)
    (K12ChunkViewParts.stateOrder StoreOrder)
    (K12ChunkViewParts.stepView E StoreOrder ft ci inst lab) 0
    (K12ChunkSeq.seq inst lab ft).len s q h
  exact ⟨t, hq, K12ChunkSeq.partSteps_of_segment inst lab ft s.val t.val ht⟩

end Parts
end FlashVerify.Lane.Prox.K12ChunkViewSound
