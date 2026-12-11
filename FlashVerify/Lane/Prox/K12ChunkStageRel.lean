import FlashVerify.Lane.Prox.K12ChunkCells
import FlashVerify.Lane.Prox.K12ChunkViewRel
import FlashVerify.Lane.Prox.K12Boundary
import FlashVerify.Lane.Batch.K10Delta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-! Compact contract-18 stage relation on K12-C's actual cell blocks.
The Delta history need not be a function of the raw upstream state: typed
components are existentially related to its normalized view. Equal handles
pin the components up to HashCollision. No raw-form inverse is required.

The reconstruction function `decode` is an explicit K12-C decoder parameter;
its concrete implementation from the link/stage recipe remains to be wired.
The interface does not assume that an entire row or chunk is sound. -/
namespace FlashVerify.Lane.Prox.K12ChunkStageRel

open FlashVerify.Contract K12ChunkViewRel
open K12Chunk (StageCells)
open K12Boundary (CanonArr)

variable {lw kc hw sw rc tc k : Nat}

abbrev Cells := StageCells lw kc hw sw rc tc k
abbrev Deltas (k : Nat) := Fin k → Batch.K10Delta.DeltaI

/-- Both payload families use their existing owner-supplied canonical codecs. -/
def Handles (H : CutHashI) (x : Cells (lw := lw) (kc := kc) (hw := hw) (sw := sw)
    (rc := rc) (tc := tc) (k := k) (F P)) (d0 : CanonArr) (ds : Deltas k) : Prop :=
  digestOf x.1.d0 = Batch.MaskCarry.d0Blob.handle H d0 ∧
  ∀ i, digestOf x.2[i] = (ds i).handle H

theorem handles_unique (H : CutHashI) (hH : H.InStatement)
    (x : Cells (lw := lw) (kc := kc) (hw := hw) (sw := sw) (rc := rc) (tc := tc) (k := k) (F P))
    (a b : CanonArr) (ds es : Deltas k) (ha : Handles H x a ds) (hb : Handles H x b es) :
    (a = b ∧ ds = es) ∨ HashCollision := by
  by_cases hc : HashCollision
  · exact Or.inr hc
  · left
    have hd0 : a = b := by
      rcases Batch.MaskCarry.d0Blob.eq_or_collision H (ha.1.symm.trans hb.1) with h | h
      · exact h
      · exact (hc (hH h)).elim
    refine ⟨hd0, funext fun i => ?_⟩
    rcases Batch.K10Delta.DeltaI.blob.eq_or_collision H ((ha.2 i).symm.trans (hb.2 i)) with h | h
    · exact h
    · exact (hc (hH h)).elim

section Relation
variable {S V : Type} (E : S → S → Prop) (StoreOrder : S → Prop)
  (project : S → V) (ci : ViewSpec E StoreOrder project)
  (H : CutHashI) (hH : H.InStatement)
  (decode : Cells (lw := lw) (kc := kc) (hw := hw) (sw := sw) (rc := rc) (tc := tc) (k := k)
    (F P) → CanonArr → Deltas k → V)

/-- A physical cut represents an ordered raw state up to its normalized view.
No core decoder claims injectivity through d[0] or a Delta handle. -/
def relation : StateRelE S E where
  Cells := Cells (lw := lw) (kc := kc) (hw := hw) (sw := sw) (rc := rc) (tc := tc) (k := k)
  Rel x s := StoreOrder s ∧ ∃ d0 ds, Handles H x d0 ds ∧ project s = decode x d0 ds
  unique x s t hs ht := by
    obtain ⟨ho, a, ds, ha, hs⟩ := hs
    obtain ⟨ho', b, es, hb, ht⟩ := ht
    rcases handles_unique H hH x a b ds es ha hb with ⟨rfl, rfl⟩ | hc
    · exact Or.inl (ci.complete s t ho ho' (hs.trans ht.symm))
    · exact Or.inr hc

theorem storeOrder {x} {s : S} (h : (relation E StoreOrder project ci H hH decode).Rel x s) :
    StoreOrder s := h.1

theorem transport {x} {s t : S}
    (hs : (relation E StoreOrder project ci H hH decode).Rel x s)
    (ht : StoreOrder t) (he : E s t) :
    (relation E StoreOrder project ci H hH decode).Rel x t := by
  obtain ⟨ho, d0, ds, hh, hd⟩ := hs
  exact ⟨ht, d0, ds, hh, (ci.respects s t ho ht he).symm.trans hd⟩

/-- A producer has the typed components when it writes them; this rule
never assumes that those components can be recovered from entry handles. -/
theorem represent (x) (s : S) (d0 : CanonArr) (ds : Deltas k)
    (ho : StoreOrder s) (hh : Handles H x d0 ds) (hv : project s = decode x d0 ds) :
    (relation E StoreOrder project ci H hH decode).Rel x s := ⟨ho, d0, ds, hh, hv⟩

/-- Opening the authenticated components recovers the exact normalized view,
or yields a statement-hash collision. Raw form equality is not concluded. -/
theorem read_view {x} {s : S}
    (hs : (relation E StoreOrder project ci H hH decode).Rel x s)
    (d0 : CanonArr) (ds : Deltas k) (hh : Handles H x d0 ds) :
    project s = decode x d0 ds ∨ HashCollision := by
  obtain ⟨_, a, es, ha, hv⟩ := hs
  rcases handles_unique H hH x a d0 es ds ha hh with ⟨rfl, rfl⟩ | hc
  · exact Or.inl hv
  · exact Or.inr hc

/-- A settle row can read just one Delta. The semantic relation's other
components need not be opened or supplied as circuit witnesses. -/
theorem read_delta {x} {s : S}
    (hs : (relation E StoreOrder project ci H hH decode).Rel x s)
    (i : Fin k) (d : Batch.K10Delta.DeltaI)
    (hd : digestOf x.2[i] = d.handle H) :
    (∃ d0 ds, Handles H x d0 ds ∧ project s = decode x d0 ds ∧ d = ds i) ∨ HashCollision := by
  obtain ⟨_, d0, ds, hh, hv⟩ := hs
  rcases Batch.K10Delta.DeltaI.blob.eq_or_collision H (hd.symm.trans (hh.2 i)) with he | hc
  · exact Or.inl ⟨d0, ds, hh, hv, he⟩
  · exact Or.inr (hH hc)

/-- The old-mask reader is equally local; it uses Batch's single d[0] blob. -/
theorem read_d0 {x} {s : S}
    (hs : (relation E StoreOrder project ci H hH decode).Rel x s)
    (d : CanonArr) (hd : digestOf x.1.d0 = Batch.MaskCarry.d0Blob.handle H d) :
    (∃ ds, Handles H x d ds ∧ project s = decode x d ds) ∨ HashCollision := by
  obtain ⟨_, d0, ds, hh, hv⟩ := hs
  rcases Batch.MaskCarry.d0Blob.eq_or_collision H (hd.symm.trans hh.1) with he | hc
  · subst d0
    exact Or.inl ⟨ds, hh, hv⟩
  · exact Or.inr (hH hc)

/-- Passing through frozen components costs no reads. A shape wrapper only
proves its updated normalized core/history and copies the handle cells. -/
theorem frame {x x'} {s t : S}
    (hs : (relation E StoreOrder project ci H hH decode).Rel x s)
    (ho : StoreOrder t) (hd0 : x'.1.d0 = x.1.d0) (hds : x'.2 = x.2)
    (hv : ∀ d0 ds, Handles H x d0 ds → project s = decode x d0 ds →
      project t = decode x' d0 ds) :
    (relation E StoreOrder project ci H hH decode).Rel x' t := by
  obtain ⟨_, d0, ds, hh, hs⟩ := hs
  refine ⟨ho, d0, ds, ?_, hv d0 ds hh hs⟩
  exact ⟨by rw [hd0]; exact hh.1, fun i => by rw [hds]; exact hh.2 i⟩

end Relation
end FlashVerify.Lane.Prox.K12ChunkStageRel
