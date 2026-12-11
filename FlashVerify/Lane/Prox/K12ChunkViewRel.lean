import FlashVerify.Contract.Blob

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

/-! Contract 18 relation on the shared E-parametric `Compose.StateRelR S E`
(4.1's E parameter has landed; `StateRelE` is now that shared type).
No strict uniqueness of raw forms is required.
`ViewSpec` is the K12-CI view interface; `StoreOrder` belongs to Rel itself.
The typed blob/log relation is applied to the normalized view, never to a
chosen raw-form reconstruction. -/
namespace FlashVerify.Lane.Prox.K12ChunkViewRel

open FlashVerify.Contract

/-- Contract 18's shared relation type (`Contract/Compose.lean`), kept under
the local name used by the K12-C modules. -/
abbrev StateRelE (S : Type) (E : S → S → Prop) := StateRelR S E

/-- K12-CI owns the normalized view and its completeness up to SEquiv.
No field asserts an executable step, a circuit verdict or chunk soundness. -/
structure ViewSpec {S V : Type} (E : S → S → Prop) (StoreOrder : S → Prop)
    (project : S → V) : Prop where
  complete : ∀ s t, StoreOrder s → StoreOrder t → project s = project t → E s t
  respects : ∀ s t, StoreOrder s → StoreOrder t → E s t → project s = project t

section View
variable {S V : Type} (E : S → S → Prop) (StoreOrder : S → Prop)
  (project : S → V) (ci : ViewSpec E StoreOrder project) (R : StateRelR V)

/-- An actual view-based relation: order and the authenticated normalized
view. The witness behind a handle is never requested at entry. -/
def relation : StateRelE S E where
  Cells := R.Cells
  Rel x s := StoreOrder s ∧ R.Rel x (project s)
  unique x s t hs ht := by
    rcases R.unique x (project s) (project t) hs.2 ht.2 with hv | hc
    · exact Or.inl (ci.complete s t hs.1 ht.1 hv)
    · exact Or.inr hc

theorem storeOrder {x : R.Cells (F P)} {s : S}
    (h : (relation E StoreOrder project ci R).Rel x s) : StoreOrder s := h.1

/-- Forward transport to another ordered representative. This is the rule
used after a circuit computes the same normalized view as the raw step. -/
theorem transport {x : R.Cells (F P)} {s t : S}
    (hs : (relation E StoreOrder project ci R).Rel x s) (ht : StoreOrder t)
    (he : E s t) : (relation E StoreOrder project ci R).Rel x t := by
  refine ⟨ht, ?_⟩
  rw [← ci.respects s t hs.1 ht he]
  exact hs.2

theorem of_view {x : R.Cells (F P)} {s : S} (hs : StoreOrder s)
    (hv : R.Rel x (project s)) : (relation E StoreOrder project ci R).Rel x s := ⟨hs, hv⟩

end View

section Parts
variable {S V C : Type} {m k : Nat} (E : S → S → Prop) (StoreOrder : S → Prop)
  (project : S → V) (ci : ViewSpec E StoreOrder project)
  (Cells : TypeMap) [ProvableType Cells] (H : CutHashI) (hH : H.InStatement)
  (decode : Cells (F P) → C) (view : Cells (F P) → PartView m k)
  (split : PartSplit V C m k)

/-- K12's normalized-view core plus logs/Delta handles, at the selected hash.
Only the normalized split is injective. Raw forms are identified up to E. -/
def ofParts : StateRelE S E :=
  relation E StoreOrder project ci (StateRelR.ofParts Cells H hH decode view split)

theorem parts_unique (x : Cells (F P)) (s t : S)
    (hs : (ofParts E StoreOrder project ci Cells H hH decode view split).Rel x s)
    (ht : (ofParts E StoreOrder project ci Cells H hH decode view split).Rel x t) :
    E s t ∨ HashCollision :=
  (ofParts E StoreOrder project ci Cells H hH decode view split).unique x s t hs ht

/-- Reads authenticate the projected component. They never reconstruct the
raw form or strengthen SameDeltaView to equality of raw storage. -/
theorem read {x : Cells (F P)} {s : S}
    (hs : (ofParts E StoreOrder project ci Cells H hH decode view split).Rel x s)
    (i : Fin k) {b : ByteArray} (hb : (view x).handle i = H.hash b) :
    b = split.blob (project s) i ∨ HashCollision :=
  partRel_read H decode view split hH hs.2 i hb

/-- Frame the normalized components and prove the raw output's order. All
changed components are established by their own producer/reader circuits. -/
theorem frame {x x' : Cells (F P)} {s t : S}
    (hs : (ofParts E StoreOrder project ci Cells H hH decode view split).Rel x s)
    (ht : StoreOrder t) (TL : Fin m → Prop) (TB : Fin k → Prop)
    (hc : split.core (project t) = decode x')
    (hlT : ∀ j, TL j → split.LogOk view x' (project t) j)
    (hlU : ∀ j, ¬ TL j → (view x').dig j = (view x).dig j ∧
      (view x').cnt j = (view x).cnt j ∧ (view x').tail j = (view x).tail j ∧
      split.closed (project t) j = split.closed (project s) j ∧
      split.tail (project t) j = split.tail (project s) j)
    (hbT : ∀ i, TB i → split.BlobOk H view x' (project t) i)
    (hbU : ∀ i, ¬ TB i → (view x').handle i = (view x).handle i ∧
      split.blob (project t) i = split.blob (project s) i) :
    (ofParts E StoreOrder project ci Cells H hH decode view split).Rel x' t :=
  ⟨ht, partRel_frame H decode view split TL TB hs.2 hc hlT hlU hbT hbU⟩

end Parts

/-- Restricting to ordered states makes order part of the represented state
even when passing through the legacy equality-only MS-1 API. -/
abbrev Ordered (S : Type) (StoreOrder : S → Prop) := {s : S // StoreOrder s}

def orderedSetoid {S : Type} (E : S → S → Prop) (he : Equivalence E)
    (StoreOrder : S → Prop) : Setoid (Ordered S StoreOrder) where
  r s t := E s.val t.val
  iseqv := ⟨fun s => he.refl s.val, fun h => he.symm h, fun h h' => he.trans h h'⟩

section Quotient
variable {S : Type} {E : S → S → Prop} (he : Equivalence E)
  (StoreOrder : S → Prop) (R : StateRelE S E)

/-- An equality-only relation on equivalence classes, for current MS-1.
This changes no shared contract and asserts no equality of raw forms. -/
def quotientRel : StateRelR (Quotient (orderedSetoid E he StoreOrder)) where
  Cells := R.Cells
  Rel x q := ∃ s : Ordered S StoreOrder, R.Rel x s.val ∧ Quotient.mk _ s = q
  unique x q q' h h' := by
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨t, ht, rfl⟩ := h'
    rcases R.unique x s.val t.val hs ht with hst | hc
    · exact Or.inl (Quotient.sound hst)
    · exact Or.inr hc

theorem quotient_intro (x : R.Cells (F P)) (s : Ordered S StoreOrder) (h : R.Rel x s.val) :
    (quotientRel he StoreOrder R).Rel x (Quotient.mk _ s) := ⟨s, h, rfl⟩

/-- Recover the relation at any ordered raw representative, using its view
transport law. No preimage is inferred from a bare handle. -/
theorem quotient_elim
    (closed : ∀ x s t, R.Rel x s → StoreOrder t → E s t → R.Rel x t)
    (x : R.Cells (F P)) (s : Ordered S StoreOrder)
    (h : (quotientRel he StoreOrder R).Rel x (Quotient.mk _ s)) : R.Rel x s.val := by
  obtain ⟨t, ht, heq⟩ := h
  exact closed x t.val s.val ht s.property (Quotient.exact heq)

end Quotient
end FlashVerify.Lane.Prox.K12ChunkViewRel
