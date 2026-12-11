import FlashVerify.Lane.Batch.K10Chunk

/-!
# Chunk D's carried shape view

Layout choice (a), as a refinement of `Serial.FirstBlockRel`: carry the original core, then
`ShapeCells n`, then the unchanged 20-cell rest handle, then the phase cell. At phase zero the
shape cells represent `shapeV (recOf s)`. At phase one they are scratch: no view of the *next*
group is demanded. In particular, the next group need not have `n` members.

There is no computation or log read of the shape view in D. The previous chunk writes these
cells, and the cut digest authenticates them along with the original core. This changes the
cut layout; it is not a theorem about the old cut digest. The extra cut width is `36 + 17*n`.

`FirstBlockRel`'s abstract core is fixed to `FirstCore`: merely appending cells to its `CC`
and ignoring them in `absCore` does NOT tie them to the state. `relD` below explicitly refines
that relation with their interpretation at entry. `forget` proves compatibility with the old
relation, `shape_tie` reads the new part, and `stepS_D` is the integration bridge. It uses
`K10Chunk.stepOK_D` and `Serial.firstBlock_putRec`, without the old `StepDuty.shape`'s stronger
core-only tie premise. No existing file needs changing to use this step theorem with
`ChunkVm.Std.kind`.

As with any carried-state representation, the producer must establish the enlarged entry
relation. `entry_of_view` states its exact obligation. This is representation at the cut,
not an unchecked witness or a channel guarantee without a producer.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K10CoreView

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Lane.Batch.K10Cells
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open Air.Flat

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → Serial.FirstCore) (n : ℕ)

/-- The original core followed by the shape view. -/
abbrev CoreCells : TypeMap := ProvablePair CC (ShapeCells n)

/-- The original `FirstCore` reading. It deliberately ignores the appended view. -/
def absCoreBase (x : CoreCells CC n (F P)) : Serial.FirstCore := absCore x.1

/-- The base `FirstBlockRel`, before adding the shape interpretation. -/
abbrev base := Serial.FirstBlockRel (CoreCells CC n) (absCoreBase CC absCore n)

/-- The shape part is a direct projection, also on circuit expressions. -/
def viewCells {K : Type} (x : (ProvablePair (ProvablePair (CoreCells CC n) Serial.RestCut) field) K) :
    ShapeCells n K := x.1.1.2

/-- Forget the appended shape cells. This is also a direct projection on expressions. -/
def oldCells {K : Type} (x : (ProvablePair (ProvablePair (CoreCells CC n) Serial.RestCut) field) K) :
    (ProvablePair (ProvablePair CC Serial.RestCut) field) K := ((x.1.1.1, x.1.2), x.2)

/-- Wiring the carried view into the shape/group rows requires no witness generation. -/
def viewMain (x : Var (ProvablePair (ProvablePair (CoreCells CC n) Serial.RestCut) field) (F P)) :
    Circuit (F P) (Var (ShapeCells n) (F P)) := pure (viewCells CC n x)

/-- **No local cells** are allocated by the view projection. -/
theorem view_length
    (x : Var (ProvablePair (ProvablePair (CoreCells CC n) Serial.RestCut) field) (F P)) (i : ℕ) :
    (viewMain CC n x).localLength i = 0 := rfl

/-- Appending a view to `CC` alone does not change what `FirstBlockRel` asserts. -/
theorem base_iff {x : (base CC absCore n).Cells (F P)} {s : S} :
    (base CC absCore n).rel.Rel x s ↔
      (Serial.FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s := Iff.rfl

/-- The chosen abstract core: the original core and, at entry, its shape view. The rest is
exactly 4.4's `firstRest`, so the rest log has the same serialization and cost. -/
def parting (phase : F P) : Serial.Parting S (Serial.FirstCore × Option ShapeV) Serial.FirstRest where
  get s := (Serial.firstCore s, if phase = 0 then some (shapeV (K9.recOf s)) else none)
  other := Serial.firstRest
  inj s s' h hr := Serial.firstParting.inj s s' (congrArg Prod.fst h) hr

/-- The enlarged abstract core's reading. The view cells are read at entry only. -/
def absCoreAt (phase : F P) (x : CoreCells CC n (F P)) : Serial.FirstCore × Option ShapeV :=
  (absCore x.1, if phase = 0 then some (absShape x.2) else none)

/-- 4.4's generic whole-state construction, with the enlarged core. The fixed `FirstCore`
codomain of `FirstBlockRel` cannot express this enlargement by changing `CC` alone. -/
def blockRel (phase : F P) : Ledger.LogStateFor S ((Serial.FirstCore × Option ShapeV) ⊕ S) 1 :=
  Serial.wholeLogState (CoreCells CC n) (absCoreAt CC absCore n phase) (parting phase)

/-- Exact relationship to `FirstBlockRel`: the same original core and log, and the view at
phase zero. This also proves that no extra whole-state log has been introduced. -/
theorem blockRel_iff (phase : F P) {x : (blockRel CC absCore n phase).Cells (F P)} {s : S} :
    (blockRel CC absCore n phase).rel.Rel x s ↔
      (Serial.FirstBlockRel CC absCore).rel.Rel (x.1.1, x.2) s ∧
        (phase = 0 → absShape x.1.2 = shapeV (K9.recOf s)) := by
  constructor
  · intro h
    have hc := Serial.wholeRel_core (CoreCells CC n) (absCoreAt CC absCore n phase) (parting phase) h
    have hb : absCore x.1.1 = Serial.firstCore s := congrArg Prod.fst hc
    refine ⟨⟨?_, h.2⟩, ?_⟩
    · change Sum.inl (Serial.firstCore s) = Sum.inl (absCore x.1.1)
      rw [hb]
    · intro h0
      have hv := congrArg Prod.snd hc
      change (if phase = 0 then some (absShape x.1.2) else none) =
        (if phase = 0 then some (shapeV (K9.recOf s)) else none) at hv
      rw [if_pos h0, if_pos h0] at hv
      exact Option.some.inj hv
  · rintro ⟨hb, hv⟩
    have hc := Serial.wholeRel_core CC absCore Serial.firstParting hb
    refine ⟨?_, hb.2⟩
    change Sum.inl (Serial.firstCore s, if phase = 0 then some (shapeV (K9.recOf s)) else none) =
      Sum.inl (absCore x.1.1, if phase = 0 then some (absShape x.1.2) else none)
    rw [hc]
    by_cases h0 : phase = 0
    · rw [if_pos h0, if_pos h0, hv h0]
      rfl
    · rw [if_neg h0, if_neg h0]
      rfl

variable (Q : VerifiableInference.Desc.First.Close.Par) (ft : ℕ)

/-- The carried representation: original first-core/rest relation and phase duties, plus the
shape view's interpretation at entry. No shape obligation at exit. -/
def relD : StateRelR (K10Chunk.seqD Q ft).σ where
  Cells := ProvablePair (base CC absCore n).Cells field
  Rel x s :=
    (blockRel CC absCore n x.2).rel.Rel x.1 s ∧
      (x.2 = 0 → K10Chunk.EntryD s) ∧ (x.2 = 1 → K10Chunk.AfterD s)
  unique x s s' h h' := (blockRel CC absCore n x.2).rel.unique x.1 s s' h.1 h'.1

/-- The chosen cut's semantics in the old interface's vocabulary. -/
theorem relD_iff {x : (relD CC absCore n Q ft).Cells (F P)} {s : S} :
    (relD CC absCore n Q ft).Rel x s ↔
      (K10Chunk.relD Q ft CC absCore).Rel (oldCells CC n x) s ∧
        (x.2 = 0 → absShape (viewCells CC n x) = shapeV (K9.recOf s)) := by
  change (_ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ _)
  rw [blockRel_iff]
  tauto

/-- The enlarged relation refines the old one. -/
theorem forget {x : (relD CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relD CC absCore n Q ft).Rel x s) :
    (K10Chunk.relD Q ft CC absCore).Rel (oldCells CC n x) s :=
  ((relD_iff CC absCore n Q ft).1 h).1

/-- **The tie**: at entry, the authenticated view cells read the represented record's shape. -/
theorem shape_tie {x : (relD CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relD CC absCore n Q ft).Rel x s) (h0 : x.2 = 0) :
    absShape (viewCells CC n x) = shapeV (K9.recOf s) :=
  ((relD_iff CC absCore n Q ft).1 h).2 h0

/-- The original core still reads `firstCore s`. -/
theorem core_tie {x : (relD CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (relD CC absCore n Q ft).Rel x s) :
    absCore x.1.1.1 = Serial.firstCore s :=
  Serial.wholeRel_core CC absCore Serial.firstParting (forget CC absCore n Q ft h).1

/-- The producer's exact entry obligation: represent the original state, then write its view.
The equality here is the producer's output-state representation duty, not an assumption of D's
step theorem. The new view must be included in the cut digest. -/
theorem entry_of_view {x : (relD CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (K10Chunk.relD Q ft CC absCore).Rel (oldCells CC n x) s)
    (hv : absShape (viewCells CC n x) = shapeV (K9.recOf s)) :
    (relD CC absCore n Q ft).Rel x s :=
  (relD_iff CC absCore n Q ft).2 ⟨h, fun _ => hv⟩

/-- At phase one every original exit representation extends, with arbitrary view cells. -/
theorem exit_of_old {x : (relD CC absCore n Q ft).Cells (F P)} {s : S}
    (h : (K10Chunk.relD Q ft CC absCore).Rel (oldCells CC n x) s) (h1 : x.2 = 1) :
    (relD CC absCore n Q ft).Rel x s := by
  apply (relD_iff CC absCore n Q ft).2
  refine ⟨h, fun h0 => ?_⟩
  exact absurd (h1.symm.trans h0) one_ne_zero

/-- Canonical bytes for the enlarged cut: the view cells are included in the authenticated
state, rather than merely supplied as a step-row hint. -/
def stateBytes : StateBytes (relD CC absCore n Q ft).Cells
    (8 * ProvableType.size (relD CC absCore n Q ft).Cells) :=
  (Compose.stateBytesFor (CutDigest.rel (relD CC absCore n Q ft).Cells)).toStateBytes

theorem stateBytes_canon (x : (relD CC absCore n Q ft).Cells (F P)) :
    (stateBytes CC absCore n Q ft).enc x =
      Ledger.stateBytesCanon (CutDigest.rel (relD CC absCore n Q ft).Cells) x := rfl

/-! ## A step bridge with no core-to-view computation duty -/

open FlashVerify.Pilot.ChunkVm (KX StepOK)

variable (m : ℕ)

/-- The remaining step duties for the enlarged layout. The shape and group rows take the
carried view directly. `run` is the existing BAT/FOLD output-core duty; it does not ask for a
view at exit. There is no shape-tie hypothesis in this structure. -/
structure StepDuty {HS : TypeMap} [ProvableType HS]
    (step : GeneralFormalCircuit (F P) (KX (relD CC absCore (m + 1) Q ft).Cells HS)
      (relD CC absCore (m + 1) Q ft).Cells) : Prop where
  phase : ∀ a o d, step.Spec a o d → a.x.2 = 0 ∧ o.2 = 1
  shape : ∀ a o d, step.Spec a o d →
    (K10ShapeRow.shapeC Q m).Spec (viewCells CC (m + 1) a.x) () d ∧
      (K10RowIn.groupC m).Spec (viewCells CC (m + 1) a.x) () d
  ord : ∀ a o d, step.Spec a o d → ∀ s : S,
    Serial.firstCore s = absCore a.x.1.1.1 →
      ProofFile.Honest.K10.YesFree.closeOrdB s = true
  copy : ∀ a o d, step.Spec a o d → o.1.2 = a.x.1.2
  run : ∀ a o d, step.Spec a o d → ∀ s : S,
    Serial.firstCore s = absCore a.x.1.1.1 →
      ∃ rs cols, K10Chunk.ValsAt Q s rs ∧
        ∀ s', K10Chunk.stepD Q ft s (rs, cols) = some s' →
          absCore o.1.1.1 = Serial.firstCore s'

/-- **Chunk D's step theorem on the enlarged representation.** The shape tie is discharged by
`shape_tie`; the rest handle is transported by the existing `firstBlock_putRec`. Usable as the
step-soundness argument of `ChunkVm.Std.kind` with `relD` and `K10Chunk.cutsD`. -/
theorem stepS_D {HS : TypeMap} [ProvableType HS]
    (step : GeneralFormalCircuit (F P) (KX (relD CC absCore (m + 1) Q ft).Cells HS)
      (relD CC absCore (m + 1) Q ft).Cells)
    (hD : StepDuty CC absCore Q ft m step) :
    ∀ a o d, step.Spec a o d →
      StepOK (K10Chunk.cutsD Q ft) (1 : Fin 2) (relD CC absCore (m + 1) Q ft).Rel
        1 1 a.k.val a.x o := by
  intro a o d hs
  obtain ⟨h0, h1⟩ := hD.phase a o d hs
  have hc : ∀ s, (relD CC absCore (m + 1) Q ft).Rel a.x s →
      Serial.firstCore s = absCore a.x.1.1.1 :=
    fun s hr => (core_tie CC absCore (m + 1) Q ft hr).symm
  refine K10Chunk.stepOK_D (K10Chunk.cutsD Q ft) (1 : Fin 2) rfl
    (relD CC absCore (m + 1) Q ft).Rel a.x o ?_ ?_ a.k.val
  · intro s hr
    obtain ⟨hu, hw⟩ := hr.2.1 h0
    have ht := shape_tie CC absCore (m + 1) Q ft hr h0
    exact ⟨K10Chunk.shape_of_row Q m (hD.shape a o d hs).1 ht,
      hD.ord a o d hs s (hc s hr), hu, hw⟩
  · intro s hr
    obtain ⟨rs, cols, hv, hout⟩ := hD.run a o d hs s (hc s hr)
    refine ⟨rs, cols, hv, fun s' hst hA => ?_⟩
    apply exit_of_old CC absCore (m + 1) Q ft (h1 := h1)
    refine ⟨?_, fun h => absurd (h1.symm.trans h) one_ne_zero, fun _ => hA⟩
    obtain ⟨r, rfl⟩ := K10Chunk.stepD_putRec hst
    have ho : (oldCells CC (m + 1) o).1 =
        (o.1.1.1, (oldCells CC (m + 1) a.x).1.2) :=
      Prod.ext rfl (hD.copy a o d hs)
    rw [ho]
    exact Serial.firstBlock_putRec CC absCore (forget CC absCore (m + 1) Q ft hr).1 r
      o.1.1.1 (hout _ hst)

/-- Core width: original core plus the carried view. -/
theorem coreCells_size : ProvableType.size (CoreCells CC n) =
    ProvableType.size CC + (36 + 17 * n) := by
  change ProvableType.size CC + ProvableType.size (ShapeCells n) = _
  rw [shapeCells_size]

/-- Cut width, including the 20-cell rest handle and the phase cell. -/
theorem relD_size : ProvableType.size (relD CC absCore n Q ft).Cells =
    ProvableType.size CC + 57 + 17 * n := by
  change (ProvableType.size (CoreCells CC n) + 20) + 1 = _
  rw [coreCells_size]
  omega

/-- The increase over the old chunk-D cut is exactly the view width. -/
theorem cut_overhead : ProvableType.size (relD CC absCore n Q ft).Cells =
    ProvableType.size (K10Chunk.relD Q ft CC absCore).Cells + (36 + 17 * n) := by
  rw [relD_size, K10Chunk.relD_size]
  omega

end FlashVerify.Lane.Batch.K10CoreView

