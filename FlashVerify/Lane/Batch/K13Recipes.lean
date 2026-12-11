import FlashVerify.Lane.Batch.K13Pile

/-!
# K13-C: the combined row as a recipe

The output row's dense tensor values are not new witness cells. Its weights are
the input tensors, scaled by the sumcheck's row maps, and its masks are the
fresh hiding masks followed by the old masks at their computed scales. The
inputs are the decoded pile recipes and the bound transcript challenges.
This module records those equations and proves preservation of `rowOnTable`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace FlashVerify.Lane.Batch.K13Recipes

open OnBytes OnBytes.Params
open VerifiableInference.Desc.K13
open FlashVerify.Lane.Batch.K13Pile (Recipe interpRow)

def combined (lay : Model.WsLay) (S : LinShape) (qs : List Recipe) (x : E)
    (fresh : List Slot) (h : Psc.Heard) : TensorRow :=
  let pile := qs.map (interpRow lay S)
  Batt.rowOf pile (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h)

/-- The output weights reuse the old tensors; only their scalars change. -/
theorem weights (pile : List TensorRow) (o : Psc.Out) :
    (Batt.rowOf pile o).g =
      (pile.zip o.rowMaps).flatMap (fun p => p.1.g.map fun t => t.scale p.2) := by
  change (zipT pile o.rowMaps).flatMap _ = _
  rw [zipT_eq]

/-- Exact mask recipe, with no independent output-mask witness. -/
theorem masks (pile : List TensorRow) (x : E) (fresh : List Slot) (h : Psc.Heard) :
    (Batt.rowOf pile (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h)).masks =
      fresh.zip (Psc.hidingWalk ((Psc.varsOf (Batt.claimOf pile x) (Batt.summandOf pile x)).zip
        (h.rounds.map (·.2)))).1 ++
      Psc.scaleForm (mulE h.eps
        (Psc.hidingWalk ((Psc.varsOf (Batt.claimOf pile x) (Batt.summandOf pile x)).zip
          (h.rounds.map (·.2)))).2) (Batt.claimOf pile x).masks := rfl

theorem scale_vars (t : Tensor) (c : E) : (t.scale c).vars = t.vars := by
  unfold Tensor.vars Tensor.scale
  rfl

/-- The shape checks also give the batching's form test once the row counts
and nonempty tensor lists have been checked. No field value is tested here. -/
theorem pileForm_of_shapes (S : LinShape) (im : Nat) (pile : List TensorRow)
    (hk : 1 ≤ S.kCol) (hne : pile ≠ [])
    (hg : ∀ r ∈ pile, r.g ≠ []) (hp : pile.all (Own.rowOnTable S im) = true) :
    Own.pileForm S.kCol pile = .ok () := by
  cases pile with
  | nil => exact (hne rfl).elim
  | cons r rs =>
    have hall := List.all_eq_true.1 hp
    obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (hg r List.mem_cons_self)
    have hr := hall r List.mem_cons_self
    simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
    have htv : t.vars = S.kRow := hr.2 t (by rw [ht]; exact List.mem_cons_self)
    apply (Own.pileForm_iff _ _).2
    refine ⟨r, rfl, hk, ?_⟩
    intro s hs
    have h := hall s hs
    simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨h.1.2, hg s hs, ?_⟩
    intro u hu
    rw [ht, List.head?_cons, Option.map_some, h.2 u hu, htv]

/-- Scaling mask coefficients preserves the message numbers. -/
theorem scaleForm_oracles (c : E) (ms : MaskForm) (im : Nat)
    (h : ∀ m ∈ ms, m.1.oracle = im) :
    ∀ m ∈ Psc.scaleForm c ms, m.1.oracle = im := by
  intro m hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
  exact h a ha

/-- The old part of the combined masks still refers to the index-mask message. -/
theorem claim_masks (pile : List TensorRow) (x : E) (im : Nat)
    (h : ∀ r ∈ pile, ∀ m ∈ r.masks, m.1.oracle = im) :
    ∀ m ∈ (Batt.claimOf pile x).masks, m.1.oracle = im := by
  intro m hm
  obtain ⟨p, hp, hm⟩ := List.mem_flatMap.1 hm
  rw [zipT_eq] at hp
  exact scaleForm_oracles p.1 p.2.masks im (h p.2 (List.of_mem_zip hp).2) m hm

/-- The row recipe preserves all three `rowOnTable` conditions. -/
theorem rowOnTable (S : LinShape) (im : Nat) (pile : List TensorRow) (o : Psc.Out)
    (hp : pile.all (Own.rowOnTable S im) = true)
    (hpoint : o.point.length = S.kCol)
    (hmasks : ∀ m ∈ o.rowMasks, m.1.oracle = im) :
    Own.rowOnTable S im (Batt.rowOf pile o) = true := by
  simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp ⊢
  refine ⟨⟨hmasks, hpoint⟩, ?_⟩
  intro t ht
  rw [weights] at ht
  obtain ⟨p, hp', ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  rw [scale_vars]
  exact (hp p.1 (List.of_mem_zip hp').1).2 u hu

/-- All masks of the actual sumcheck output have the same oracle as their inputs. -/
theorem out_masks (pile : List TensorRow) (x : E) (fresh : List Slot) (h : Psc.Heard) (im : Nat)
    (hp : ∀ r ∈ pile, ∀ m ∈ r.masks, m.1.oracle = im)
    (hf : ∀ s ∈ fresh, s.oracle = im) :
    ∀ m ∈ (Own.outOf (Batt.claimOf pile x) (Batt.summandOf pile x) fresh h).rowMasks,
      m.1.oracle = im := by
  intro m hm
  rcases List.mem_append.1 hm with hm | hm
  · exact hf m.1 (List.of_mem_zip hm).1
  · exact scaleForm_oracles _ _ im (claim_masks pile x im hp) m hm

/-- The actual combined row lies on the table when the decoded input rows do. -/
theorem combined_onTable (lay : Model.WsLay) (S : LinShape) (qs : List Recipe) (x : E)
    (fresh : List Slot) (h : Psc.Heard) (im : Nat)
    (hp : (qs.map (interpRow lay S)).all (Own.rowOnTable S im) = true)
    (hform : Own.pileForm S.kCol (qs.map (interpRow lay S)) = .ok ())
    (hr : h.rounds.length = S.kCol) (hf : ∀ s ∈ fresh, s.oracle = im) :
    Own.rowOnTable S im (combined lay S qs x fresh h) = true := by
  apply rowOnTable S im _ _ hp
  · rw [(K13Batt.row_fields (x := x) (fresh := fresh) hform hr).1, List.length_map, hr]
  · apply out_masks _ x fresh h im _ hf
    intro r hr' m hm
    have ht := List.all_eq_true.1 hp r hr'
    simp only [Own.rowOnTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
    exact ht.1.1 m hm

/-- The scalars used by the weight recipe are the arithmetic row cells' exact maps. -/
theorem combined_weights (lay : Model.WsLay) (S : LinShape) (qs : List Recipe) (x : E)
    (fresh : List Slot) (h : Psc.Heard)
    (hform : Own.pileForm S.kCol (qs.map (interpRow lay S)) = .ok ())
    (hr : h.rounds.length = S.kCol) :
    (combined lay S qs x fresh h).g =
      ((qs.map (interpRow lay S)).zip
        (((Batt.chiOf (qs.map (interpRow lay S)) x).zip (qs.map (interpRow lay S))).map
          fun p => mulE h.eps (mulE p.1 (eqEval p.2.psi (h.rounds.map (·.2)))))).flatMap
        (fun p => p.1.g.map fun t => t.scale p.2) := by
  unfold combined
  rw [weights, (K13Batt.row_fields (x := x) (fresh := fresh) hform hr).2.2]

end FlashVerify.Lane.Batch.K13Recipes

