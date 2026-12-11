import FlashVerify.Lane.Batch.K13Pile

/-!
# K13-C step pieces: the pile-row shape circuit

`shapeCircuit` checks every mask message number and every tensor's variable
count, plus the column-point length. `ShapeRep` relates these cells to the
decoded row, rather than accepting an unproved rowsOn flag. The recipe-log
reader must supply this relation. This is a side circuit; the whole joined
block's `ChunkVm.StepOK` and the statement-effects circuit are not defined here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Step

open FlashVerify.E3 (P)

structure ShapeIn (nm ng : Nat) (F : Type) where
  maskIds : Vector F nm
  weightVars : Vector F ng
  psiLen : F
deriving ProvableStruct

theorem shape_size (nm ng : Nat) : ProvableType.size (ShapeIn nm ng) = nm + ng + 1 := by
  change nm + (ng + (1 + 0)) = nm + ng + 1
  omega

def shapeMain (nm ng im kr kc : Nat) (x : Var (ShapeIn nm ng) (F P)) : Circuit (F P) Unit := do
  .forEach x.maskIds fun o => assertZero (o - Expression.const (im : F P))
  .forEach x.weightVars fun v => assertZero (v - Expression.const (kr : F P))
  assertZero (x.psiLen - Expression.const (kc : F P))

instance shapeElaborated (nm ng im kr kc : Nat) :
    ElaboratedCircuit (F P) (ShapeIn nm ng) unit (shapeMain nm ng im kr kc) := by
  elaborate_circuit

def ShapeSpec (nm ng im kr kc : Nat) (x : ShapeIn nm ng (F P)) : Prop :=
  (∀ j : Fin nm, x.maskIds[j] = (im : F P)) ∧
  (∀ j : Fin ng, x.weightVars[j] = (kr : F P)) ∧ x.psiLen = (kc : F P)

theorem shape_soundness (nm ng im kr kc : Nat) :
    GeneralFormalCircuit.Soundness (Input := ShapeIn nm ng) (Output := unit) (F P)
      (shapeMain nm ng im kr kc) (fun _ _ => True) (fun x _ _ => ShapeSpec nm ng im kr kc x) := by
  circuit_proof_start [shapeMain]
  obtain ⟨hm, hg, hp⟩ := h_holds
  obtain ⟨hM, hG, -⟩ := h_input
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [← hM]
    simpa only [Fin.getElem_fin, Vector.getElem_map] using sub_eq_zero.mp (hm j)
  · intro j
    rw [← hG]
    simpa only [Fin.getElem_fin, Vector.getElem_map] using sub_eq_zero.mp (hg j)
  · exact sub_eq_zero.mp hp

theorem shape_completeness (nm ng im kr kc : Nat) :
    GeneralFormalCircuit.Completeness (Input := ShapeIn nm ng) (Output := unit) (F P)
      (shapeMain nm ng im kr kc) (fun x _ _ => ShapeSpec nm ng im kr kc x)
      (fun x _ _ => ShapeSpec nm ng im kr kc x) := by
  circuit_proof_start [shapeMain]
  obtain ⟨hM, hG, -⟩ := h_input
  obtain ⟨hm, hg, hp⟩ := h_assumptions
  refine ⟨⟨?_, ?_, ?_⟩, hm, hg, hp⟩
  · intro j
    have h := hm j
    rw [← hM] at h
    simpa only [Fin.getElem_fin, Vector.getElem_map] using sub_eq_zero.mpr h
  · intro j
    have h := hg j
    rw [← hG] at h
    simpa only [Fin.getElem_fin, Vector.getElem_map] using sub_eq_zero.mpr h
  · exact sub_eq_zero.mpr hp

def shapeCircuit (nm ng im kr kc : Nat) :
    GeneralFormalCircuit (F P) (ShapeIn nm ng) unit where
  main := shapeMain nm ng im kr kc
  elaborated := shapeElaborated nm ng im kr kc
  Spec x _ _ := ShapeSpec nm ng im kr kc x
  ProverAssumptions x _ _ := ShapeSpec nm ng im kr kc x
  ProverSpec x _ _ := ShapeSpec nm ng im kr kc x
  soundness := shape_soundness nm ng im kr kc
  completeness := shape_completeness nm ng im kr kc

/-- Each shape cell is read from the actual decoded row. -/
structure ShapeRep {nm ng : Nat} (x : ShapeIn nm ng (F P)) (r : OnBytes.TensorRow) : Prop where
  masks : x.maskIds.toList.map ZMod.val = r.masks.map (·.1.oracle)
  weights : x.weightVars.toList.map ZMod.val = r.g.map OnBytes.Tensor.vars
  point : x.psiLen.val = r.psi.length

/-- Honest shape cells come directly from the decoded row, without a Boolean flag. -/
def shapeCells (r : OnBytes.TensorRow) : ShapeIn r.masks.length r.g.length (F P) :=
  ⟨Vector.ofFn (fun j => ((r.masks[j]).1.oracle : F P)),
    Vector.ofFn (fun j => ((r.g[j]).vars : F P)), (r.psi.length : F P)⟩

theorem shapeCells_spec (S : OnBytes.Params.LinShape) (im : Nat) (r : OnBytes.TensorRow)
    (h : VerifiableInference.Desc.K13.Own.rowOnTable S im r = true) :
    ShapeSpec r.masks.length r.g.length im S.kRow S.kCol (shapeCells r) := by
  simp only [VerifiableInference.Desc.K13.Own.rowOnTable, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp only [shapeCells, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [h.1.1 _ (List.getElem_mem j.isLt)]
  · intro j
    simp only [shapeCells, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [h.2 _ (List.getElem_mem j.isLt)]
  · change (r.psi.length : F P) = (S.kCol : F P)
    rw [h.1.2]

theorem shape_onTable {nm ng im : Nat} (S : OnBytes.Params.LinShape)
    {x : ShapeIn nm ng (F P)} {r : OnBytes.TensorRow}
    (hi : im < 2 ^ 63) (hr : S.kRow < 2 ^ 63) (hc : S.kCol < 2 ^ 63)
    (h : ShapeSpec nm ng im S.kRow S.kCol x) (rep : ShapeRep x r) :
    VerifiableInference.Desc.K13.Own.rowOnTable S im r = true := by
  obtain ⟨hm, hg, hp⟩ := h
  have hallM : ∀ v ∈ x.maskIds.toList, v.val = im := by
    intro v hv
    obtain ⟨j, hj, he⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 hv)
    subst v
    exact K13Front.natCast_val_eq hi (hm ⟨j, hj⟩)
  have hallG : ∀ v ∈ x.weightVars.toList, v.val = S.kRow := by
    intro v hv
    obtain ⟨j, hj, he⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 hv)
    subst v
    exact K13Front.natCast_val_eq hr (hg ⟨j, hj⟩)
  simp only [VerifiableInference.Desc.K13.Own.rowOnTable, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true]
  refine ⟨⟨?_, rep.point.symm.trans (K13Front.natCast_val_eq hc hp)⟩, ?_⟩
  · intro m hm'
    have hm' : m.1.oracle ∈ x.maskIds.toList.map ZMod.val := by
      rw [rep.masks]; exact List.mem_map.mpr ⟨m, hm', rfl⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hm'
    exact he.symm.trans (hallM v hv)
  · intro t ht
    have ht' : t.vars ∈ x.weightVars.toList.map ZMod.val := by
      rw [rep.weights]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨v, hv, he⟩ := List.mem_map.mp ht'
    exact he.symm.trans (hallG v hv)

/-- The log read and the per-recipe shape circuits discharge the front's rowsOn flag.
The decoder and shape cells must be supplied by the same reader table. -/
theorem logged_onTable {C : Type} {m : Nat} (lay : OnBytes.Model.WsLay)
    (S : OnBytes.Params.LinShape)
    (ls : FlashVerify.Contract.Ledger.LogStateForR VerifiableInference.Desc.First.S C m)
    (cs : ls.Cells (F P)) (cc : ClaimCut (F P)) (s : VerifiableInference.Desc.First.S)
    (hrel : (K13Pile.pileState lay S ls).rel.Rel
      ((cs, cc) : ProvablePair ls.Cells ClaimCut (F P)) s)
    {w : List (F P)} {n : Nat} (hread : cc.Holds w n)
    (hi : s.out.indexMasks < 2 ^ 63) (hr : S.kRow < 2 ^ 63) (hc : S.kCol < 2 ^ 63)
    (hshapes : ∀ qs, K13Pile.recipeC.decL n w = some (qs, []) → ∀ q ∈ qs,
      ∃ nm ng, ∃ x : ShapeIn nm ng (F P),
        ShapeSpec nm ng s.out.indexMasks S.kRow S.kCol x ∧
          ShapeRep x (K13Pile.interpRow lay S q)) :
    s.out.pending.all (VerifiableInference.Desc.K13.Own.rowOnTable S s.out.indexMasks) = true ∨
      FlashVerify.Contract.HashCollision := by
  rcases K13Pile.pileRead_state lay S ls cs cc s hrel hread with ⟨qs, hd, hp⟩ | hcol
  · left
    rw [hp, List.all_map, List.all_eq_true]
    intro q hq
    obtain ⟨nm, ng, x, hx, rep⟩ := hshapes qs hd q hq
    exact shape_onTable S hi hr hc hx rep
  · exact Or.inr hcol

end FlashVerify.Lane.Batch.K13Step

