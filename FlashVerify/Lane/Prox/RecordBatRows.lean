import FlashVerify.Lane.Prox.RecordFrontRowView
import FlashVerify.Lane.Prox.RecordExecution
import FlashVerify.Lane.Prox.RecordRowL
import FlashVerify.Lane.Prox.K12Bat
import Johnson.Desc.Own.ShapesAgree
import Johnson.Desc.Own.RowsAgree

/-! Every BAT run row, including samples, is checked before beginRun.
The read erases only kind/target, which rowInB ignores. It does not erase
coefficients, terms, runs, forms or row order. Only rowL's seven shape clauses
are used: applying its pad-zero clause to sample rows is unnecessary. The shape/code transport to
the begun state is proved here, rather than assumed by the adapter. -/
namespace FlashVerify.Lane.Prox.RecordBatRows
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def erase (r : OnBytes.Row) : OnBytes.Row := { r with kind := .plain, target := OnBytes.zeroE }

theorem rowInB_erase (S : OnBytes.Statement) (G : OnBytes.Group) (r : OnBytes.Row) :
    OnBytes.Means.rowInB S G (erase r) = OnBytes.Means.rowInB S G r := rfl

theorem rowInB_of_rowL (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group) (r : OnBytes.Row)
    (hg : S.groups[g]? = some G) (h : Ground.ok (Ground.rowL S g r) = true) :
    OnBytes.Means.rowInB S G r = true := by
  obtain ⟨H, hH, _, _, ht, hu, hr, hf, _⟩ := (rowL_iff S g r).mp h
  have heq : H = G := Option.some.inj (hH.symm.trans hg)
  subst H
  simp only [OnBytes.Means.rowInB, Own.placeFits_agrees, Own.formFits_agrees,
    Array.all_toList, Bool.and_eq_true, and_assoc]
  refine ⟨?_, hu, ?_, hf⟩
  · apply Array.all_eq_true.mpr
    intro k hk
    have hterm := Array.all_eq_true.mp ht k hk
    simp only [Bool.and_eq_true] at hterm
    exact hterm.2
  · apply Array.all_eq_true.mpr
    intro k hk
    have hrun := Array.all_eq_true.mp hr k hk
    simp only [Bool.and_eq_true, and_assoc] at hrun ⊢
    exact hrun.2

theorem rowInB_of_shape (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group) (r : OnBytes.Row)
    (hg : S.groups[g]? = some G) (h : rowShapeTest S g r = true) :
    OnBytes.Means.rowInB S G r = true := by
  obtain ⟨H, hH, _, _, ht, hu, hr, hf⟩ := (rowShapeTest_iff S g r).mp h
  have heq : H = G := Option.some.inj (hH.symm.trans hg)
  subst H
  simp only [OnBytes.Means.rowInB, Own.placeFits_agrees, Own.formFits_agrees,
    Array.all_toList, Bool.and_eq_true, and_assoc]
  refine ⟨?_, hu, ?_, hf⟩
  · apply Array.all_eq_true.mpr
    intro k hk
    have hterm := Array.all_eq_true.mp ht k hk
    simp only [Bool.and_eq_true] at hterm
    exact hterm.2
  · apply Array.all_eq_true.mpr
    intro k hk
    have hrun := Array.all_eq_true.mp hr k hk
    simp only [Bool.and_eq_true, and_assoc] at hrun ⊢
    exact hrun.2

theorem shape_tableBits (S T : OnBytes.Statement) (hc : S.codes = T.codes)
    (hs : ∀ o : Nat, (S.oracles[o]?).map (·.shape) = (T.oracles[o]?).map (·.shape))
    (o : Nat) (p : OnBytes.Part) : S.tableBits o p = T.tableBits o p := by
  have h := hs o
  unfold OnBytes.Statement.tableBits OnBytes.Statement.rowBits OnBytes.Statement.placeBits
  cases hx : S.oracles[o]? <;> cases hy : T.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at h ⊢
  · cases h
  · cases h
  · rw [h, hc]

theorem shape_there (S T : OnBytes.Statement)
    (hs : ∀ o : Nat, (S.oracles[o]?).map (·.shape) = (T.oracles[o]?).map (·.shape))
    (o : Nat) (p : OnBytes.Part) : Own.tableThere S o p = Own.tableThere T o p := by
  have h := hs o
  unfold Own.tableThere
  cases hx : S.oracles[o]? <;> cases hy : T.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq,
      Option.any_none, Option.any_some] at h ⊢
  · cases h
  · cases h
  · rw [h]

theorem shape_rowInB (S T : OnBytes.Statement) (G H : OnBytes.Group)
    (hc : S.codes = T.codes)
    (hs : ∀ o : Nat, (S.oracles[o]?).map (·.shape) = (T.oracles[o]?).map (·.shape))
    (hm : G.members = H.members) (r : OnBytes.Row) :
    OnBytes.Means.rowInB S G r = OnBytes.Means.rowInB T H r := by
  simp only [OnBytes.Means.rowInB, Own.placeFits_agrees, Own.placeFits,
    shape_tableBits S T hc hs, shape_there S T hs, hm]

theorem closed_groups (os : List Nat) (S : OnBytes.Statement) :
    (OnBytes.Slice.closeLedgers S os).groups = S.groups := by
  induction os generalizing S with
  | nil => rfl
  | cons o os ih => exact ih _

theorem closed_codes (os : List Nat) (S : OnBytes.Statement) :
    (OnBytes.Slice.closeLedgers S os).codes = S.codes := by
  induction os generalizing S with
  | nil => rfl
  | cons o os ih => exact ih _

theorem closed_shapes (os : List Nat) (S : OnBytes.Statement) (o : Nat) :
    ((OnBytes.Slice.closeLedgers S os).oracles[o]?).map (·.shape) =
      (S.oracles[o]?).map (·.shape) := by
  induction os generalizing S with
  | nil => rfl
  | cons a os ih =>
    change ((OnBytes.Slice.closeLedgers _ os).oracles[o]?).map (·.shape) = _
    rw [ih]
    simp only [Array.getElem?_modify]
    split
    · cases S.oracles[o]? <;> rfl
    · rfl

theorem shape_rowBits (S T : OnBytes.Statement)
    (hs : ∀ o : Nat, (S.oracles[o]?).map (·.shape) = (T.oracles[o]?).map (·.shape))
    (o : Nat) (p : OnBytes.Part) : S.rowBits o p = T.rowBits o p := by
  have h := hs o
  unfold OnBytes.Statement.rowBits
  cases hx : S.oracles[o]? <;> cases hy : T.oracles[o]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at h ⊢
  · cases h
  · cases h
  · rw [h]

theorem begun_group (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group)
    (hg : S.groups[g]? = some G) :
    (OnBytes.Slice.begun S g G).groups[g]? = some { G with inRun := true, rows := #[] } := by
  simp only [OnBytes.Slice.begun, closed_groups, Array.getElem?_modify,
    hg, Option.map_some, ite_true]

theorem rowInB_begun (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group) (r : OnBytes.Row) :
    OnBytes.Means.rowInB (OnBytes.Slice.begun S g G) { G with inRun := true, rows := #[] } r =
      OnBytes.Means.rowInB S G r := by
  apply shape_rowInB
  · exact closed_codes G.members.toList S
  · intro o
    exact closed_shapes G.members.toList S o
  · rfl

def rowValidator (w : RowContextSize) (r : RowSize) (cap : RowCapacity r)
    (layout : RowInput w r (F P)) : Checked (RowInput w r) :=
  both ⟨rowShapeLock w r layout, fun _ _ => trivial⟩
    (right ⟨rowPairs r cap.terms cap.forms cap.tensors cap.pairs cap.dense,
      fun _ _ => trivial⟩)

theorem rowValidator_shape {w : RowContextSize} {r : RowSize} (cap : RowCapacity r)
    (layout i : RowInput w r (F P)) (d : ProverData (F P))
    (h : (rowValidator w r cap layout).circuit.Spec i () d) :
    rowShapeTest (rowStatementAbs i.1) i.1.group.val (rowAbs i.2) = true := by
  obtain ⟨hshape, hpairs⟩ := h
  change shapeInput i = shapeInput layout ∧ _ at hshape
  change (i.1, rowShapeCells i.2) = (layout.1, rowShapeCells layout.2) ∧ _ at hshape
  have hc := congrArg (fun z : RowInput w r (F P) => z.1) hshape.1
  have hr := congrArg (fun z : RowInput w r (F P) => z.2) hshape.1
  dsimp only at hc hr
  rw [rowShapeCells_test _ _ _ hpairs, hc, hr]
  exact hshape.2

def checked (n : Nat) (w : RowContextSize) (r : RowSize) (cap : RowCapacity r)
    (layout : Vector (RowInput w r (F P)) n) :
    Checked (ProvableVector (RowInput w r) n) :=
  sequence ((List.finRange n).map fun k => indexAt k (rowValidator w r cap layout[k]))

structure Reading {n : Nat} {w : RowContextSize} {r : RowSize}
    (i : Vector (RowInput w r (F P)) n) (t : K12.T12) (G : OnBytes.Group) : Prop where
  states : ∀ k : Fin n, rowStatementAbs i[k].1 = rowStatementView t.st
  groups : ∀ k : Fin n, i[k].1.group.val = t.g
  rows : (K12Bat.inputFor t G).rows.map erase = (i.map fun x => rowAbs x.2).toArray

theorem rows_of_spec (n : Nat) (w : RowContextSize) (r : RowSize) (cap : RowCapacity r)
    (layout i : Vector (RowInput w r (F P)) n)
    (t : K12.T12) (G : OnBytes.Group) (hG : t.st.groups[t.g]? = some G)
    (rd : Reading i t G) (d : ProverData (F P))
    (h : (checked n w r cap layout).circuit.Spec i () d) :
    ∀ k (hk : k < (K12Bat.inputFor t G).rows.size),
      ((OnBytes.Slice.begun t.st t.g G).groups[t.g]?).any
        (fun H => OnBytes.Means.rowInB (OnBytes.Slice.begun t.st t.g G) H
          (K12Bat.inputFor t G).rows[k]) = true := by
  have hn : (K12Bat.inputFor t G).rows.size = n := by
    have hsize := congrArg Array.size rd.rows
    simpa using hsize
  intro k hk
  have hkn : k < n := by omega
  let j : Fin n := ⟨k, hkn⟩
  have each := (sequence_spec (I := ProvableVector (RowInput w r) n) _ i d).mp h
    (indexAt j (rowValidator w r cap layout[j]))
    (List.mem_map.mpr ⟨j, by simp, rfl⟩)
  have hs := rowValidator_shape cap layout[j] i[j] d each
  rw [rd.states j, rd.groups j, rowShapeTest, rowView_rowL] at hs
  change rowShapeTest t.st t.g (rowAbs i[j].2) = true at hs
  have hrow : erase (K12Bat.inputFor t G).rows[k] = rowAbs i[j].2 := by
    have hr := congrArg (fun xs : Array OnBytes.Row => xs[k]?) rd.rows
    simpa only [Array.getElem?_map, Array.getElem?_eq_getElem hk,
      Vector.getElem?_toArray, Vector.getElem?_eq_getElem hkn,
      Vector.getElem_map, Option.map_some, Option.some.injEq, j] using hr
  have hin := rowInB_of_shape t.st t.g G (rowAbs i[j].2) hG hs
  rw [← hrow, rowInB_erase] at hin
  rw [begun_group t.st t.g G hG, Option.any_some, rowInB_begun]
  exact hin

end FlashVerify.Lane.Prox.RecordBatRows
