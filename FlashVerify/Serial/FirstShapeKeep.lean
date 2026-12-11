import FlashVerify.Serial.FirstShapeOk
import Johnson.Desc.First.Base.Ground

/-!
# The first chain's `ShapeOk`: kept by the ground functions (part 1, `addRowP`)

Front 4.4, `FirstRelW` instantiation; design in `docs/lane-notes/firstrelw-inst.md`.
`StOk st` (`FirstShapeOk.lean`) is the `ShapeOk` part of `InvF` as a fact about `st` alone.

* **`tableBits_eq_of_shape`**: `tableBits o` reads only `codes` and oracle `o`'s shape.
* **`oracle_of_placeFits`**: `Own.placeFits … o …` forces oracle `o` to be there. This SETTLES,
  by proof, the claim that `addRow`'s place check makes every stored form's oracle exist.
* **`forms_of_rowL`**: `addRow`'s clauses (`Ground.rowL`) give every new form's oracle and its
  `fits` at the table's bits.
* **`stOk_withRow`**, **`stOk_addRowP`**: adding an open row keeps `StOk`.

Not here yet: `admitP`, `beginRunP`, the oracle-appending functions (where
`tableBits_eq_of_shape` and the oracle conjunct are used), and the per-block lifts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes

/-- `tableBits o` reads only the codes and oracle `o`'s shape. -/
theorem tableBits_eq_of_shape {S S' : Statement} (hc : S'.codes = S.codes) {o : Nat}
    (hs : (S'.oracles[o]?).map (·.shape) = (S.oracles[o]?).map (·.shape)) (p : Part) :
    S'.tableBits o p = S.tableBits o p := by
  unfold Statement.tableBits Statement.rowBits Statement.placeBits
  rw [hc]
  cases h1 : S.oracles[o]? <;> cases h2 : S'.oracles[o]? <;> simp_all

/-- **A place that fits is in an oracle that is there.** -/
theorem oracle_of_placeFits {S : Statement} {G : Group} {o : Nat} {part : Part} {vars index : Nat}
    (h : VerifiableInference.Desc.Own.placeFits S G o part vars index = true) :
    (S.oracles[o]?).isSome = true := by
  unfold VerifiableInference.Desc.Own.placeFits VerifiableInference.Desc.Own.tableThere at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, ht⟩, _⟩, _⟩ := h
  cases hx : S.oracles[o]? with
  | none => rw [hx] at ht; simp at ht
  | some _ => rfl

/-- **`addRow`'s clauses on the forms**: every form of the new row has its oracle there and fits
its table. -/
theorem forms_of_rowL {S : Statement} {g : Nat} {row : Row}
    (h : VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.rowL S g row) = true) :
    ∀ f ∈ row.forms.toList,
      (S.oracles[f.oracle]?).isSome = true ∧ f.c.fits (S.tableBits f.oracle .main) = true := by
  intro f hf
  unfold VerifiableInference.Desc.Ground.ok VerifiableInference.Desc.Ground.rowL at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hG, -, -, -, -, -, hF, -⟩ := h
  cases hg : S.groups[g]? with
  | none => rw [hg] at hG; simp at hG
  | some G =>
    rw [hg] at hF
    simp only [VerifiableInference.Desc.Ground.has, Option.map_some, Option.getD_some] at hF
    rw [← Array.all_toList, List.all_eq_true] at hF
    have hff := hF f hf
    simp only [Bool.and_eq_true] at hff
    refine ⟨oracle_of_placeFits hff.1, ?_⟩
    rw [VerifiableInference.Desc.Own.formFits_agrees]
    exact hff.2

/-- **A further open row keeps `StOk`**, given `addRow`'s clauses. -/
theorem stOk_withRow {S : Statement} {g : Nat} {row : Row} (hS : StOk S)
    (h : VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.rowL S g row) = true) :
    StOk (OnBytes.Slice.withRow S g row) := by
  intro p f hf
  cases p with
  | sample o r m => exact hS (.sample o r m) f hf
  | «open» g' r m =>
    simp only [stMainAt, OnBytes.Slice.withRow, Array.getElem?_modify] at hf
    by_cases hgg : g = g'
    · subst hgg
      rw [if_pos rfl] at hf
      cases hG : S.groups[g]? with
      | none => rw [hG] at hf; simp at hf
      | some G =>
        rw [hG] at hf
        simp only [Option.map_some, Option.bind_some, rowMainAt, Array.getElem?_push] at hf
        by_cases hr : r = G.rows.size
        · rw [if_pos hr] at hf
          simp only [Option.bind_some] at hf
          have hmem : f ∈ row.forms.toList := by
            obtain ⟨i, hi⟩ : ∃ i, row.forms[m]? = some f := ⟨m, hf⟩
            exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
          exact forms_of_rowL h f hmem
        · rw [if_neg hr] at hf
          exact hS (.open g r m) f (by simp only [stMainAt, rowMainAt, hG, Option.bind_some]; exact hf)
    · rw [if_neg hgg] at hf
      exact hS (.open g' r m) f hf
  | rowsC _ => simp [stMainAt] at hf
  | rowsKept _ _ => simp [stMainAt] at hf
  | finRowC => simp [stMainAt] at hf
  | finRowKept _ => simp [stMainAt] at hf

/-- **`addRowP` keeps `StOk`.** -/
theorem stOk_addRowP {L : Type} {d d' : Desc.Plain.DState L} {g : Nat} {row : Row}
    (hS : StOk d.st) (h : VerifiableInference.Desc.Ground.addRowP d g row = some d') : StOk d'.st := by
  unfold VerifiableInference.Desc.Ground.addRowP at h
  split at h
  · rename_i hok
    cases h
    exact stOk_withRow hS hok
  · cases h

end FlashVerify.Serial.FirstShapeOk
