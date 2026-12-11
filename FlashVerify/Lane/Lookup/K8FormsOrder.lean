import FlashVerify.Lane.Lookup.K8CutD
import FlashVerify.Serial.ValueLaw

/-!
# K8 forms order: `OrderAll` gives `FormsOrder`

Every form of every run row sits at a form position (`.open` for plain and generator rows,
`.sample` for the members' sample rows), and `OrderAll` orders every stored form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Lookup.K8FormsOrder

open FlashVerify.Serial
open FlashVerify.Serial.ValueLaw
open VerifiableInference.Desc
open VerifiableInference.Desc.First (S)
open FlashVerify.Lane.Lookup.K8CutD

/-- Membership in a `foldl (· ++ ·)` accumulation over a list. -/
theorem mem_foldl_append {α β : Type} (f : α → Array β) (L : List α) (acc : Array β) (x : β) :
    x ∈ (L.foldl (fun a o => a ++ f o) acc).toList ↔ x ∈ acc.toList ∨ ∃ o ∈ L, x ∈ (f o).toList := by
  induction L generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    simp only [Array.toList_append, List.mem_append, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨o, ho, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨o, Or.inr ho, h⟩
    · rintro (h | ⟨o, ho | ho, h⟩)
      · exact Or.inl (Or.inl h)
      · subst ho; exact Or.inl (Or.inr h)
      · exact Or.inr ⟨o, ho, h⟩

/-- A form of a row of `rs` is read by `rowFormAt` at some row and form index. -/
theorem rowFormAt_of_mem {rs : Array OnBytes.Row} {row : OnBytes.Row}
    (hr : row ∈ rs.toList) {f : OnBytes.MainForm} (hf : f ∈ row.forms.toList) :
    ∃ r m, rowFormAt rs r m = some f.c := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at hr hf
  obtain ⟨r, hr⟩ := hr
  obtain ⟨m, hm⟩ := hf
  exact ⟨r, m, by simp [rowFormAt, hr, hm]⟩

theorem formsOrder_of_orderAll {s : S} (h : OrderAll s) : FormsOrder s := by
  intro G hG row hrow f hf
  have hopen : row ∈ G.rows.toList →
      OnBytes.Slice.ProxRun.OrderForm f.c := by
    intro hr
    obtain ⟨r, m, hrm⟩ := rowFormAt_of_mem hr hf
    exact h (.open (K9.recOf s).frame.group r m) f.c (by
      simp [formAt, stFormAt, hG, hrm])
  unfold OnBytes.Slice.runRows at hrow
  simp only [Array.toList_append, List.mem_append] at hrow
  rcases hrow with (hrow | hrow) | hrow
  · exact hopen (by simpa using (Array.mem_filter.mp (Array.mem_toList_iff.mp hrow)).1)
  · rw [← Array.foldl_toList, mem_foldl_append] at hrow
    simp only [List.not_mem_nil, false_or] at hrow
    obtain ⟨o, -, ho⟩ := hrow
    cases hO : s.st.oracles[o]? with
    | none => simp [hO] at ho
    | some x =>
      simp only [hO, Option.map_some, Option.getD_some] at ho
      obtain ⟨r, m, hrm⟩ := rowFormAt_of_mem ho hf
      exact h (.sample o r m) f.c (by simp [formAt, stFormAt, hO, hrm])
  · exact hopen (by simpa using (Array.mem_filter.mp (Array.mem_toList_iff.mp hrow)).1)

end FlashVerify.Lane.Lookup.K8FormsOrder
