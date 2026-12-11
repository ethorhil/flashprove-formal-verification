import FlashVerify.Field.E3
import Johnson.Desc.Own.Batch

/-! Structural preservation of the kept list in Own.batch. This needs no
coefficient law, RowFits assumption or imported whole-Mathlib row-law module:
when every layout mark is false, none of the successful update branches can
write the kept field. -/
namespace FlashVerify.Lane.Prox.RecordBatchKept
open OnBytes VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem foldlM_keeps {A B C : Type} (key : B → C) (f : B → A → Option B)
    (step : ∀ a b b', f b a = some b' → key b' = key b)
    (xs : List A) (b b' : B) (h : xs.foldlM f b = some b') : key b' = key b := by
  induction xs generalizing b b' with
  | nil => simpa using congrArg (Option.map key) h.symm
  | cons a xs ih =>
    cases hf : f b a with
    | none => simp [List.foldlM_cons, hf] at h
    | some mid =>
      have ht : xs.foldlM f mid = some b' := by simpa [List.foldlM_cons, hf] using h
      exact (ih mid b' ht).trans (step a b mid hf)

theorem term_kept (S : Statement) (L : GroupLayout)
    (hL : ∀ i, L.kept.getD i false = false) (x : E) (acc acc' : GroupRow) (t : Term)
    (h : Own.termInto S L x acc t = some acc') : acc'.kept = acc.kept := by
  unfold Own.termInto at h
  simp only [hL, Bool.false_eq_true, if_false] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem entry_kept (S : Statement) (L : GroupLayout)
    (hL : ∀ i, L.kept.getD i false = false) (x : E) (acc acc' : GroupRow)
    (o : Nat) (part : Part) (index : Nat) (coeff : E)
    (h : Own.entryInto S L x acc o part index coeff = some acc') : acc'.kept = acc.kept := by
  unfold Own.entryInto at h
  simp only [hL, Bool.false_eq_true, if_false] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem form_kept (S : Statement) (L : GroupLayout)
    (hL : ∀ i, L.kept.getD i false = false) (x : E) (acc acc' : GroupRow) (f : MainForm)
    (h : Own.formInto S L x acc f = some acc') : acc'.kept = acc.kept := by
  unfold Own.formInto at h
  simp only [hL, Bool.false_eq_true, if_false] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem row_kept (S : Statement) (L : GroupLayout)
    (hL : ∀ i, L.kept.getD i false = false) (row : Row) (x : E) (acc acc' : GroupRow)
    (h : Own.rowInto S L row x acc = some acc') : acc'.kept = acc.kept := by
  unfold Own.rowInto at h
  simp only [← Array.foldlM_toList, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, rfl⟩ := h
  have e1 := foldlM_keeps (fun g : GroupRow => g.kept) _
    (fun t b b' hb => term_kept S L hL x b b' t hb) _ _ _ h1
  have e2 := foldlM_keeps (fun g : GroupRow => g.kept) _
    (fun (u : Single) b b' hb => entry_kept S L hL x b b' u.oracle u.part u.index u.coeff hb)
    _ _ _ h2
  have e3 := foldlM_keeps (fun g : GroupRow => g.kept) _
    (fun (w : Run) b b' hb => by
      unfold Own.runInto at hb
      exact foldlM_keeps (fun g : GroupRow => g.kept) _
        (fun j c c' hc => entry_kept S L hL x c c' w.oracle w.part
          (w.first + w.step * j) (w.coeffs.get j) hc) _ _ _ hb) _ _ _ h3
  have e4 := foldlM_keeps (fun g : GroupRow => g.kept) _
    (fun f b b' hb => form_kept S L hL x b b' f hb) _ _ _ h4
  have e0 : (acc.ready L).kept = acc.kept := by
    unfold GroupRow.ready
    split <;> rfl
  dsimp only at e1 e2 e3 e4
  show a4.kept = acc.kept
  rw [e4, e3, e2, e1, e0]

theorem batch_kept_empty (S : Statement) (g : Nat) (input : RunInput) (x : E)
    (hL : ∀ i, input.layout.kept.getD i false = false) (row : GroupRow)
    (h : Own.batch S g input x = some row) : row.kept = #[] := by
  unfold Own.batch at h
  simp only [← Array.foldlM_toList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨s, hfold, hlast⟩ := h
  have hf := foldlM_keeps (fun s : GroupRow × Row × E => s.1.kept) _
    (fun r b b' hb => by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hb
      obtain ⟨acc, hacc, rfl⟩ := hb
      exact row_kept S input.layout hL _ _ _ _ hacc) _ _ _ hfold
  have hl := row_kept S input.layout hL _ _ _ _ hlast
  exact hl.trans hf

end FlashVerify.Lane.Prox.RecordBatchKept
