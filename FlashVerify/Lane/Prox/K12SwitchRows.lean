import FlashVerify.Lane.Prox.K12InsertView
import FlashVerify.Lane.Prox.K12ShapeSwitchDimensions

/-! SWITCH, first pieces: the switch's whole `addRowS` fold under the normalized
observation, and the made rows' envelopes on either side from K12-6S's
`switchRows_g28_of_target`. The second side's envelopes come from its own
maker facts, so no success of its guard is assumed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

theorem rowShape_withRow (S : Statement) (g : Nat) (r x : Row) :
    RowShape (OnBytes.Slice.withRow S g r) x ↔ RowShape S x := Iff.rfl

/-- The switch's row insertions, one after another. Each row on the second
side needs only its own envelope and order at the starting statement. -/
theorem addRowsS_view (g : Nat) :
    ∀ (rs rs' : List Row) (S S' out : Statement), statementObs S = statementObs S' →
      List.Forall₂ (fun r r' => rowObs r = rowObs r') rs rs' →
      (∀ r' ∈ rs', RowShape S' r' ∧ OnBytes.Slice.ProxRun.OrderRow r') →
      rs.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok out →
      ∃ out', rs'.foldlM (fun S r => Tw.L9.addRowS S g r) S' = .ok out' ∧
        statementObs out = statementObs out'
  | [], [], S, S', out, hS, _, _, h => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨S', rfl, hS⟩
  | r :: rs, r' :: rs', S, S', out, hS, hrel, hsh, h => by
    obtain ⟨hr, hrel'⟩ := List.forall₂_cons.mp hrel
    simp only [List.foldlM] at h ⊢
    cases hx : Tw.L9.addRowS S g r with
    | error e => rw [hx] at h; cases h
    | ok S1 =>
      rw [hx] at h
      have hsafe := switch_addRow_safe hx
      have h' := hsh r' List.mem_cons_self
      obtain ⟨S1', hx', hS1⟩ := addRowS_view hS g hr hsafe.1 h'.1 hsafe.2 h'.2 hx
      rw [hx']
      have hS1e : S1' = OnBytes.Slice.withRow S' g r' := (switch_addRow_guard hx').2
      refine addRowsS_view g rs rs' S1 S1' out hS1 hrel' ?_ h
      intro x hm
      have hx2 := hsh x (List.mem_cons_of_mem r' hm)
      rw [hS1e]
      exact ⟨(rowShape_withRow S' g r' x).2 hx2.1, hx2.2⟩
  | [], _ :: _, _, _, _, _, hrel, _, _ => by cases hrel
  | _ :: _, [], _, _, _, _, hrel, _, _ => by cases hrel

/-- A made row's form guard gives its envelope; with the same terms as an
ordered row, it gives the second row's order too. -/
theorem rowShape_of_g28 {S : Statement} {G : Group} {r : Row}
    (h : K12Shape.g28 S G r = true) : RowShape S r ∧ ∀ f ∈ r.forms.toList, StoreOrder f.c := by
  have hall : ∀ f ∈ r.forms.toList, Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0
      = true ∧ Own.formFits f.c (S.tableBits f.oracle .main) = true := by
    intro f hf
    have := List.all_eq_true.mp (by simpa only [K12Shape.g28, Array.all_toList] using h) f hf
    simpa only [Bool.and_eq_true] using this
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · exact (K12Shape.safe_of_fit (hall f hf).2).1
  · exact (K12Shape.safe_of_fit (hall f hf).2).2

theorem orderRow_of_obs {r r' : Row} (hr : rowObs r = rowObs r')
    (ho : OnBytes.Slice.ProxRun.OrderRow r) (hf : ∀ f ∈ r'.forms.toList, StoreOrder f.c) :
    OnBytes.Slice.ProxRun.OrderRow r' := by
  have h0 := congrArg Prod.fst hr
  have ht := congrArg Row.terms h0
  dsimp only [rowObs] at ht
  exact ⟨fun t hm => ho.1 t (ht ▸ hm), hf⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
