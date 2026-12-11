import FlashVerify.Lane.Prox.K12BatchView

/-! The switch's stored-row insertion under the normalized complete-state view. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

theorem withRow_view {S S' : Statement} (hS : statementObs S = statementObs S')
    (g : Nat) {r r' : Row} (hr : rowObs r = rowObs r') :
    statementObs (OnBytes.Slice.withRow S g r) =
      statementObs (OnBytes.Slice.withRow S' g r') := by
  have hc := congrArg Prod.fst hS
  have ho := congrArg (fun x => x.2.1) hS
  refine Prod.ext hc (Prod.ext ho ?_)
  simp only [statementObs, OnBytes.Slice.withRow, Array.toList_modify]
  apply list_modify_obs_two groupObs (fun G => { G with rows := G.rows.push r })
    (fun G => { G with rows := G.rows.push r' }) ?_ (congrArg (fun x => x.2.2) hS) g
  intro G G' hG
  have hm := congrArg Prod.fst hG
  refine Prod.ext hm ?_
  simp only [groupObs, Array.toList_push, List.map_append, List.map_cons, List.map_nil]
  rw [show G.rows.toList.map rowObs = G'.rows.toList.map rowObs from congrArg Prod.snd hG, hr]

/-- The source's full guard is also sufficient for the switch insertion. -/
theorem addRowS_of_rowL {S : Statement} {g : Nat} {r : Row}
    (h : Ground.ok (Ground.rowL S g r) = true) :
    Tw.L9.addRowS S g r = .ok (OnBytes.Slice.withRow S g r) := by
  obtain ⟨G, hG, _⟩ := rowL_rows h
  simp only [Ground.ok, Ground.rowL, hG, Ground.has, Option.map_some,
    Option.getD_some, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  rcases h with ⟨_, hn, hk, ht, hu, hw, hf, hp⟩
  simp only [Tw.L9.addRowS, hG, hn, hk, ht, hu, hw, hf, hp,
    Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, OnBytes.Slice.withRow]

/-- Actual addRowS success transports the inserted row and all previously
stored forms. No pad-zero premise is required for agreement of the two guards. -/
theorem addRowS_view {S S' out : Statement} (hS : statementObs S = statementObs S')
    (g : Nat) {r r' : Row} (hr : rowObs r = rowObs r')
    (hs : RowShape S r) (hs' : RowShape S' r')
    (ho : OnBytes.Slice.ProxRun.OrderRow r) (ho' : OnBytes.Slice.ProxRun.OrderRow r')
    (h : Tw.L9.addRowS S g r = .ok out) :
    ∃ out', Tw.L9.addRowS S' g r' = .ok out' ∧ statementObs out = statementObs out' := by
  obtain ⟨hguard, rfl⟩ := switch_addRow_guard h
  have hm := frontStatement_congr hS
  have hrow : Ground.rowL S g r = Ground.rowL S' g r' := by
    rw [← rowL_frontStatement S, hm, rowL_frontStatement]
    exact rowL_view S' g hr ((rowShape_metadata hm r) ▸ hs) hs' ho ho'
  refine ⟨OnBytes.Slice.withRow S' g r', addRowS_of_rowL ?_, withRow_view hS g hr⟩
  rw [← hrow]
  exact hguard

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
