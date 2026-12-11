import FlashVerify.Lane.Prox.K12ShapeSwitchDimensions
import Johnson.Desc.K12.Law.SwClaim

/-! Attach the independent G28 maker proof to an actual switch record.
Membership and table dimensions are derived from the SEND/join stores.
No RowChecked or row-insertion guard is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc

theorem switchDid_g28 {ft : Nat} {cols : List Tw.L9.Col} {old : SingleRows}
    {T : SwitchTarget} {gp : Nat} {others : Array OracleNotice} {S S' : Statement}
    {B B' : TreeBook} {roots : Nat} {out : Switched} {row : GroupRow}
    {L : GroupLayout} {theta : E} {D : H2K.Sw.Taken}
    (h : H2K.Sw.Did ft cols old T gp others S B roots S' B' out row L theta D)
    (hempty : D.G.members = #[]) (hpos : 0 < T.shape.mainRows)
    (hc : Safe (S.codes.base.getD old.code default).logEll old.c)
    (hk : old.kept = #[])
    (hbound : switchRowBits T .main +
      (S.codes.base.getD T.shape.code default).logEll ≤ 63) :
    ∃ G, (D.stJ T gp others S).groups[gp]? = some G ∧
      ∀ r ∈ D.rows, g28 (D.stJ T gp others S) G r = true := by
  let G : Group := { D.G with
    members := D.G.members.insertIdxIfInBounds
      (D.G.members.filter (· < S.oracles.size)).size S.oracles.size
    kept := D.G.kept.insertIdxIfInBounds
      (D.G.members.filter (· < S.oracles.size)).size false }
  have hg : (D.stJ T gp others S).groups[gp]? = some G :=
    joined_group _ gp S.oracles.size false D.G h.group
  obtain ⟨hcodes, hshape⟩ := D.stJ_shape T gp others S
  obtain ⟨x, hx, hxs⟩ := Option.map_eq_some_iff.mp hshape
  have htable : (D.stJ T gp others S).tableBits S.oracles.size .main =
      switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll := by
    simp only [Statement.tableBits, Statement.rowBits, Statement.placeBits, hx, hxs,
      OracleShape.rows, Nat.ne_of_gt hpos, beq_iff_eq, if_false, hcodes, switchRowBits]
  have hplace : Own.placeFits (D.stJ T gp others S) G S.oracles.size .main
      ((D.stJ T gp others S).tableBits S.oracles.size .main) 0 = true := by
    have hm : G.members = #[S.oracles.size] := by
      change D.G.members.insertIdxIfInBounds _ _ = _
      rw [hempty]
      simp [Array.insertIdxIfInBounds]
    simp [Own.placeFits, Own.tableThere, hm, hx, hxs, OracleShape.rows, hpos]
  obtain ⟨hp, hcut, hroom⟩ := switchTarget_lift_bounds h.check
  have hm : old.masks = 2 := by
    have hh := h.check
    simp only [switchTargetCheck, Bool.and_eq_true, beq_iff_eq] at hh
    repeat' rcases hh with ⟨hh, _⟩
    exact hh
  refine ⟨G, hg, ?_⟩
  apply switchRows_g28_of_dimensions _ G old T S.oracles.size out.positions D.y D.rows
    ⟨hplace, ?_, ?_, ?_, ?_, ?_⟩ _ hk hm h.rows
  · simpa only [hcodes] using htable
  · simpa only [hcodes] using hcut
  · simpa only [hcodes] using hroom
  · simpa only [hcodes] using hbound
  · simpa only [hcodes] using hp
  · simpa only [hcodes] using hc

end FlashVerify.Lane.Prox.K12Shape
