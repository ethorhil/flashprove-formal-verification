import FlashVerify.Lane.Prox.K12ShapeSwitchSafe

/-! Reduce the lift envelope's inequalities to the switch's existing
public target check. This check reads no form coefficients or tensor count. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc

theorem switchTarget_lift_bounds {S : Statement} {old : SingleRows} {T : SwitchTarget}
    (h : switchTargetCheck S old T = true) :
    (S.codes.base.getD old.code default).ell =
        2 ^ (S.codes.base.getD old.code default).logEll ∧
    T.main.bits ≤ (S.codes.base.getD old.code default).logEll ∧
    (S.codes.base.getD old.code default).logEll +
        (switchRowBits T .main - T.main.bits) ≤
      switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll := by
  have hh := h
  simp only [switchTargetCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  obtain ⟨h17, _⟩ := hh
  obtain ⟨h16, _⟩ := h17
  obtain ⟨h15, _⟩ := h16
  obtain ⟨h14, hroom⟩ := h15
  obtain ⟨h13, hsmall⟩ := h14
  obtain ⟨h12, hrest⟩ := h13
  obtain ⟨h11, _⟩ := h12
  obtain ⟨h10, _⟩ := h11
  obtain ⟨_, hp⟩ := h10
  have hrows : 2 ^ T.main.bits ≤ T.shape.mainRows := by
    cases ht : T.rest.part <;> simp only [ht, Bool.and_eq_true, beq_iff_eq] at hrest <;> omega
  have he := eq_of_powerOfTwo _ hp
  have hpow : 2 ^ (S.codes.base.getD old.code default).logEll =
      (S.codes.base.getD old.code default).ell := he.symm
  have hbits : T.main.bits ≤ (S.codes.base.getD old.code default).logEll :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp (by rw [hpow]; exact hsmall)
  have hr : T.main.bits ≤ switchRowBits T .main := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    exact hrows.trans (le_two_pow_ceilLog2 T.shape.mainRows)
  have hn : (S.codes.base.getD old.code default).logEll ≤
      (S.codes.base.getD T.shape.code default).logEll + T.main.bits := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    rw [hpow, Nat.pow_add]
    exact hroom.trans (Nat.mul_le_mul_right _
      (le_two_pow_ceilLog2 (S.codes.base.getD T.shape.code default).ell))
  exact ⟨he, hbits, by omega⟩

/-- Only membership, the new table's metadata, and its public width bound
remain. Cut, room and old-code power-of-two follow from targetCheck itself. -/
theorem switchRows_g28_of_target (S : Statement) (G : Group) (old : SingleRows)
    (T : SwitchTarget) (g : Nat) (pos : Positions) (y : Array E) (rows : List Row)
    (ht : switchTargetCheck S old T = true)
    (hc : Safe (S.codes.base.getD old.code default).logEll old.c)
    (hk : old.kept = #[])
    (hplace : Own.placeFits S G g .main (S.tableBits g .main) 0 = true)
    (htable : S.tableBits g .main =
      switchRowBits T .main + (S.codes.base.getD T.shape.code default).logEll)
    (hbound : switchRowBits T .main +
      (S.codes.base.getD T.shape.code default).logEll ≤ 63)
    (hr : Own.swRows S old T g #[] pos y = some rows) :
    ∀ r ∈ rows, g28 S G r = true := by
  obtain ⟨hp, hcut, hroom⟩ := switchTarget_lift_bounds ht
  have hm : old.masks = 2 := by
    have h := ht
    simp only [switchTargetCheck, Bool.and_eq_true, beq_iff_eq] at h
    repeat' rcases h with ⟨h, _⟩
    exact h
  exact switchRows_g28_of_dimensions S G old T g pos y rows
    ⟨hplace, htable, hcut, hroom, hbound, hp⟩ hc hk hm hr

end FlashVerify.Lane.Prox.K12Shape
