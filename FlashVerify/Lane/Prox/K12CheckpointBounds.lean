import FlashVerify.Lane.Prox.K12PlanBounds
import FlashVerify.Lane.Prox.K12Kind

/-! Attach the stage-list certificate to actual code/layout lookups. The only
remaining layout inputs are public row-bit comparisons; no form is inspected. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes OnBytes.Means VerifiableInference.Desc

theorem instance_planBounds (i : K12Kind.Instance) : PlanBounds (K12Kind.stages i) := by
  cases i
  · exact proof_1_2_planBounds
  · exact proof_2_9_planBounds
  · exact proof_2_10_planBounds
  · exact proof_3_2_planBounds
  · exact key_1_5_planBounds
  · exact key_2_9_planBounds
  · exact key_2_10_planBounds
  · exact key_3_2_planBounds
  · exact link_7_planBounds

/-- The actual guarded BAT's codesFit test, projected at a plan entry. -/
theorem codesFit_at {p : K12.P12} {S : Statement}
    (h : K12.codesFit p S = true) {s : Fmt.M1.Stage} {i : Nat × Nat}
    (hi : (s, i) ∈ p.nums.stages.zip p.idx) :
    S.codes.base[i.1]? = some { logN := s.C.a, ell := s.C.l, r := s.C.r } ∧
      S.codes.mask[i.2]? = some { logN := s.Z.a, ell := s.Z.l, r := s.Z.r } := by
  have hh := List.all_eq_true.mp h (s, i) hi
  simpa only [Bool.and_eq_true, beq_iff_eq] using hh

/-- Attach a plan stage to the real layout returned by Statement.layout.
The row-bit comparisons are public metadata obligations, isolated here rather
than replaced by an assumed output envelope or a transport proposition. -/
theorem layout_checkpoint_bounds {p : K12.P12} {S : Statement}
    (hp : PlanBounds p.nums.stages) (hc : K12.codesFit p S = true)
    {s : Fmt.M1.Stage} {i : Nat × Nat} (hi : (s, i) ∈ p.nums.stages.zip p.idx)
    {g : Nat} {G : Group} {L : GroupLayout}
    (hG : S.groups[g]? = some G) (hL : S.layout g = some L)
    (hcode : G.code = i.1) (hmask : G.maskCode = i.2)
    (hk : L.k ≤ stageRowBits s) (hh : L.h ≤ s.h) :
    L.logEll = ceilLog2 s.C.l ∧ L.logEllZk = ceilLog2 s.Z.l ∧
      L.k + L.logEll ≤ 63 ∧ L.h + L.logEllZk ≤ 63 := by
  have hb := planBounds_stage hp (List.of_mem_zip hi).1
  have hcodes := codesFit_at hc hi
  have he : L = layoutOf S G := by
    exact Option.some.inj (hL.symm.trans (layout_eq S g G hG))
  have hlog : L.logEll = ceilLog2 s.C.l := by
    rw [he]
    change (S.codes.base.getD G.code default).logEll = _
    rw [hcode]
    have hget : S.codes.base.getD i.1 default =
        { logN := s.C.a, ell := s.C.l, r := s.C.r } := by
      simpa only [Array.getD_eq_getD_getElem?, hcodes.1, Option.getD_some]
    rw [hget]
    rfl
  have hz : L.logEllZk = ceilLog2 s.Z.l := by
    rw [he]
    change (S.codes.mask.getD G.maskCode default).logEll = _
    rw [hmask]
    have hget : S.codes.mask.getD i.2 default =
        { logN := s.Z.a, ell := s.Z.l, r := s.Z.r } := by
      simpa only [Array.getD_eq_getD_getElem?, hcodes.2, Option.getD_some]
    rw [hget]
    rfl
  exact ⟨hlog, hz, by omega, by omega⟩

end FlashVerify.Lane.Prox.K12CoeffIndep
