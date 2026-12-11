import FlashVerify.Lane.Prox.K12ShapeSafeStages

/-! The public code table fixes stage widths. No form or transcript is
read by these bounds. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12

theorem codesFit_at {p : P12} {S : Statement} {j : Nat}
    {cur : Fmt.M1.Stage} {cu : Params.IoppStage}
    (hf : codesFit p S = true) (hs : p.nums.stages[j]? = some cur)
    (hc : stageAt p j cur = some cu) :
    S.codes.base.getD cu.code default = ⟨cur.C.a, cur.C.l, cur.C.r⟩ ∧
    S.codes.mask.getD cu.maskCode default = ⟨cur.Z.a, cur.Z.l, cur.Z.r⟩ ∧
    cu.k = cur.k ∧ cu.h = cur.h := by
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp hc
  cases he
  have hz : (p.nums.stages.zip p.idx)[j]? = some (cur, i) :=
    List.getElem?_zip_eq_some.mpr ⟨hs, hi⟩
  have hm := List.mem_of_getElem? hz
  have h := List.all_eq_true.mp hf (cur, i) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [Array.getD_eq_getD_getElem?, h.1]; rfl
  · rw [Array.getD_eq_getD_getElem?, h.2]; rfl

theorem all_stored_stage_dimensions (inst : StoredInstance) :
    ((storedStages inst).all fun s => decide (s.h ≤ s.k) &&
      (powerOfTwo s.C.l && powerOfTwo s.Z.l)) = true := by
  cases inst <;> decide +kernel

theorem stored_stage_dimensions {inst : StoredInstance} {s : Fmt.M1.Stage}
    (hm : s ∈ storedStages inst) :
    s.h ≤ s.k ∧ powerOfTwo s.C.l = true ∧ powerOfTwo s.Z.l = true := by
  have h := List.all_eq_true.mp (all_stored_stage_dimensions inst) s hm
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

def scheduleOk : List Fmt.M1.Stage → Bool
  | [] => false
  | [s] => s.k == 0
  | s :: n :: rest => decide (1 ≤ s.k) && scheduleOk (n :: rest)

theorem stored_schedule (inst : StoredInstance) : scheduleOk (storedStages inst) = true := by
  cases inst <;> decide +kernel

end FlashVerify.Lane.Prox.K12Shape
