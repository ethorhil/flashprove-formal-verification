import FlashVerify.Lane.Prox.K12ShapeRunBatch
import FlashVerify.Lane.Prox.K12ShapeRunCodes

/-! Complete numeric claim envelopes, including mask lengths and absence
of kept forms. The fold and BASE guards follow before testing them. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Slice VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

structure ClaimEnvelope (s : Fmt.M1.Stage) (row : GroupRow) : Prop where
  main : Safe (stageWidth s) row.c
  mask : row.d.size = 2 ^ (s.h + ceilLog2 s.Z.l)
  kept : row.kept = #[]

theorem claimEnvelope_fold_guard {p : P12} {S : Statement} {j : Nat}
    {s : Fmt.M1.Stage} {cu : Params.IoppStage} {row : GroupRow} (L : GroupLayout)
    (inst : StoredInstance) (hm : s ∈ storedStages inst) (hk : 1 ≤ s.k)
    (hidx : p.nums.stages[j]? = some s) (hcodes : codesFit p S = true)
    (hcu : stageAt p j s = some cu) (h : ClaimEnvelope s row)
    (S' : Statement) (he : S'.codes = S.codes) :
    Own.foldRowFits S' (ioppFoldShape cu L) row = true := by
  obtain ⟨hb, hz, hck, hch⟩ := codesFit_at hcodes hidx hcu
  have hp := (stored_stage_dimensions hm).2.2
  have hp' : s.Z.l = 2 ^ ceilLog2 s.Z.l := eq_of_powerOfTwo _ hp
  have hf : Own.formFits row.c (s.k + ceilLog2 s.C.l) = true := by
    have hh := safe_fit h.main
    simpa only [stageWidth, Nat.max_eq_right hk] using hh
  unfold Own.foldRowFits
  simp only [ioppFoldShape, he, hb, hz, hck, hch, h.kept]
  rw [← Array.all_toList]
  simp only [List.all_nil]
  simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  refine ⟨hf, ?_⟩
  rw [h.mask, Nat.pow_add, ← hp', Nat.mul_comm]

theorem claimEnvelope_base_guard {p : P12} {S : Statement} {j : Nat}
    {s : Fmt.M1.Stage} {cu : Params.IoppStage} {row : GroupRow}
    (hidx : p.nums.stages[j]? = some s) (hcodes : codesFit p S = true)
    (hcu : stageAt p j s = some cu) (hk : s.k = 0) (h : ClaimEnvelope s row) :
    (S.codes.base[cu.code]?).any (fun k =>
      Own.formFits (row.c.fixLow [zeroE]) (ceilLog2 k.ell)) = true := by
  have hb := codesFit_at hcodes hidx hcu
  have hn : Safe (1 + ceilLog2 s.C.l) row.c := by
    simpa only [stageWidth, hk, Nat.max_eq_left (Nat.zero_le 1)] using h.main
  have hf := base_guard_of_safe hn
  have hfit := hcodes
  obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.mp hcu
  cases he
  have hz : (p.nums.stages.zip p.idx)[j]? = some (s, i) :=
    List.getElem?_zip_eq_some.mpr ⟨hidx, hi⟩
  have hm := List.mem_of_getElem? hz
  have hc := List.all_eq_true.mp hfit (s, i) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [hc.1]
  exact hf

/-- The output code and no-kept fact come directly from foldOutput.
Validity of the output is derived from fixLow, not from foldRowFits. -/
theorem foldJ_result (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (row : GroupRow) (L : GroupLayout) (cu : Params.IoppStage)
    (hp : t.pass = .claim row L) (hc : stageAt p j cur = some cu)
    (h : (foldJ p j cur cut).decide t rs gs = .ok t') :
    ∃ old dest, t'.pass = .single old dest ∧ old.code = cu.code ∧
      (row.kept = #[] → old.kept = #[]) ∧
      (∀ n, Safe (cu.k + n) row.c → Safe n old.c) := by
  simp only [foldJ, hp, hc] at h
  cases hn : p.idx[j + 1]? with
  | none => rw [hn] at h; cases h
  | some nd =>
    rw [hn] at h
    obtain ⟨pair, hf, h⟩ := bind_ok h
    rcases pair with ⟨old, s⟩
    obtain ⟨next, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.foldE at hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨_, _, hf⟩ := bind_ok hf
    obtain ⟨pair, hfd, hf⟩ := bind_ok hf
    rcases pair with ⟨out, d⟩
    cases hf
    have hfd := mapError_ok hfd
    obtain ⟨fresh, eps, gamma, claim, hlen, hout⟩ := foldD_maker _ _ _ _ _ _ _ _ _ hfd
    refine ⟨out, next.1, rfl, ?_, ?_, ?_⟩
    · rw [hout]; rfl
    · intro hk
      rw [hout]
      simp only [foldOutput, hk, Array.map_empty]
    · intro n hs
      exact foldD_safe hs hfd

end FlashVerify.Lane.Prox.K12Shape
