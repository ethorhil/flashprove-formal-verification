import FlashVerify.Lane.Prox.K12ShapeRunInitial
import FlashVerify.Lane.Prox.K12ShapeRunTrace

/-! Whole guarded K12 envelope certificates, uniformly over the nine
stored stage lists. The sole entry premise concerns producer stores. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK

theorem stored_first_positive (inst : StoredInstance) :
    1 ≤ ((storedStages inst).headD default).k := by
  cases inst <;> decide +kernel

/-- Complete actual-stage certificate: the initial producer stores are
read once, and the theorem supplies every fold, ordered G28 list and BASE
form check, including the terminal theta batch. No tensor counts occur. -/
theorem guarded_envelope_trace (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (inst : StoredInstance) (hstored : p.nums.stages = storedStages inst)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hs : SourceValid t.st) (hl : t.st.codes.lengthsOk = true)
    (h : (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t') :
    ∃ first rest t1 row L, p.nums.stages = first :: rest ∧
      t1.pass = .claim row L ∧ ClaimEnvelope first row ∧
      EnvelopeTrace p rest 0 first t1 t' := by
  obtain ⟨first, rest, ds, tF, t1, hstages, _, hfront, hbat, hg, hst⟩ :=
    k12_ok guardedProximityTestParts p t t' rs gs h
  have ht : tF = t := by
    have hf := (like_P5 p).front _ _ hfront
    unfold frontJ at hf
    dsimp only at hf
    split at hf
    · obtain ⟨_, _, hf⟩ := H2K.FoldLaw.bind_ok hf
      cases hf
      rfl
    · cases hf
  subst ht
  have hm : first ∈ storedStages inst := by rw [← hstored, hstages]; exact List.mem_cons_self
  have hk : 1 ≤ first.k := by
    have hh := stored_first_positive inst
    rwa [← hstored, hstages, List.headD_cons] at hh
  obtain ⟨hcodes, row, L, hp, env⟩ := guarded_bat_envelope p _ tF t1 _ _ hs
    hbat inst first hm hk hg
  have hb := (like_P5 p).bat _ _ _ _ _ hbat
  have hc := batJ_calls (ft := p.nums.firstTree) p _ tF t1 _ _ hb [] []
  have hs1 := calls_sourceValid hc hl hs
  have hc1 : t1.st.codes = tF.st.codes := trace_codes hc
  have hl1 : t1.st.codes.lengthsOk = true := by rw [hc1]; exact hl
  have hf1 : codesFit p t1.st = true := by unfold codesFit; rw [hc1]; exact hcodes
  have hsch : scheduleOk (first :: rest) = true := by
    rw [← hstages, hstored]
    exact stored_schedule inst
  exact ⟨first, rest, t1, row, L, hstages, hp, env,
    stages_envelope_trace p he ha inst hstored rest 0 first _ t1 t' _ _ row L
      (by simpa using hstages) hsch hp env hs1 hl1 hf1 hst⟩

end FlashVerify.Lane.Prox.K12Shape
