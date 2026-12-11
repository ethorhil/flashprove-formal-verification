import FlashVerify.Lane.Prox.K12ShapeRunFold
import FlashVerify.Lane.Prox.K12ShapeCalls

/-! The actual guarded initial batch supplies its complete envelope.
Only the incoming producer invariant and public stored-list identity remain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

theorem bat_mask_size {S S' : Statement} {g : Nat} {e : Fmt.Entry} {r : Fmt.RoundView}
    {row : GroupRow} {L : GroupLayout}
    (h : First.Close.bat S g e r = .ok (row, L, S')) :
    row.d.size = 2 ^ (L.h + L.logEllZk) := by
  unfold First.Close.bat at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨pair, _, h⟩ := bind_ok h
  rcases pair with ⟨input, d⟩
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hbatch, h⟩ := bind_ok h
  cases h
  exact batch_mask_size (got_ok hbatch)

theorem batJ_mask_codes (p : P12) (cut : List Fmt.DeclaredRound) (t t' : T12)
    (rs : List Fmt.RoundView) (gs : Gs)
    (h : (batJ p cut).decide t rs gs = .ok t') :
    codesFit p t.st = true ∧ ∃ row L, t'.pass = .claim row L ∧
      row.d.size = 2 ^ (L.h + L.logEllZk) := by
  unfold batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, hcodes, h⟩ := bind_ok h
    obtain ⟨pair, hb, h⟩ := bind_ok h
    rcases pair with ⟨⟨row, L⟩, s⟩
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    refine ⟨H2K.FoldLaw.need_ok hcodes, row, L, rfl, ?_⟩
    unfold H2K.batE at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok hb
      obtain ⟨value, hr, hb⟩ := bind_ok hb
      cases hb
      exact bat_mask_size (mapError_ok hr)
    · cases hb
  · cases h

theorem claim_stage_mask_layout {t : T12} {row : GroupRow} {L : GroupLayout}
    {stage : Fmt.M1.Stage} (hp : t.pass = .claim row L)
    (hl : t.st.layout t.g = some L)
    (hg : (guardedProximityTestParts.group t).any (firstFits stage) = true) :
    L.h = stage.h ∧ L.logEllZk = ceilLog2 stage.Z.l := by
  change (match t.pass, t.st.groups[t.g]? with
    | .claim _ L, some G =>
      match t.st.codes.base[G.code]?, t.st.codes.mask[G.maskCode]? with
      | some c, some z => some ((⟨c.logN, c.ell, c.r⟩ : Fmt.M1.Code),
          (⟨z.logN, z.ell, z.r⟩ : Fmt.M1.Code), L.k, L.h)
      | _, _ => none
    | _, _ => none).any (firstFits stage) = true at hg
  rw [hp] at hg
  cases hG : t.st.groups[t.g]? with
  | none => rw [hG] at hg; cases hg
  | some G =>
    rw [hG] at hg
    dsimp only at hg
    cases hc : t.st.codes.base[G.code]? with
    | none => rw [hc] at hg; cases hg
    | some c =>
      rw [hc] at hg
      cases hz : t.st.codes.mask[G.maskCode]? with
      | none => rw [hz] at hg; cases hg
      | some z =>
        rw [hz] at hg
        have hlog : L.logEllZk = z.logEll := by
          have he := hl
          unfold Statement.layout at he
          rw [hG] at he
          have he := Option.some.inj he
          rw [← he]
          change (t.st.codes.mask.getD G.maskCode default).logEll = z.logEll
          rw [Array.getD_eq_getD_getElem?, hz]
          rfl
        simp only [Option.any_some, firstFits, Bool.and_eq_true, beq_iff_eq] at hg
        have hell : z.ell = stage.Z.l := congrArg (fun v : Fmt.M1.Code => v.l) hg.1.1.2
        exact ⟨hg.2, hlog.trans (congrArg ceilLog2 hell)⟩

theorem guarded_bat_envelope (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hs : SourceValid t.st)
    (h : (guardedProximityTestParts.bat p cut).decide t rs gs = .ok t')
    (inst : StoredInstance) (stage : Fmt.M1.Stage) (hm : stage ∈ storedStages inst)
    (hk : 1 ≤ stage.k)
    (hg : (guardedProximityTestParts.group t').any (firstFits stage) = true) :
    codesFit p t.st = true ∧ ∃ row L, t'.pass = .claim row L ∧ ClaimEnvelope stage row := by
  obtain ⟨hb, hn, _⟩ := batK_ok p cut t t' rs gs h
  obtain ⟨hcodes, row, L, hp, hmask⟩ := batJ_mask_codes p cut t t' rs gs hb
  obtain ⟨r, Ly, hp', hl, hsafe⟩ :=
    batJ_certificate p cut t t' rs gs hs.1 (begin_certificate hs) hb
  obtain ⟨er, eL⟩ := Passing.claim.inj (hp'.symm.trans hp)
  subst r
  subst Ly
  have hi := batJ_inOrder p cut t t' rs gs hs.1 hb
  have hmainsafe := hsafe (noKept_all hi hp hl hn) (claim_stored_width_bound hp hl hg hm)
  rw [claim_stage_width hp hl hg] at hmainsafe
  obtain ⟨hh, hz⟩ := claim_stage_mask_layout hp hl hg
  have hrow : row.kept = #[] := by
    have hnk := hn
    simp only [noKept, hp, Bool.and_eq_true] at hnk
    exact Array.isEmpty_iff.mp hnk.1
  refine ⟨hcodes, row, L, hp, ?_⟩
  refine ⟨?_, ?_, hrow⟩
  · simpa only [stageWidth, Nat.max_eq_right hk] using hmainsafe
  · rwa [hh, hz] at hmask

end FlashVerify.Lane.Prox.K12Shape
