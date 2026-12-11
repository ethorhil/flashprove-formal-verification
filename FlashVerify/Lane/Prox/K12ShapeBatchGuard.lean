import FlashVerify.Lane.Prox.K12ShapeSafeStages

/-! Discharge initial batching's remaining nonkept and width premises
from actual public metadata guards. No resulting form-fit guard is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK
open H2K.FoldLaw (bind_ok got_ok)

theorem bat_inOrder {S S' : Statement} {g : Nat} {e : Fmt.Entry} {r : Fmt.RoundView}
    {row : GroupRow} {L : GroupLayout} (hi : InOrder S)
    (hb : First.Close.bat S g e r = .ok (row, L, S')) : InOrder S' := by
  unfold First.Close.bat at hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨pair, hbeg, hb⟩ := bind_ok hb
  rcases pair with ⟨input, d⟩
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  obtain ⟨_, _, hb⟩ := bind_ok hb
  cases hb
  exact beginRunP_keeps (got_ok hbeg) hi

theorem batJ_inOrder (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hi : InOrder t.st) (h : (batJ p cut).decide t rs gs = .ok t') : InOrder t'.st := by
  unfold batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨pair, hb, h⟩ := bind_ok h
    rcases pair with ⟨⟨row, L⟩, s⟩
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨rfl, _⟩ := back_ok h
    unfold H2K.batE at hb
    split at hb
    · obtain ⟨_, _, hb⟩ := bind_ok hb
      obtain ⟨value, hr, hb⟩ := bind_ok hb
      cases hb
      exact bat_inOrder hi (mapError_ok hr)
    · cases hb
  · cases h

/-- Indices outside the member list read false as well: the real layout
inherits the group's equally sized kept vector. This closes the default-
index gap between the noKept guard and the batch certificate's quantifier. -/
theorem noKept_all {t : T12} {row : GroupRow} {L : GroupLayout}
    (hi : InOrder t.st) (hp : t.pass = .claim row L)
    (hl : t.st.layout t.g = some L) (hn : noKept t = true) :
    ∀ i, L.kept.getD i false = false := by
  obtain ⟨_, hk⟩ := H2K.JointK.noKept_spec t row L hp hn
  cases hG : t.st.groups[t.g]? with
  | none => simp [Statement.layout, hG] at hl
  | some G =>
    have he : L = layoutOf t.st G :=
      Option.some.inj (hl.symm.trans (layout_eq t.st t.g G hG))
    have hm : L.kept.size = L.members.size := by
      rw [he]
      exact (hi.groups t.g G hG).marks
    intro i
    by_cases hlt : i < L.members.size
    · exact hk i hlt
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
      rfl

/-- The initial batching envelope for every stored list, with neither
width nor no-kept premises left at the call site. Incoming row provenance
is supplied once by BeginShapeCertificate; the current group's plain
metadata guard supplies the plan tie. -/
theorem guarded_bat_stored_safe (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (hi : InOrder t.st) (hs : BeginShapeCertificate (First.Close.onSt t.st))
    (h : (guardedProximityTestParts.bat p cut).decide t rs gs = .ok t')
    (inst : StoredInstance) (stage : Fmt.M1.Stage) (hm : stage ∈ storedStages inst)
    (hg : (guardedProximityTestParts.group t').any (firstFits stage) = true) :
    ∃ row L, t'.pass = .claim row L ∧ Safe (stage.k + ceilLog2 stage.C.l) row.c := by
  obtain ⟨hb, hn, _⟩ := H2K.JointK.batK_ok p cut t t' rs gs h
  have hi' := batJ_inOrder p cut t t' rs gs hi hb
  obtain ⟨row, L, hp, hl, hc⟩ := batJ_certificate p cut t t' rs gs hi hs hb
  have hf := hc (noKept_all hi' hp hl hn) (claim_stored_width_bound hp hl hg hm)
  rw [claim_stage_width hp hl hg] at hf
  exact ⟨row, L, hp, hf⟩

end FlashVerify.Lane.Prox.K12Shape
