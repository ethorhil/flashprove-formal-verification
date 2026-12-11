import FlashVerify.Lane.Prox.K12BatTransport
import FlashVerify.Lane.Prox.K12PendingLayout

/-! FRONT, BAT, BEHIND and BASE on one common live state relation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc
open FlashVerify.Contract FlashVerify.Compose

noncomputable section

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem named_ok {α : Type} {x : Option α} {a : α} {msg : String}
    (h : named msg x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

theorem behind_pending (p : K12.P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) {t u : K12.T12} (hi : StateRows t)
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (K12.behindJ p j next cut).decide t rs gs = .ok u) : PendingLayout u := by
  unfold K12.behindJ at h
  dsimp only at h
  split at h
  · rename_i out theta dest hp
    obtain ⟨z, hz, hback⟩ := bind_ok h
    have hcs := named_ok hz
    obtain ⟨input, d', hb, _, hL, hps⟩ := csBehind_inv _ out theta dest hcs
    obtain ⟨_, G, hG, hLayout, _⟩ := beginRun_rows hi hb
    obtain ⟨hst, hpass⟩ := back_fields hback
    simp only [PendingLayout, hpass]
    refine ⟨dest, ?_⟩
    rw [hst, hps, ← hL]
    exact hLayout
  · cases h

theorem batJ_pending (p : K12.P12) (cut : List Fmt.DeclaredRound)
    {t u : K12.T12} (hi : StateRows t)
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (K12.batJ p cut).decide t rs gs = .ok u) : PendingLayout u := by
  unfold K12.batJ at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨e, r, b, hrow, hL, hst⟩ := batE_checkpoint hx
    obtain ⟨_, G, hG, hLayout, _⟩ := beginRun_rows hi b.begin_eq
    obtain ⟨huSt, huPass⟩ := back_fields h
    simp only [PendingLayout, huPass]
    refine ⟨t.g, ?_⟩
    rw [huSt, hst, hL]
    exact hLayout
  · cases h

theorem guardedBat_pending (p : K12.P12) (cut : List Fmt.DeclaredRound)
    {t u : K12.T12} (hi : StateRows t)
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (K12.guardedProximityTestParts.bat p cut).decide t rs gs = .ok u) :
    PendingLayout u := by
  unfold K12.guardedProximityTestParts K12.ranged at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨v, hv, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact batJ_pending p cut hi hv

/-- Strengthening by a separately proved concrete pending-layout invariant.
No preservation premise is stored inside LiveRel or PlanBounds. -/
theorem partTransport_live (ft : Nat) (plan : List Fmt.M1.Stage)
    (b : Block K12.T12 Unit) (h : Composition.PartTransport ft (PlanRel plan SEquiv) b)
    (pending : ∀ t rs gs out, StateRows t → PendingLayout t →
      b.decide t rs gs = .ok out → PendingLayout out) :
    Composition.PartTransport ft (LiveRel plan) b := by
  intro w t t' out hr hs
  obtain ⟨out', hs', hout⟩ := h w t t' out hr.1 hs
  have hd := (Block.step_ok.mp (blockStep_eq_some.mp hs)).2.2.1
  have hd' := (Block.step_ok.mp (blockStep_eq_some.mp hs')).2.2.1
  exact ⟨out', hs', hout,
    pending t _ _ out hr.1.2.1.2.1 hr.2.1 hd,
    pending t' _ _ out' hr.1.2.1.2.2 hr.2.2 hd'⟩

namespace Live

theorem front_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (laid : K12.Laid) (name : String) (place : Place) :
    Composition.PartTransport ft (LiveRel plan)
      ((K12.guardedProximityTestParts.front p).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_live ft plan _ (Normalized.front_view ft plan p laid name place)
  intro t rs gs out hi hp hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  rw [front_decide_checks] at hd
  cases hh : frontChecks p t with
  | error e => simp only [hh, Except.map] at hd; cases hd
  | ok u =>
    simp only [hh, Except.map, Except.ok.injEq] at hd
    subst out
    exact hp

theorem bat_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (cut : List Fmt.DeclaredRound) (laid : K12.Laid) (name : String) (place : Place) :
    Composition.PartTransport ft (LiveRel plan)
      ((K12.guardedProximityTestParts.bat p cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_live ft plan _ (Normalized.bat_view ft plan p cut laid name place)
  intro t rs gs out hi hp hd
  exact guardedBat_pending p cut hi hd

theorem behind_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (next : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (LiveRel plan)
      ((K12.guardedProximityTestParts.batBehind p j next cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_live ft plan _
    (Normalized.behind_view ft plan p j next cut laid name place)
  intro t rs gs out hi hp hd
  exact behind_pending p j next cut hi hd

theorem base_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (LiveRel plan)
      ((K12.guardedProximityTestParts.base p j cur cut).at name place laid :
        Block K12.T12 Unit) := base_live_view ft plan p j cur cut laid name place

end Live
end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
