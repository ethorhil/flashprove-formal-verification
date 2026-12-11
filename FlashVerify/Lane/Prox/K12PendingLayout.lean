import FlashVerify.Lane.Prox.K12NormalizedBase
import FlashVerify.Lane.Prox.K12LiveBounds

/-! The pending claim is bound to the actual group layout. This is public
metadata, independent of the representation of any stored form. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

def PendingLayout (t : K12.T12) : Prop :=
  match t.pass with
  | .claim _ L => ∃ g, t.st.layout g = some L
  | _ => True

def LiveRel (plan : List Fmt.M1.Stage) (t t' : K12.T12) : Prop :=
  PlanRel plan SEquiv t t' ∧ PendingLayout t ∧ PendingLayout t'

theorem liveRel_symm (plan : List Fmt.M1.Stage) : Symmetric (LiveRel plan) :=
  fun _ _ h => ⟨planRel_symm plan h.1, h.2.2, h.2.1⟩

theorem planRel_trans (plan : List Fmt.M1.Stage) : Transitive (PlanRel plan SEquiv) := by
  intro a b c h h'
  exact ⟨h.1, ⟨⟨sequiv_equivalence.trans h.2.1.1.1 h'.2.1.1.1,
    h.2.1.1.2.1, h'.2.1.1.2.2⟩, h.2.1.2.1, h'.2.1.2.2⟩,
    h.2.2.1, h'.2.2.2⟩

theorem liveRel_trans (plan : List Fmt.M1.Stage) : Transitive (LiveRel plan) :=
  fun _ _ _ h h' => ⟨planRel_trans plan h.1 h'.1, h.2.1, h'.2.2⟩

theorem liveRel_refl {plan : List Fmt.M1.Stage} {t : K12.T12}
    (hp : PlanBounds plan) (hs : StateShape t) (ho : StateOrder t)
    (hr : StateRows t) (hb : StateBounds t) (hl : PendingLayout t) : LiveRel plan t t :=
  ⟨planRel_refl hp SEquiv sequiv_equivalence.refl hs ho hr hb, hl, hl⟩

theorem lastMember_mem {L : GroupLayout} {m : Nat} (h : K12.lastMember L = some m) :
    m ∈ L.members.toList := by
  unfold K12.lastMember at h
  split at h
  · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)
  · cases h

/-- BASE's own successful pair guard, together with the actual pending group
layout, supplies the stage-width attachment. No form-fit conclusion is assumed. -/
theorem base_width_of_pending {t : K12.T12} (hi : StateRows t)
    (hl : PendingLayout t) {r : GroupRow} {L : GroupLayout}
    (hp : t.pass = .claim r L) {m star : Nat} (hm : K12.lastMember L = some m)
    {P : Prox.BasePar} {c : Params.IoppStage} {code : Code}
    (hc : t.st.codes.base[c.code]? = some code)
    (hpair : K12.lastPairOk P t.st c m star = true) :
    L.logEll = ceilLog2 code.ell := by
  simp only [PendingLayout, hp] at hl
  obtain ⟨g, hl⟩ := hl
  cases hG : t.st.groups[g]? with
  | none =>
    rw [← Own.layoutMade_eq, Own.layoutMade, hG] at hl
    cases hl
  | some G =>
    have hL : L = layoutOf t.st G := Option.some.inj (hl.symm.trans (layout_eq _ _ _ hG))
    have hmem : m ∈ G.members.toList := by
      have hmem := lastMember_mem hm
      simpa only [hL, layoutOf] using hmem
    unfold K12.lastPairOk at hpair
    rw [hc] at hpair
    cases hz : t.st.codes.mask[c.maskCode]? <;>
      cases hx : t.st.oracles[m]? <;> cases hy : t.st.oracles[star]? <;>
      simp only [hz, hx, hy] at hpair
    all_goals try contradiction
    rename_i z x y
    simp only [Bool.and_eq_true] at hpair
    have hxrow := hpair.1.1.1.1.1.2
    simp only [K12.oneRowEach, Bool.and_eq_true, beq_iff_eq] at hxrow
    have hmain : x.shape.mainRows = 1 := hxrow.1.1.1.1
    have hcode : x.shape.code = c.code := hxrow.1.1.2
    have hhas : t.st.has m .main = true := by
      simp only [Statement.has, hx, OracleShape.rows, hmain]
      decide
    have hplace := placeBits_main (hi.groups _ _ hG) hmem hhas
    have he : t.st.placeBits m .main = ceilLog2 code.ell := by
      simp only [Statement.placeBits, hx, OracleShape.rows, hmain, hcode,
        Array.getD_eq_getD_getElem?, hc, Option.getD_some]
      rfl
    rw [← hL, he] at hplace
    exact hplace.symm

theorem baseWidth_of_one {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage}
    {t : K12.T12} {r : GroupRow} {L : GroupLayout} {c : Params.IoppStage} {code : Code}
    (hp : t.pass = .claim r L) (hc : K12.stageAt p j cur = some c)
    (hcode : t.st.codes.base[c.code]? = some code)
    (hw : L.logEll = ceilLog2 code.ell) : BaseWidth p j cur t := by
  intro r' L' c' code' hp' hc' hcode'
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ := K12.Passing.claim.inj hp'
  have he : c = c' := Option.some.inj (hc.symm.trans hc')
  subst c'
  have he : code = code' := Option.some.inj (hcode.symm.trans hcode')
  subst code'
  exact hw

theorem baseReady_widths {plan : List Fmt.M1.Stage} {p : K12.P12} {j : Nat}
    {cur : Fmt.M1.Stage} {cut : List Fmt.DeclaredRound} {t t' : K12.T12}
    (h : LiveRel plan t t') {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (b : BaseReady p j cur cut t rs gs) :
    BaseWidth p j cur t ∧ BaseWidth p j cur t' := by
  obtain ⟨r', hp', _⟩ := passObs_claim h.1.2.1.1.1 b.pass_eq
  obtain ⟨code, hcode, _⟩ := (Option.any_eq_true _ _).mp b.fit
  have hw := base_width_of_pending h.1.2.1.2.1 h.2.1 b.pass_eq b.member hcode b.pair
  have hcodes : t.st.codes = t'.st.codes := congrArg Prod.fst h.1.2.1.1.1.2.1
  exact ⟨baseWidth_of_one b.pass_eq b.stage_eq hcode hw,
    baseWidth_of_one hp' b.stage_eq (hcodes ▸ hcode) hw⟩

/-- Every actual batch output carries a layout that exists in the statement
left by beginRun. The claim's Form and all challenges are irrelevant here. -/
theorem batch_live_pending {plan : List Fmt.M1.Stage}
    {E : K12.T12 → K12.T12 → Prop} {t t' : K12.T12} (h : PlanRel plan E t t')
    {d d' : _root_.Desc.Plain.DState Unit} (hst : d.st = t.st)
    {g : Nat} {input : RunInput} (hb : Ground.beginRunP d g = some (input, d'))
    (row : GroupRow) :
    PendingLayout { t with st := d'.st, pass := .claim row input.layout } := by
  obtain ⟨_, G, hG, hL, _⟩ := beginRun_rows (hst ▸ h.2.1.2.1) hb
  exact ⟨g, hL⟩

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

open FlashVerify.Contract FlashVerify.Compose

/-- Full normalized BASE transport from actual pending-layout validity.
The temporary BaseWidth premise is discharged by successful BASE metadata. -/
theorem base_live_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (LiveRel plan)
      ((K12.guardedProximityTestParts.base p j cur cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.ranged cut (K12.baseJ5 p j cur cut)).decide t rs gs = .ok out at hd
  change ∃ out', (K12.ranged cut (K12.baseJ5 p j cur cut)).decide t' rs gs = .ok out' ∧ _
  unfold K12.ranged at hd ⊢
  dsimp only at hd ⊢
  obtain ⟨u, hu, hd⟩ := bind_ok hd
  obtain ⟨b, rfl⟩ := baseReady_of_success p j cur cut t out rs gs hd
  obtain ⟨hw, hw'⟩ := baseReady_widths hr b
  obtain ⟨b', hs, ha⟩ := baseReady_view b hr.1.2.1 hw hw'
  refine ⟨baseDone t' b.star b.a, ?_, baseDone_planRel hr.1 b.star b.a, trivial, trivial⟩
  rw [hu]
  simpa only [bind, Except.bind, hs, ha] using b'.success

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
