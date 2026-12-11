import FlashVerify.Lane.Prox.K12NormalizedView

/-! Guarded BASE with omission-tolerant stored forms. The checkpoint attachment
identifies the pending layout width with the stage code that BASE actually reads.
It is public metadata, and is vacuous after BASE clears the pending claim. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

/-- The live BASE checkpoint: no coefficient or verdict is stored here. -/
def BaseWidth (p : K12.P12) (j : Nat) (cur : Fmt.M1.Stage) (t : K12.T12) : Prop :=
  ∀ r L c code, t.pass = .claim r L → K12.stageAt p j cur = some c →
    t.st.codes.base[c.code]? = some code → L.logEll = ceilLog2 code.ell

def BaseRel (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) (t t' : K12.T12) : Prop :=
  PlanRel plan SEquiv t t' ∧ BaseWidth p j cur t ∧ BaseWidth p j cur t'

theorem baseRel_symm (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) : Symmetric (BaseRel plan p j cur) :=
  fun _ _ h => ⟨planRel_symm plan h.1, h.2.2, h.2.1⟩

theorem passObs_claim {t t' : K12.T12} (h : SEquiv t t')
    {r : GroupRow} {L : GroupLayout} (hp : t.pass = .claim r L) :
    ∃ r', t'.pass = .claim r' L ∧ claimObs r = claimObs r' := by
  have hh := h.2.2
  rw [hp] at hh
  cases hp' : t'.pass <;> simp only [hp', passObs] at hh
  case nothing => cases hh
  case single => cases hh
  case switched => cases hh
  case claim r' L' =>
    obtain ⟨he, hL⟩ := PassObs.claim.inj hh
    subst L'
    exact ⟨r', rfl, he⟩

theorem maskSpent_obs {S S' : Statement} (h : statementObs S = statementObs S') (o : Nat) :
    statementObs (maskSpent S o) = statementObs (maskSpent S' o) := by
  have hc := congrArg Prod.fst h
  have ho := congrArg (fun x => x.2.1) h
  have hg := congrArg (fun x => x.2.2) h
  have hm := list_modify_obs oracleObs (fun x => { x with spentAsMask := true })
    (fun x y he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      exact Prod.ext (congrArg (fun z => { z with spentAsMask := true }) h1) h2) ho o
  exact Prod.ext hc (Prod.ext
    (by simpa only [maskSpent, statementObs, Array.toList_modify] using hm) hg)

theorem baseDone_view {t t' : K12.T12} (h : SEquiv t t') (star a : Nat) :
    SEquiv (baseDone t star a) (baseDone t' star a) := by
  have hb := congrArg K12.T12.book h.1
  have hg := congrArg K12.T12.g h.1
  have hr := congrArg K12.T12.roots h.1
  dsimp only at hb hg hr
  refine ⟨?_, maskSpent_obs h.2.1 star, rfl⟩
  simp only [baseDone, hb, hg, hr]

theorem baseDone_planRel {plan : List Fmt.M1.Stage} {t t' : K12.T12}
    (h : PlanRel plan SEquiv t t') (star a : Nat) :
    PlanRel plan SEquiv (baseDone t star a) (baseDone t' star a) := by
  have h1 := baseDone_invariant h.2.1.1.2.1.1 h.2.1.1.2.1.2 h.2.1.2.1 h.2.2.1 star a
  have h2 := baseDone_invariant h.2.1.1.2.2.1 h.2.1.1.2.2.2 h.2.1.2.2 h.2.2.2 star a
  exact ⟨h.1, ⟨⟨baseDone_view h.2.1.1.1 star a,
    ⟨h1.1, h1.2.1⟩, ⟨h2.1, h2.2.1⟩⟩, h1.2.2.1, h2.2.2.1⟩,
    h1.2.2.2, h2.2.2.2⟩

theorem baseDone_baseRel {plan : List Fmt.M1.Stage} {p : K12.P12} {j : Nat}
    {cur : Fmt.M1.Stage} {t t' : K12.T12} (h : BaseRel plan p j cur t t')
    (star a : Nat) : BaseRel plan p j cur (baseDone t star a) (baseDone t' star a) := by
  refine ⟨baseDone_planRel h.1 star a, ?_, ?_⟩
  all_goals intro r L c code hp; cases hp

theorem base_dense_view {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage}
    {t t' : K12.T12} (h : RowsRel SEquiv t t')
    (hw : BaseWidth p j cur t) (hw' : BaseWidth p j cur t')
    {r r' : GroupRow} {L : GroupLayout} {c : Params.IoppStage} {code : Code}
    (hp : t.pass = .claim r L) (hp' : t'.pass = .claim r' L)
    (hr : claimObs r = claimObs r') (hk : L.k = 1)
    (hc : K12.stageAt p j cur = some c) (hcode : t.st.codes.base[c.code]? = some code) :
    K12.dense (r.c.fixLow [zeroE]) (ceilLog2 code.ell) =
      K12.dense (r'.c.fixLow [zeroE]) (ceilLog2 code.ell) ∧
    Own.formFits (r.c.fixLow [zeroE]) (ceilLog2 code.ell) =
      Own.formFits (r'.c.fixLow [zeroE]) (ceilLog2 code.ell) := by
  have hs := h.1.2.1.1
  have hs' := h.1.2.2.1
  have ho := h.1.2.1.2
  have ho' := h.1.2.2.2
  simp only [StateShape, hp, hp', StateOrder] at hs hs' ho ho'
  have hcodes : t.st.codes = t'.st.codes := congrArg Prod.fst h.1.1.2.1
  have he := hw r L c code hp hc hcode
  have he' := hw' r' L c code hp' hc (hcodes ▸ hcode)
  have hv : WidthView (ceilLog2 code.ell + 1) r.c r'.c :=
    ⟨by simpa only [hk, he, Nat.add_comm] using hs.2.2.1,
      by simpa only [hk, he', Nat.add_comm] using hs'.2.2.1,
      (claimObs_iff.mp hr).2.2.2.1⟩
  exact ⟨widthView_base_dense hv ho.2.2.1 ho'.2.2.1,
    widthView_base_formFits hv ho.2.2.1 ho'.2.2.1⟩

theorem baseReady_view {p : K12.P12} {j : Nat} {cur : Fmt.M1.Stage}
    {cut : List Fmt.DeclaredRound} {t t' : K12.T12} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))} (b : BaseReady p j cur cut t rs gs)
    (h : RowsRel SEquiv t t') (hw : BaseWidth p j cur t) (hw' : BaseWidth p j cur t') :
    ∃ b' : BaseReady p j cur cut t' rs gs, b'.star = b.star ∧ b'.a = b.a := by
  obtain ⟨r', hp', hr⟩ := passObs_claim h.1.1 b.pass_eq
  have fields := claimObs_iff.mp hr
  have hc : t.st.codes = t'.st.codes := congrArg Prod.fst h.1.1.2.1
  have hbook := congrArg K12.T12.book h.1.1.1
  have hmask := congrArg K12.T12.mask h.1.1.1
  dsimp only at hbook hmask
  obtain ⟨code, hcode, hfit⟩ := (Option.any_eq_true _ _).1 b.fit
  have hd := base_dense_view h hw hw' b.pass_eq hp' hr (lastMember_k b.member)
    b.stage_eq hcode
  have hcl : K12.claimAt t'.st.codes b.stage r' = some b.cl := by
    rw [← hc]
    have hempty : b.row.kept.isEmpty = r'.kept.isEmpty := by
      have hh := congrArg List.length fields.2.2.2.2
      simp only [List.length_map, Array.length_toList] at hh
      simp only [Array.isEmpty, hh]
    have he : K12.claimAt t.st.codes b.stage b.row = K12.claimAt t.st.codes b.stage r' := by
      simp only [K12.claimAt, hcode, bind, Option.bind, hempty, hd.1,
        fields.2.1, fields.2.2.1]
    rw [← he]
    exact b.claim_eq
  have hp : K12.lastPairOk (K12.basePar p cur) t'.st b.stage b.m b.star = true := by
    rw [← lastPairOk_frontStatement, ← frontStatement_congr h.1.1.2.1,
      lastPairOk_frontStatement]
    exact b.pair
  refine ⟨{ b with row := r', pass_eq := hp', claim_eq := hcl, fit := ?_, mask_eq := hmask ▸ b.mask_eq, pair := hp, tree := hbook ▸ b.tree }, rfl, rfl⟩
  rw [← hc, hcode]
  change Own.formFits (r'.c.fixLow [zeroE]) (ceilLog2 code.ell) = true
  rw [← hd.2]
  exact hfit

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

open FlashVerify.Contract FlashVerify.Compose

/-- Full normalized BASE transport, including preservation of every stored
form invariant. The stage-width attachment is explicit, rather than assumed
to follow from equality of two pending layouts. -/
theorem base_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (BaseRel plan p j cur)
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
  obtain ⟨b', hs, ha⟩ := baseReady_view b hr.1.2.1 hr.2.1 hr.2.2
  refine ⟨baseDone t' b.star b.a, ?_, baseDone_baseRel hr b.star b.a⟩
  rw [hu]
  simpa only [bind, Except.bind, hs, ha] using b'.success

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
