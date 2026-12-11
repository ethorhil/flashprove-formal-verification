import FlashVerify.Lane.Prox.K12CloseBatView
import FlashVerify.Lane.Prox.K12MetadataView
import Johnson.Desc.Means.TestsBack

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

theorem combOk_of_order {t : K12.T12} {G : Group} (hG : t.st.groups[t.g]? = some G)
    (h : StateRows t) : K12.combOk t = true := by
  have hE := extends_begun t.st t.g G
  have hG' := begun_group t.st t.g G hG
  have hOk := h.groups t.g G hG
  have hOk' : GroupOk (OnBytes.Slice.begun t.st t.g G)
      { G with inRun := true, rows := #[] } := hOk.extends hE rfl rfl rfl rfl
  have hL' : (OnBytes.Slice.begun t.st t.g G).layout t.g = some (layoutOf t.st G) := by
    rw [layout_eq _ t.g _ hG',
      layoutOf_extends (G' := { G with inRun := true, rows := #[] }) hE hOk rfl rfl rfl rfl]
  unfold K12.combOk
  rw [hG, layout_eq t.st t.g G hG]
  change combineAt (OnBytes.Slice.begun t.st t.g G) t.g
    ⟨layoutOf t.st G, OnBytes.Slice.runRows t.st G⟩ = true
  unfold combineAt combineFrameAt combineRowsAt
  rw [hG', hL']
  simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨groupOkB_of hOk', ?_⟩, ?_⟩
  · simp [layoutEqB]
  · have hall : ∀ r ∈ (OnBytes.Slice.runRows t.st G).toList,
        rowInB (OnBytes.Slice.begun t.st t.g G)
          { G with inRun := true, rows := #[] } r = true :=
      fun r hr => rowInB_of (RowIn.extends (G := G) hE (fun _ c => c)
        (h.runRows t.g G hG r hr))
    rw [List.filter_eq_self.2 hall, Array.length_toList]

theorem combOk_view {t t' : K12.T12} (h : RowsRel SEquiv t t') :
    K12.combOk t = K12.combOk t' := by
  have hg := congrArg K12.T12.g h.1.1.1
  dsimp only at hg
  have he := array_obs_get groupObs (congrArg (fun x => x.2.2) h.1.1.2.1) t.g
  cases hx : t.st.groups[t.g]? with
  | none =>
    cases hy : t'.st.groups[t'.g]? with
    | none => simp only [K12.combOk, hx, hy]
    | some G' =>
      have hy' := hy
      rw [← hg] at hy'
      simp only [hx, hy', Option.map_none, Option.map_some] at he
      cases he
  | some G =>
    cases hy : t'.st.groups[t'.g]? with
    | none =>
      have hy' := hy
      rw [← hg] at hy'
      simp only [hx, hy', Option.map_none, Option.map_some] at he
      cases he
    | some G' => rw [combOk_of_order hx h.2.1, combOk_of_order hy h.2.2]

def groupCodes (S : Statement) (g : Nat) (i : Nat × Nat) : Bool :=
  (S.groups[g]?).any fun G => G.code == i.1 && G.maskCode == i.2

theorem groupCodes_view {S S' : Statement} (h : statementObs S = statementObs S')
    (g : Nat) (i : Nat × Nat) : groupCodes S g i = groupCodes S' g i := by
  have he := array_obs_get groupObs (congrArg (fun x => x.2.2) h) g
  unfold groupCodes
  cases hx : S.groups[g]? <;> cases hy : S'.groups[g]? <;>
    simp only [hx, hy, Option.map_none, Option.map_some, Option.some.injEq] at he
  · rfl
  · cases he
  · cases he
  · have hm := congrArg Prod.fst he
    have hc := congrArg Group.code hm
    have hz := congrArg Group.maskCode hm
    dsimp only [groupObs] at hc hz
    simp only [Option.any, hc, hz]

theorem noKept_view {t t' : K12.T12} (h : SEquiv t t') :
    K12.noKept t = K12.noKept t' := by
  have hp := h.2.2
  cases hx : t.pass <;> cases hy : t'.pass <;> simp only [hx, hy, passObs] at hp
  all_goals try (cases hp; done)
  case nothing.nothing => simp only [K12.noKept, hx, hy]
  case single.single => simp only [K12.noKept, hx, hy]
  case switched.switched => simp only [K12.noKept, hx, hy]
  case claim.claim r L r' L' =>
    obtain ⟨hr, rfl⟩ := PassObs.claim.inj hp
    simp only [K12.noKept, hx, hy, kept_empty_view hr]

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem batJ_view {plan : List Fmt.M1.Stage} {t t' : K12.T12}
    (h : PlanRel plan SEquiv t t') (p : K12.P12) (cut : List Fmt.DeclaredRound)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    {u : K12.T12} (hu : (K12.batJ p cut).decide t rs gs = .ok u) :
    ∃ u', (K12.batJ p cut).decide t' rs gs = .ok u' ∧ PlanRel plan SEquiv u u' := by
  have hv := h.2.1.1.1
  have hg := congrArg K12.T12.g hv.1
  have hm := congrArg K12.T12.mask hv.1
  have hc : t.st.codes = t'.st.codes := congrArg Prod.fst hv.2.1
  dsimp only at hg hm
  unfold K12.batJ at hu ⊢
  dsimp only at hu ⊢
  cases hp : t.pass with
  | claim r L => rw [hp] at hu; cases hu
  | single r dest => rw [hp] at hu; cases hu
  | switched out theta dest => rw [hp] at hu; cases hu
  | nothing =>
    have hp' : t'.pass = .nothing := by
      have hh := hv.2.2
      rw [hp] at hh
      cases hx : t'.pass <;> simp only [hx, passObs] at hh
      · rfl
      all_goals cases hh
    simp only [hp, hp'] at hu ⊢
    cases hi : p.idx with
    | nil => simp only [hi] at hu; cases hu
    | cons i rest =>
      simp only [hi] at hu
      dsimp only
      obtain ⟨a, ha, hu⟩ := bind_ok hu
      obtain ⟨x, hx, hu⟩ := bind_ok hu
      obtain ⟨b, hb, hu⟩ := bind_ok hu
      obtain ⟨x', hx', hobs⟩ := batE_view (lay_view hv p cut none rs gs) t.g
        h.2.1.1.2.1.1.1 h.2.1.1.2.1.1.2.1 h.2.1.1.2.2.1.1
        h.2.1.1.2.2.1.2.1 hx
      have he : psObs x.2 = psObs x'.2 := congrArg Prod.snd hobs
      have hrow := congrArg (fun x => x.1.1) hobs
      have hL := congrArg (fun x => x.1.2) hobs
      dsimp only [batResultObs] at hrow hL
      have hcodes : need "(w): the record's codes are not the stages'" (K12.codesFit p t'.st) = .ok a := by
        simpa only [K12.codesFit, ← hc] using ha
      have hgroup : need "(x): the group's two codes are not the first stage's"
          (groupCodes x'.2.d.st t'.g i) = .ok b := by
        rw [← hg, ← groupCodes_view (psObs_statement he)]
        exact hb
      unfold groupCodes at hgroup
      have hmask : (if p.early then t.mask else none) =
          (if p.early then t'.mask else none) := by rw [hm]
      obtain ⟨u', hu', hview⟩ := back_view hv he
        (pass := .claim x.1.1 x.1.2) (pass' := .claim x'.1.1 x'.1.2)
        (congrArg₂ PassObs.claim hrow hL) (if p.early then t.mask else none) hu
      have inv {a b : K12.T12} (h : PlanRel plan SEquiv a b)
          {x : (GroupRow × GroupLayout) × H2K.PS}
          (hx : H2K.batE a.g (K12.lay p cut none a rs gs) = .ok x)
          {v : K12.T12} {mask : Option Nat}
          (hb : K12.back a x.2 (.claim x.1.1 x.1.2) mask = .ok v) :
          StateShape v ∧ StateOrder v ∧ StateRows v ∧ StateBounds v := by
        obtain ⟨e, r, cb, hrow, hL, hst⟩ := batE_checkpoint hx
        have hs := batch_live_invariant h rfl cb.begin_eq cb.batch
        have hf := back_fields hb
        exact invariant_of_fields
          (a := { a with st := cb.d.st, pass := .claim cb.row cb.input.layout })
          (hst.symm.trans hf.1.symm) (by rw [hf.2, hrow, hL]) hs
      have hxi : H2K.batE t'.g (K12.lay p cut none t' rs gs) = .ok x' := hg ▸ hx'
      have hi1 := inv h hx hu
      have hi2 := inv (planRel_symm plan h) hxi hu'
      refine ⟨u', ?_, ?_⟩
      · rw [hcodes, ← hg, hx']
        simp only [bind, Except.bind]
        rw [hg, hgroup]
        simpa only [bind, Except.bind, hmask] using hu'
      · exact ⟨h.1, ⟨⟨hview, ⟨hi1.1, hi1.2.1⟩, ⟨hi2.1, hi2.2.1⟩⟩,
          hi1.2.2.1, hi2.2.2.1⟩, hi1.2.2.2, hi2.2.2.2⟩

open FlashVerify.Contract FlashVerify.Compose

/-- Full guarded BAT transport. All guards and the complete stored-state
invariant are covered; no per-part transport premise is assumed. -/
theorem bat_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (cut : List Fmt.DeclaredRound) (laid : K12.Laid) (name : String) (place : Place) :
    Composition.PartTransport ft (PlanRel plan SEquiv)
      ((K12.guardedProximityTestParts.bat p cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs u hu
  change (K12.guardedProximityTestParts.bat p cut).decide t rs gs = .ok u at hu
  change ∃ u', (K12.guardedProximityTestParts.bat p cut).decide t' rs gs = .ok u' ∧ _
  unfold K12.guardedProximityTestParts K12.ranged at hu ⊢
  dsimp only at hu ⊢
  obtain ⟨a, ha, hu⟩ := bind_ok hu
  obtain ⟨b, hb, hu⟩ := bind_ok hu
  obtain ⟨v, hv, hu⟩ := bind_ok hu
  obtain ⟨c, hc, hu⟩ := bind_ok hu
  obtain ⟨d, hd, hu⟩ := bind_ok hu
  cases hu
  obtain ⟨v', hv', hr'⟩ := batJ_view hr p cut rs gs hv
  refine ⟨v', ?_, hr'⟩
  rw [ha, ← combOk_view hr.2.1, hb, hv']
  simp only [bind, Except.bind]
  rw [← noKept_view hr'.2.1.1.1, hc]
  simp only [bind, Except.bind]
  rw [← (gpOk_labels_view hr'.2.1.1.1 p).1, ← (gpOk_labels_view hr'.2.1.1.1 p).2, hd]
  rfl

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
