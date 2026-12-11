import FlashVerify.Lane.Prox.K12MakerBounds
import FlashVerify.Lane.Prox.K12ViewBase

/-! Complete-state value observations. Form envelopes and order belong to
`PlanRel`, so omission of a zero tensor does not change this equivalence.
The legacy `SEquiv` is preserved for its existing clients. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

def formObs (f : Form) := fun j => Model.Reading.gl.val (f.entry j)
def mainObs (f : MainForm) := (f.oracle, formObs f.c)
def keptObs (f : KeptForm) := (f.oracle, formObs f.c)
def rowObs (r : Row) := ({ r with forms := #[] }, r.forms.toList.map mainObs)
def oracleObs (o : OnBytes.Oracle) := ({ o with sampleRows := #[] }, o.sampleRows.toList.map rowObs)
def groupObs (g : Group) := ({ g with rows := #[] }, g.rows.toList.map rowObs)
def statementObs (s : Statement) :=
  (s.codes, s.oracles.toList.map oracleObs, s.groups.toList.map groupObs)
def claimObs (r : GroupRow) :=
  ({ r with c := {}, kept := #[] }, formObs r.c, r.kept.toList.map keptObs)
def singleObs (r : SingleRows) :=
  ({ r with c := {}, kept := #[] }, formObs r.c, r.kept.toList.map keptObs)

inductive PassObs where
  | nothing
  | claim (row : GroupRow × (Nat → Cb.Gl.E) × List (Nat × (Nat → Cb.Gl.E)))
      (layout : GroupLayout)
  | single (row : SingleRows × (Nat → Cb.Gl.E) × List (Nat × (Nat → Cb.Gl.E))) (dest : Nat)
  | switched (out : Switched) (theta : E) (dest : Nat)

def passObs : K12.Passing → PassObs
  | .nothing => .nothing
  | .claim r L => .claim (claimObs r) L
  | .single r g => .single (singleObs r) g
  | .switched o x g => .switched o x g

/-- Equality of public data and Delta entry values in every stored form slot.
This is an equivalence on all states; shape/order/row validity are separate. -/
def SEquiv (t t' : K12.T12) : Prop :=
  ({ t with st := {}, pass := .nothing } = { t' with st := {}, pass := .nothing }) ∧
    statementObs t.st = statementObs t'.st ∧ passObs t.pass = passObs t'.pass

theorem sequiv_equivalence : Equivalence SEquiv := by
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩,
    fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun a b => ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩⟩

theorem formObs_eq_iff (f f' : Form) : formObs f = formObs f' ↔ SameDeltaValue f f' :=
  ⟨fun h j => congrFun h j, fun h => funext h⟩

theorem legacy_form {f f' : Form}
    (h : K12CoeffIndep.formObs f = K12CoeffIndep.formObs f') : formObs f = formObs f' :=
  congrArg Prod.snd h

theorem legacy_statement {S S' : Statement}
    (h : K12CoeffIndep.statementObs S = K12CoeffIndep.statementObs S') :
    statementObs S = statementObs S' := by
  let row := fun (x : Row × List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E))) =>
    (x.1, x.2.map fun f => (f.1, f.2.2))
  let erase := fun (x : Codes ×
      List (OnBytes.Oracle × List (Row × List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E)))) ×
      List (Group × List (Row × List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E))))) =>
    (x.1, x.2.1.map (fun o => (o.1, o.2.map row)),
      x.2.2.map (fun g => (g.1, g.2.map row)))
  simpa only [erase, row, statementObs, oracleObs, groupObs, rowObs, mainObs, formObs,
    K12CoeffIndep.statementObs, K12CoeffIndep.oracleObs, K12CoeffIndep.groupObs,
    K12CoeffIndep.rowObs, K12CoeffIndep.mainObs, K12CoeffIndep.formObs,
    List.map_map, Function.comp_def] using congrArg erase h

theorem legacy_sequiv {t t' : K12.T12} (h : K12CoeffIndep.SEquiv t t') : SEquiv t t' := by
  refine ⟨h.1, legacy_statement h.2.1, ?_⟩
  let erase : K12CoeffIndep.PassObs → PassObs
    | .nothing => .nothing
    | .claim x L => .claim (x.1, x.2.1.2, x.2.2.map fun f => (f.1, f.2.2)) L
    | .single x g => .single (x.1, x.2.1.2, x.2.2.map fun f => (f.1, f.2.2)) g
    | .switched o x g => .switched o x g
  have he (p : K12.Passing) : erase (K12CoeffIndep.passObs p) = passObs p := by
    cases p <;> simp only [erase, K12CoeffIndep.passObs, passObs,
      K12CoeffIndep.claimObs, K12CoeffIndep.singleObs, claimObs, singleObs,
      K12CoeffIndep.formObs, formObs, K12CoeffIndep.keptObs, keptObs,
      List.map_map, Function.comp_def]
    all_goals rfl
  simpa only [he] using congrArg erase h.2.2

theorem frontStatement_congr {S S' : Statement} (h : statementObs S = statementObs S') :
    frontStatement S = frontStatement S' := by
  let decode := fun (x : Codes ×
      List (OnBytes.Oracle × List (Row × List (Nat × (Nat → Cb.Gl.E)))) ×
      List (Group × List (Row × List (Nat × (Nat → Cb.Gl.E))))) =>
    ({ codes := x.1
       oracles := (x.2.1.map fun o =>
         { o.1 with sampleRows := (o.2.map (·.1)).toArray }).toArray
       groups := (x.2.2.map fun g =>
         { g.1 with rows := (g.2.map (·.1)).toArray }).toArray } : Statement)
  simpa only [decode, statementObs, oracleObs, groupObs, rowObs, frontStatement,
    List.map_map, Function.comp_def, ← List.map_toArray, Array.toArray_toList,
    Array.map_map] using congrArg decode h

theorem claimObs_iff {r r' : GroupRow} : claimObs r = claimObs r' ↔
    r.group = r'.group ∧ r.d = r'.d ∧ r.target = r'.target ∧
      SameDeltaValue r.c r'.c ∧ r.kept.toList.map keptObs = r'.kept.toList.map keptObs := by
  constructor
  · intro h
    have hm : { r with c := {}, kept := #[] } = { r' with c := {}, kept := #[] } :=
      congrArg Prod.fst h
    have hg := congrArg GroupRow.group hm
    have hd := congrArg GroupRow.d hm
    have ht := congrArg GroupRow.target hm
    exact ⟨hg, hd,
      ht, congrFun (congrArg (fun x => x.2.1) h),
      congrArg (fun x => x.2.2) h⟩
  · rintro ⟨hg, hd, ht, hc, hk⟩
    apply Prod.ext
    · cases r; cases r'; simp_all only [claimObs]
    · exact Prod.ext (funext hc) hk

/-- On valid form envelopes, value-only observations supply the existing
omission-tolerant maker relation. No exact tensor-shape equality is used. -/
theorem boundedFormView_of_obs {n : Nat} {f f' : Form}
    (h : formObs f = formObs f')
    (hf : K12Shape.Safe n f) (hf' : K12Shape.Safe n f') : BoundedFormView n f f' :=
  ⟨⟨hf.1, hf'.1, congrFun h⟩, hf.2, hf'.2⟩

theorem planRel_of_legacy {plan : List Fmt.M1.Stage} {t t' : K12.T12}
    (h : PlanRel plan K12CoeffIndep.SEquiv t t') : PlanRel plan SEquiv t t' :=
  ⟨h.1, ⟨⟨legacy_sequiv h.2.1.1.1, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩

theorem planRel_symm (plan : List Fmt.M1.Stage) : Symmetric (PlanRel plan SEquiv) := by
  intro t t' h
  exact ⟨h.1, ⟨⟨sequiv_equivalence.symm h.2.1.1.1,
    h.2.1.1.2.2, h.2.1.1.2.1⟩, h.2.1.2.2, h.2.1.2.1⟩, h.2.2.2, h.2.2.1⟩

/-- Omitted zero tensors are literally invisible to the complete-state
observation, not merely to a separate maker-side relation. -/
theorem zeroComplete_formObs {n : Nat} {f : Form}
    (hf : K12Shape.FormOk n (K12Shape.shape f)) (ts : List Tensor)
    (ht : K12Shape.FormOk n (K12Shape.shape ({ tensors := ts } : Form))) :
    formObs f = formObs (K12Shape.zeroComplete f ts) :=
  funext (K12Shape.zeroComplete_view Model.Reading.gl hf ts ht).2.2

theorem row_coefficient_congr {a b : Row} (h : rowObs a = rowObs b)
    (o : Nat) (part : OnBytes.Part) (index : Nat) :
    a.coefficient o part index = b.coefficient o part index := by
  have ht := congrArg Row.terms (congrArg Prod.fst h)
  have hu := congrArg Row.units (congrArg Prod.fst h)
  have hw := congrArg Row.runs (congrArg Prod.fst h)
  dsimp only [rowObs] at ht hu hw
  unfold Row.coefficient
  simp only [ht, hu, hw, ← Array.foldl_toList]
  apply foldl_congr_rel (list_rel_of_map_eq mainObs mainObs
    (fun x y => mainObs x = mainObs y) (congrArg Prod.snd h)
    (fun _ _ _ _ he => he))
  intro acc x y hr
  rw [show x.oracle = y.oracle from congrArg Prod.fst hr,
    entry_eq_of_delta (congrFun (congrArg Prod.snd hr)) index]

theorem rowL_view (S : Statement) (grp : Nat) {a b : Row}
    (h : rowObs a = rowObs b) (ha : RowShape S a) (hb : RowShape S b)
    (hoa : OnBytes.Slice.ProxRun.OrderRow a) (hob : OnBytes.Slice.ProxRun.OrderRow b) :
    Ground.rowL S grp a = Ground.rowL S grp b := by
  have hm := congrArg Prod.fst h
  have hk := congrArg Row.kind hm
  have ht := congrArg Row.terms hm
  have hu := congrArg Row.units hm
  have hw := congrArg Row.runs hm
  dsimp only [rowObs] at hk ht hu hw
  have fit (r : Row) (hs : RowShape S r) (ho : OnBytes.Slice.ProxRun.OrderRow r) :
      (r.forms.all fun f => Own.placeFits S ((S.groups[grp]?).getD default)
        f.oracle .main (S.tableBits f.oracle .main) 0 &&
          Own.formFits f.c (S.tableBits f.oracle .main)) =
      (r.forms.all fun f => Own.placeFits S ((S.groups[grp]?).getD default)
        f.oracle .main (S.tableBits f.oracle .main) 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true]
    constructor
    · intro h f hf
      exact (h f hf).1
    · intro h f hf
      exact ⟨h f hf, K12Shape.safe_fit ⟨hs f (Array.mem_toList_iff.mpr hf),
        ho.2 f (Array.mem_toList_iff.mpr hf)⟩⟩
  have hf : (a.forms.all fun f => Own.placeFits S ((S.groups[grp]?).getD default)
        f.oracle .main (S.tableBits f.oracle .main) 0) =
      (b.forms.all fun f => Own.placeFits S ((S.groups[grp]?).getD default)
        f.oracle .main (S.tableBits f.oracle .main) 0) := by
    rw [← Array.all_toList, ← Array.all_toList]
    apply all_congr_rel (fun x y => mainObs x = mainObs y) _ _
      (list_rel_of_map_eq mainObs mainObs _ (congrArg Prod.snd h)
        (fun _ _ _ _ he => he))
    intro x y he
    rw [show x.oracle = y.oracle from congrArg Prod.fst he]
  unfold Ground.rowL
  dsimp only
  simp only [hk, ht, hu, hw, row_coefficient_congr h]
  cases hG : S.groups[grp]? with
  | none => rfl
  | some G =>
    have he := (fit a ha hoa).trans (hf.trans (fit b hb hob).symm)
    simpa only [hG, Ground.has, Option.getD_some, Option.map_some] using
      congrArg (fun x =>
        [("addRow: the group is there", true),
         ("addRow: no test has begun", !G.inRun),
         ("addRow: no sample row", b.kind != .sample),
         ("addRow: the terms fit their places", b.terms.all fun t =>
           Own.tensorInOrder t.v && Own.placeFits S G t.oracle t.part t.v.vars 0),
         ("addRow: the single entries fit their places", b.units.all fun u =>
           Own.placeFits S G u.oracle u.part (S.tableBits u.oracle u.part) u.index),
         ("addRow: the runs fit their places", b.runs.all fun w =>
           Own.coeffsInside w.coeffs && decide (0 < w.coeffs.size) && decide (1 ≤ w.step) &&
             Own.placeFits S G w.oracle w.part (S.tableBits w.oracle w.part)
               (w.first + w.step * (w.coeffs.size - 1))),
         ("addRow: the forms fit their places", x),
         ("addRow: ON VALUES: no coefficient on a pad", G.members.all fun o =>
           ((S.oracles[o]?).map (·.pad)).getD [] |>.all fun q =>
             Own.allZero (b.coefficient o q.1 q.2))]) he

theorem rowShape_metadata {S S' : Statement} (h : frontStatement S = frontStatement S')
    (r : Row) : RowShape S r = RowShape S' r := by
  have he (o : Nat) : S.tableBits o .main = S'.tableBits o .main := by
    rw [← tableBits_frontStatement S, h, tableBits_frontStatement]
  simp only [RowShape, K12Shape.ShapeOk, he]

theorem openClaims_view {S S' : Statement} (h : statementObs S = statementObs S')
    (grp : Nat)
    (hs : ∀ g ∈ S.groups.toList, ∀ r ∈ g.rows.toList, RowShape S r)
    (hs' : ∀ g ∈ S'.groups.toList, ∀ r ∈ g.rows.toList, RowShape S' r)
    (ho : ∀ g ∈ S.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r)
    (ho' : ∀ g ∈ S'.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r) :
    Ground.openClaimsE S grp = Ground.openClaimsE S' grp := by
  have hf := frontStatement_congr h
  have hg := array_obs_get groupObs (congrArg (fun x => x.2.2) h) grp
  unfold Ground.openClaimsE
  cases hG : S.groups[grp]? with
  | none =>
    cases hG' : S'.groups[grp]? with
    | none => rfl
    | some G' => simp [hG, hG'] at hg
  | some G =>
    cases hG' : S'.groups[grp]? with
    | none => simp [hG, hG'] at hg
    | some G' =>
      have hob : groupObs G = groupObs G' := by simpa [hG, hG'] using hg
      apply forM_congr_rel (list_rel_of_map_eq rowObs rowObs
        (fun a b => rowObs a = rowObs b ∧ RowShape S' a ∧ RowShape S' b ∧
          OnBytes.Slice.ProxRun.OrderRow a ∧ OnBytes.Slice.ProxRun.OrderRow b)
        (congrArg Prod.snd hob) ?_)
      · intro a b hr
        rw [← rowL_frontStatement S, hf, rowL_frontStatement]
        exact congrArg Ground.refuse (rowL_view S' grp hr.1 hr.2.1 hr.2.2.1
          hr.2.2.2.1 hr.2.2.2.2)
      · intro a ha b hb he
        have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG)
        have hm' := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG')
        exact ⟨he, (rowShape_metadata hf a) ▸ hs G hm a ha,
          hs' G' hm' b hb, ho G hm a ha, ho' G' hm' b hb⟩

theorem frontChecks_congr (p : K12.P12) {t t' : K12.T12}
    (h : ShapeRel SEquiv t t') : frontChecks p t = frontChecks p t' := by
  have hr := congrArg K12.T12.roots h.1.1
  have hb := congrArg K12.T12.book h.1.1
  have hg := congrArg K12.T12.g h.1.1
  have hm := congrArg K12.T12.mask h.1.1
  dsimp only at hr hb hg hm
  have hc : t.st.codes = t'.st.codes := congrArg Prod.fst h.1.2.1
  have hp := h.1.2.2
  have he : K12.frontE t.st t'.book t'.g t'.mask =
      K12.frontE t'.st t'.book t'.g t'.mask := by
    unfold K12.frontE
    have hf : K12.frontL t.st t'.book t'.g t'.mask =
        K12.frontL t'.st t'.book t'.g t'.mask := by
      rw [← frontL_frontStatement, frontStatement_congr h.1.2.1, frontL_frontStatement]
    rw [hf, openClaims_view h.1.2.1 t'.g h.2.1.1.1 h.2.2.1.1 h.2.1.2.1 h.2.2.2.1]
  unfold frontChecks
  rw [hr, hb, hg, hm, hc]
  cases ht : t.pass <;> cases ht' : t'.pass <;>
    simp [passObs, ht, ht'] at hp <;> simp_all only

open FlashVerify.Contract FlashVerify.Compose

/-- FRONT under the normalized complete-state equivalence and full invariant. -/
theorem front_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12)
    (laid : K12.Laid) (name : String) (place : Place) :
    Composition.PartTransport ft (PlanRel plan SEquiv)
      ((K12.guardedProximityTestParts.front p).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  change ∃ out', (K12.guardedProximityTestParts.front p).decide t' rs gs = .ok out' ∧ _
  rw [front_decide_checks] at hd ⊢
  rw [← frontChecks_congr p hr.2.1.1]
  cases hh : frontChecks p t with
  | error e => simp [hh, Except.map] at hd
  | ok u =>
    simp only [hh, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
