import FlashVerify.Lane.Prox.K12CoeffIndep

/-! Concrete state observations for K12-CI. Only `FormShapeView` selects the structural
observation. `SEquiv` compares every stored form, including oracle sample rows and kept forms.
Order is a separate invariant, not part of the equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes VerifiableInference.Desc

theorem canon_list_fold {α : Type} (xs : List α) (enabled : α → Bool)
    (value : α → E) (s : E) (hs : okE s = true) :
    okE (xs.foldl (fun acc x => if enabled x then addE acc (value x) else acc) s) = true := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · exact ih _ (canon_add _ _)
    · exact ih _ hs

/-- Entry reads reduce all words, including noncanonical input data. -/
theorem entry_canonical (c : Form) (j : Nat) : okE (c.entry j) = true := by
  unfold Form.entry
  apply canon_list_fold
  have h := canon_list_fold c.tensors (fun _ => true) (fun v => v.entry j) zeroE
    (by decide)
  simpa only [↓reduceIte] using h

theorem entry_eq_of_delta {c c' : Form} (h : SameDeltaValue c c') (j : Nat) :
    c.entry j = c'.entry j := by
  apply triple_inj
  apply OnBytes.Slice.toE_inj _ _
  · rw [← okE_triple]; exact entry_canonical c j
  · rw [← okE_triple]; exact entry_canonical c' j
  · exact h j

theorem foldl_congr_rel {α β γ : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (f : γ → α → γ) (g : γ → β → γ)
    (hf : ∀ a x y, R x y → f a x = g a y) (init : γ) :
    xs.foldl f init = ys.foldl g init := by
  induction h generalizing init with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [List.foldl_cons, hf _ _ _ hxy]
    exact ih _

/-- All pad reads agree by Delta values; no pad-zero premise is needed for congruence. -/
theorem row_coefficient_congr {a b : Row} (h : RowRel a b)
    (o : Nat) (part : OnBytes.Part) (index : Nat) :
    a.coefficient o part index = b.coefficient o part index := by
  have ht := congrArg Row.terms h.1
  have hu := congrArg Row.units h.1
  have hw := congrArg Row.runs h.1
  dsimp only at ht hu hw
  unfold Row.coefficient
  simp only [ht, hu, hw, ← Array.foldl_toList]
  apply foldl_congr_rel h.2
  intro acc x y hr
  rw [hr.1, entry_eq_of_delta hr.2.2.2.2 index]

/-- Complete FRONT row-clause congruence, with no `FrontPadsZero` obligation. -/
theorem rowL_view (S : Statement) (grp : Nat) {a b : Row} (h : RowRel a b) :
    Ground.rowL S grp a = Ground.rowL S grp b := by
  have hk := congrArg Row.kind h.1
  have ht := congrArg Row.terms h.1
  have hu := congrArg Row.units h.1
  have hw := congrArg Row.runs h.1
  dsimp only at hk ht hu hw
  have hf : (a.forms.all fun f =>
      Own.placeFits S ((S.groups[grp]?).getD default) f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) =
    (b.forms.all fun f =>
      Own.placeFits S ((S.groups[grp]?).getD default) f.oracle .main
        (S.tableBits f.oracle .main) 0 && Own.formFits f.c (S.tableBits f.oracle .main)) := by
    rw [← Array.all_toList, ← Array.all_toList]
    apply all_congr_rel MainRel _ _ h.2
    intro x y hr
    rw [hr.1, formFits_congr hr.2.1 hr.2.2.1 hr.2.2.2.1]
  unfold Ground.rowL
  dsimp only
  simp only [hk, ht, hu, hw, row_coefficient_congr h]
  cases hG : S.groups[grp]? with
  | none => rfl
  | some G =>
    simpa only [hG, Option.getD_some, Ground.has, Option.map_some] using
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
             Own.allZero (b.coefficient o q.1 q.2))]) hf

noncomputable section

def formObs (c : Form) := (FormShapeKey c, fun j => Model.Reading.gl.val (c.entry j))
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
  | claim (row : GroupRow × (First.Shape.FormSh × (Nat → Cb.Gl.E)) ×
      List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E))) (layout : GroupLayout)
  | single (row : SingleRows × (First.Shape.FormSh × (Nat → Cb.Gl.E)) ×
      List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E))) (dest : Nat)
  | switched (out : Switched) (theta : E) (dest : Nat)

def passObs : K12.Passing → PassObs
  | .nothing => .nothing
  | .claim row L => .claim (claimObs row) L
  | .single row dest => .single (singleObs row) dest
  | .switched out theta dest => .switched out theta dest

/-- Public state is exact; every form slot is observed only by `SameDeltaView`.
This includes forms in all group rows, oracle sample rows, and pending kept forms. -/
def SEquiv (t t' : K12.T12) : Prop :=
  ({ t with st := {}, pass := .nothing } = { t' with st := {}, pass := .nothing }) ∧
    statementObs t.st = statementObs t'.st ∧ passObs t.pass = passObs t'.pass

/-- Order belongs to Rel's invariant, so SEquiv itself remains an equivalence on all states. -/
def StateOrder (t : K12.T12) : Prop :=
  (∀ g ∈ t.st.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r) ∧
  (∀ o ∈ t.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, OnBytes.Slice.ProxRun.OrderRow r) ∧
  match t.pass with
  | .nothing | .switched _ _ _ => True
  | .claim r _ => StoreOrder r.c ∧ ∀ k ∈ r.kept.toList, StoreOrder k.c
  | .single r _ => StoreOrder r.c ∧ ∀ k ∈ r.kept.toList, StoreOrder k.c

theorem formObs_eq_iff (c c' : Form) : formObs c = formObs c' ↔ SameDeltaView c c' := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, fun j => congrFun (congrArg Prod.snd h) j⟩
  · rintro ⟨hs, hv⟩
    exact Prod.ext hs (funext hv)

theorem sequiv_equivalence : Equivalence SEquiv := by
  constructor
  · intro t; exact ⟨rfl, rfl, rfl⟩
  · intro t t' h; exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · intro a b c hab hbc
    exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩

def frontStatement (s : Statement) : Statement :=
  { s with
    oracles := s.oracles.map fun o =>
      { o with sampleRows := o.sampleRows.map fun r => { r with forms := #[] } }
    groups := s.groups.map fun g =>
      { g with rows := g.rows.map fun r => { r with forms := #[] } } }

theorem tableBits_frontStatement (s : Statement) (o : Nat) (part : OnBytes.Part) :
    (frontStatement s).tableBits o part = s.tableBits o part := by
  simp only [Statement.tableBits, Statement.rowBits, Statement.placeBits,
    frontStatement, Array.getElem?_map]
  cases s.oracles[o]? <;> rfl

theorem tableThere_frontStatement (s : Statement) (o : Nat) (part : OnBytes.Part) :
    Own.tableThere (frontStatement s) o part = Own.tableThere s o part := by
  simp [Own.tableThere, frontStatement, Array.getElem?_map, Option.any_map]

theorem rowL_frontStatement (s : Statement) (grp : Nat) (r : Row) :
    Ground.rowL (frontStatement s) grp r = Ground.rowL s grp r := by
  simp only [Ground.rowL, Own.placeFits, tableBits_frontStatement, tableThere_frontStatement]
  simp [Ground.has, frontStatement, Array.getElem?_map, Option.map_map, Function.comp_def]

theorem frontL_frontStatement (s : Statement) (book : TreeBook) (grp : Nat) (mask : Option Nat) :
    K12.frontL (frontStatement s) book grp mask = K12.frontL s book grp mask := by
  cases mask <;> simp [K12.frontL, frontStatement, Ground.on, Array.getElem?_map,
    Option.map_map, Function.comp_def]

theorem list_rel_of_map_eq {α β γ : Type} (f : α → γ) (g : β → γ) (R : α → β → Prop)
    {xs : List α} {ys : List β} (h : xs.map f = ys.map g)
    (hr : ∀ x ∈ xs, ∀ y ∈ ys, f x = g y → R x y) : List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons (hr x (by simp) y (by simp) h.1)
        (ih h.2 (fun a ha b hb he => hr a (by simp [ha]) b (by simp [hb]) he))

theorem rowRel_of_obs {a b : Row} (h : rowObs a = rowObs b)
    (ha : OnBytes.Slice.ProxRun.OrderRow a) (hb : OnBytes.Slice.ProxRun.OrderRow b) :
    RowRel a b := by
  refine ⟨congrArg Prod.fst h, ?_⟩
  apply list_rel_of_map_eq mainObs mainObs MainRel (congrArg Prod.snd h)
  intro x hx y hy he
  exact ⟨congrArg Prod.fst he, ha.2 x hx, hb.2 y hy,
    (formObs_eq_iff _ _).1 (congrArg Prod.snd he)⟩

theorem frontStatement_congr {s s' : Statement} (h : statementObs s = statementObs s') :
    frontStatement s = frontStatement s' := by
  let decode := fun (x : Codes ×
      List (OnBytes.Oracle × List (Row × List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E)))) ×
      List (Group × List (Row × List (Nat × First.Shape.FormSh × (Nat → Cb.Gl.E))))) =>
    ({ codes := x.1
       oracles := (x.2.1.map fun o =>
         { o.1 with sampleRows := (o.2.map (·.1)).toArray }).toArray
       groups := (x.2.2.map fun g =>
         { g.1 with rows := (g.2.map (·.1)).toArray }).toArray } : Statement)
  simpa only [decode, statementObs, oracleObs, groupObs, rowObs, frontStatement,
    List.map_map, Function.comp_def, ← List.map_toArray, Array.toArray_toList,
    Array.map_map, oracleObs, groupObs, rowObs] using congrArg decode h

theorem array_obs_get {α β : Type} (obs : α → β) {a b : Array α}
    (h : a.toList.map obs = b.toList.map obs) (i : Nat) :
    a[i]?.map obs = b[i]?.map obs := by
  simpa only [List.getElem?_map, Array.getElem?_toList] using
    congrArg (fun l => l[i]?) h

theorem forM_congr_rel {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys)
    (f : α → Except String Unit) (g : β → Except String Unit)
    (hf : ∀ a b, R a b → f a = g b) : xs.forM f = ys.forM g := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.forM_eq_forM, List.forM_cons] at ih ⊢
    rw [hf _ _ hab]
    cases g _ <;> simp_all

theorem openClaims_view {s s' : Statement} (hs : statementObs s = statementObs s')
    (grp : Nat)
    (ho : ∀ g ∈ s.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r)
    (ho' : ∀ g ∈ s'.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r) :
    Ground.openClaimsE s grp = Ground.openClaimsE s' grp := by
  have hf := frontStatement_congr hs
  have hg := array_obs_get groupObs (congrArg (fun x => x.2.2) hs) grp
  unfold Ground.openClaimsE
  cases hG : s.groups[grp]? with
  | none =>
    cases hG' : s'.groups[grp]? with
    | none => rfl
    | some G' => simp [hG, hG'] at hg
  | some G =>
    cases hG' : s'.groups[grp]? with
    | none => simp [hG, hG'] at hg
    | some G' =>
      have hobs : groupObs G = groupObs G' := by simpa [hG, hG'] using hg
      apply forM_congr_rel
        (list_rel_of_map_eq rowObs rowObs RowRel (congrArg Prod.snd hobs) ?_)
      · intro a b hr
        rw [← rowL_frontStatement s grp a, hf, rowL_frontStatement]
        exact congrArg Ground.refuse (rowL_view s' grp hr)
      · intro a ha b hb hab
        exact rowRel_of_obs hab
          (ho G (by simpa using Array.mem_of_getElem? hG) a ha)
          (ho' G' (by simpa using Array.mem_of_getElem? hG') b hb)

theorem frontE_view {s s' : Statement} (hs : statementObs s = statementObs s')
    (book : TreeBook) (grp : Nat) (mask : Option Nat)
    (ho : ∀ g ∈ s.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r)
    (ho' : ∀ g ∈ s'.groups.toList, ∀ r ∈ g.rows.toList, OnBytes.Slice.ProxRun.OrderRow r) :
    K12.frontE s book grp mask = K12.frontE s' book grp mask := by
  have hf : K12.frontL s book grp mask = K12.frontL s' book grp mask := by
    rw [← frontL_frontStatement s, frontStatement_congr hs, frontL_frontStatement]
  unfold K12.frontE
  rw [hf, openClaims_view hs grp ho ho']

def frontChecks (p : K12.P12) (t : K12.T12) : Except String Unit := do
  need "(f): the plan's count of roots in front of the test is not the record's"
    (p.nums.free == t.roots)
  match t.pass with
  | .nothing => K12.frontE t.st t.book t.g t.mask
  | _ => K12.wrongForm "the front"
  need "(p): the record's codes or the place's rounds fail a public clause of the chain"
    (H2K.Pub.pubOk p t.st.codes)

theorem front_decide_checks (p : K12.P12) (t : K12.T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    (K12.guardedProximityTestParts.front p).decide t rs gs =
      (frontChecks p t).map (fun _ => t) := by
  simp only [K12.guardedProximityTestParts, K12.frontJ, frontChecks, need]
  split
  · cases t.pass <;> simp only [bind, Except.bind, pure, Except.pure, K12.wrongForm, Except.map]
    cases K12.frontE t.st t.book t.g t.mask <;> rfl
  · rfl

theorem frontChecks_congr (p : K12.P12) {t t' : K12.T12} (h : SEquiv t t')
    (ho : StateOrder t) (ho' : StateOrder t') : frontChecks p t = frontChecks p t' := by
  have hr := congrArg K12.T12.roots h.1
  have hb := congrArg K12.T12.book h.1
  have hg := congrArg K12.T12.g h.1
  have hm := congrArg K12.T12.mask h.1
  dsimp only at hr hb hg hm
  have hc : t.st.codes = t'.st.codes := congrArg Prod.fst h.2.1
  have hp := h.2.2
  have he := frontE_view h.2.1 t'.book t'.g t'.mask ho.1 ho'.1
  unfold frontChecks
  rw [hr, hb, hg, hm, hc]
  cases ht : t.pass <;> cases ht' : t'.pass <;> simp [passObs, ht, ht'] at hp <;>
    simp_all only

open FlashVerify.Contract FlashVerify.Compose K12Stages

/-- Uniform lifting from actual decision transport to `blockStep`; view witnesses and all
round/column checks are identical. This contains no K12-specific semantic premise. -/
theorem partTransport_of_decide (ft : Nat) (R : K12.T12 → K12.T12 → Prop)
    (b : Block K12.T12 Unit)
    (hd : ∀ t t', R t t' → ∀ rs gs out, b.decide t rs gs = .ok out →
      ∃ out', b.decide t' rs gs = .ok out' ∧ R out out') :
    Composition.PartTransport ft R b := by
  intro w t t' out hr hs
  have hx := Block.step_ok.1 (blockStep_eq_some.1 hs)
  obtain ⟨out', hd', hr'⟩ := hd t t' hr _ _ out hx.2.2.1
  exact ⟨out', blockStep_eq_some.2 (Block.step_ok.2
    ⟨hx.1, hx.2.1, hd', hx.2.2.2⟩), hr'⟩

/-- FRONT preserves the common concrete equivalence and both producer-order invariants.
Both refusal and success are covered by forward transport plus symmetry. -/
theorem front_view (ft : Nat) (p : K12.P12) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft
      (fun t t' => SEquiv t t' ∧ StateOrder t ∧ StateOrder t')
      ((K12.guardedProximityTestParts.front p).at name place laid : Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  change ∃ out', (K12.guardedProximityTestParts.front p).decide t' rs gs = .ok out' ∧ _
  rw [front_decide_checks] at hd ⊢
  rw [← frontChecks_congr p hr.1 hr.2.1 hr.2.2]
  cases hcheck : frontChecks p t with
  | error e => simp [hcheck, Except.map] at hd
  | ok u =>
    simp only [hcheck, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

/-- Batch discharges FRONT's literal eighth clause after the switch's row insertions.
The destination group is the same `grp` that `openClaimsE` passes to `rowL`. -/
theorem Switch.carried_front_clause {S : Statement} {old : SingleRows}
    {T : SwitchTarget} {g grp : Nat} {anew : Array Nat} {W : SwitchFrame} {row : Row}
    (H : FlashVerify.Lane.Batch.MaskCarryG29.ShapeFacts S old T g anew)
    (hW : Own.swFrame S old T g anew = some W)
    (hrow : Own.swCarried W old = some row)
    (stored : K2.Honest.PadsStored S T g anew) (G : Group)
    (hG : S.groups[grp]? = some G)
    (members : ∀ o ∈ G.members.toList,
      o = g ∨ ∃ a k, T.kept[a]? = some k ∧ o = anew.getD a noId)
    (rows : List Row) :
    ((Ground.rowL (OnBytes.Slice.withRows S grp rows) grp row).drop 7).map (·.2) = [true] := by
  rw [front_padClause_is, ← (PadFrame.withRows S grp grp rows).padClause row,
    FlashVerify.Lane.Batch.MaskCarryG29.carried_padClause H hW hrow stored grp G hG members]

end
end FlashVerify.Lane.Prox.K12CoeffIndep
