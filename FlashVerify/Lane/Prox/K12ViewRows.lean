import FlashVerify.Lane.Prox.K12ViewShape
import FlashVerify.Lane.Prox.K12ShapeOkBatch
import Johnson.Desc.Means.Page

/-! Source-row validity at the concrete storage and beginRun boundaries.
`InOrder` includes GroupOk, RowIn for group rows, and RowOn for sample rows.
Unlike a literal rowL predicate it remains meaningful after a group has begun
and for sample rows. Coefficient order and form envelopes remain separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes OnBytes.Means VerifiableInference.Desc

/-- Every stored source row is valid for its actual group or oracle. -/
abbrev StateRows (t : K12.T12) : Prop := InOrder t.st

/-- Adds source-row validity without changing the exported legacy equivalence.
The equivalence parameter can also be instantiated with a normalized view. -/
def RowsRel (E : K12.T12 → K12.T12 → Prop) (t t' : K12.T12) : Prop :=
  ShapeRel E t t' ∧ StateRows t ∧ StateRows t'

theorem rowsRel_refl (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E)
    {t : K12.T12} (hs : StateShape t) (ho : StateOrder t) (hr : StateRows t) :
    RowsRel E t t := ⟨shapeRel_refl E hrefl hs ho, hr, hr⟩

/-- The exact addRow guard already supplies RowIn; no circuit theorem or
Honest/ import is required to connect the run's guard to source validity. -/
theorem rowL_rows {S : Statement} {g : Nat} {row : Row}
    (h : Ground.ok (Ground.rowL S g row) = true) :
    ∃ G, S.groups[g]? = some G ∧ RowIn S G row := rowIn_of_rowL h

/-- RowL supplies Tensor.ok as well as RowIn. RowIn alone deliberately does
not include the dense-pair and 63-variable checks on terms. -/
theorem rowL_terms_ok {S : Statement} {g : Nat} {row : Row}
    (h : Ground.ok (Ground.rowL S g row) = true) :
    ∀ t ∈ row.terms.toList, t.v.ok = true := by
  obtain ⟨G, hG, _⟩ := rowL_rows h
  simp only [Ground.ok, Ground.rowL, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨_, _, _, ht, _, _, _, _⟩ := h
  rw [hG, has_some] at ht
  simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true] at ht
  intro t hm
  rw [Own.tensorInOrder_agrees]
  exact (ht t (Array.mem_toList_iff.mp hm)).1

/-- All three row ingredients used by the batch safety theorem are
established by the source's literal rowL guard. -/
theorem rowL_safe {S : Statement} {g : Nat} {row : Row}
    (h : Ground.ok (Ground.rowL S g row) = true) :
    RowShape S row ∧ OnBytes.Slice.ProxRun.OrderRow row := by
  obtain ⟨G, _, hi⟩ := rowL_rows h
  have hforms : ∀ f ∈ row.forms.toList,
      K12Shape.Safe (S.tableBits f.oracle .main) f.c := by
    intro f hf
    apply K12Shape.safe_of_fit
    rw [← Own.formFits_agrees]
    exact (hi.forms f hf).2
  refine ⟨fun f hf => (hforms f hf).1, ?_, fun f hf => (hforms f hf).2⟩
  intro t ht
  have hok := rowL_terms_ok h t ht
  rw [Own.tensorInOrder_agrees] at hok
  have ho := (Own.tensorInOrder_iff t.v).mp hok
  exact ⟨ho.2.2.2, ho.2.2.1⟩

/-- Row insertion re-establishes the complete stored-row invariant. -/
theorem addRow_rows {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {row : Row} (h : Ground.addRowP d g row = some d')
    (hi : InOrder d.st) : InOrder d'.st := (addRowP_keeps h hi).1

theorem addRows_rows {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {rows : List Row} (h : Ground.addRowsP d g rows = some d')
    (hi : InOrder d.st) : InOrder d'.st := addRowsP_keeps h hi

/-- The switch's G23--G29 guards are the same source-row validity check
as Ground.rowL. A successful addRowS needs no extra maker-validity premise. -/
theorem switch_addRow_guard {S S' : Statement} {g : Nat} {row : Row}
    (h : Tw.L9.addRowS S g row = .ok S') :
    Ground.ok (Ground.rowL S g row) = true ∧ S' = OnBytes.Slice.withRow S g row := by
  unfold Tw.L9.addRowS at h
  repeat' first | split at h | contradiction
  all_goals simp_all [Ground.ok, Ground.rowL, Ground.has, OnBytes.Slice.withRow]

theorem switch_addRow_rows {S S' : Statement} {g : Nat} {row : Row}
    (h : Tw.L9.addRowS S g row = .ok S') (hi : InOrder S) : InOrder S' := by
  obtain ⟨hc, rfl⟩ := switch_addRow_guard h
  obtain ⟨G, hG, hr⟩ := rowL_rows hc
  exact hi.withRow g G row hG hr

theorem switch_addRow_safe {S S' : Statement} {g : Nat} {row : Row}
    (h : Tw.L9.addRowS S g row = .ok S') :
    RowShape S row ∧ OnBytes.Slice.ProxRun.OrderRow row :=
  rowL_safe (switch_addRow_guard h).1

/-- The input list consumed by BAT/behind includes valid sample rows too. -/
theorem runRows_rows {t : K12.T12} (hi : StateRows t) {g : Nat} {G : Group}
    (hG : t.st.groups[g]? = some G) :
    ∀ r ∈ (OnBytes.Slice.runRows t.st G).toList, RowIn t.st G r :=
  hi.runRows g G hG

/-- Validity is transported to the statement AFTER beginRun, which is the
statement the actual batch reads. This is not an assumed output check. -/
theorem beginRun_rows {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} (hi : InOrder d.st)
    (hb : Ground.beginRunP d g = some (input, d')) :
    InOrder d'.st ∧ ∃ G, d'.st.groups[g]? = some G ∧
      d'.st.layout g = some input.layout ∧ GroupOk d'.st G ∧
      ∀ r ∈ input.rows.toList, RowIn d'.st G r := by
  refine ⟨beginRunP_keeps hb hi, ?_⟩
  obtain ⟨G, hG, he, hs⟩ := beginRunP_inv hb
  subst he
  rw [hs]
  let G' : Group := { G with inRun := true, rows := #[] }
  have hE := extends_begun d.st g G
  have hg := begun_group d.st g G hG
  have hok := hi.groups g G hG
  refine ⟨G', hg, ?_, hok.extends hE rfl rfl rfl rfl, ?_⟩
  · rw [layout_eq _ _ _ hg]
    congr 1
    exact layoutOf_extends hE hok rfl rfl rfl rfl
  · intro r hr
    exact RowIn.extends (G := G) hE (fun _ h => h) (hi.runRows g G hG r hr)

/-- Batching valid rows preserves the form envelope and order at a bounded
public layout width. The 63-bit premise is essential (see the obstruction).
Tensor.ok is precisely the numeric/dense-order part of the rowL term guard. -/
theorem batch_rows_safe {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} {chi : E} {row : GroupRow}
    (hi : InOrder d.st) (hb : Ground.beginRunP d g = some (input, d'))
    (ht : ∀ r ∈ input.rows.toList, ∀ t ∈ r.terms.toList,
      t.part = .main → t.v.ok = true)
    (hn : input.layout.k + input.layout.logEll ≤ 63)
    (hbatch : Own.batch d'.st g input chi = some row) :
    K12Shape.Safe (input.layout.k + input.layout.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, K12Shape.Safe (d'.st.tableBits k.oracle .main) k.c := by
  obtain ⟨_, G, hG, hL, hOk, hr⟩ := beginRun_rows hi hb
  have hmain := K12Shape.batch_safe hG hL hOk hr ht hn hbatch
  have hcomb : Bat.combine d'.st g input chi = some row :=
    (Own.batch_agrees _ _ _ _).trans hbatch
  have hterms : ∀ r ∈ input.rows.toList, ∀ t ∈ r.terms.toList,
      t.part = .main → Own.InOrder t.v :=
    fun r hr t ht' hp => ProofFile.Honest.K10.RowFit.own_of_ok (ht r hr t ht' hp)
  have hinv := ProofFile.Honest.K10.RowFit.combine_inv hG hL hOk hr hterms hcomb
  refine ⟨hmain, ?_⟩
  intro k hm
  obtain ⟨_, hcf, hord⟩ := hinv.1.2 k hm
  exact K12Shape.safe_of_fit (ProofFile.Honest.K10.RowFit.formFits_of hcf hord)

/-- FRONT also preserves the new source-validity conjuncts. -/
theorem front_rows_view (ft : Nat) (p : K12.P12) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (RowsRel SEquiv)
      ((K12.guardedProximityTestParts.front p).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  change ∃ out', (K12.guardedProximityTestParts.front p).decide t' rs gs = .ok out' ∧ _
  rw [front_decide_checks] at hd ⊢
  rw [← frontChecks_congr p hr.1.1 hr.1.2.1.2 hr.1.2.2.2]
  cases hcheck : frontChecks p t with
  | error e => simp [hcheck, Except.map] at hd
  | ok u =>
    simp only [hcheck, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

end FlashVerify.Lane.Prox.K12CoeffIndep
