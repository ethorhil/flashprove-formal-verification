import FlashVerify.Lane.Prox.K12PlanBounds

/-! Discharge the maker's numeric preconditions from the collected invariant.
These are maker lemmas, not claims that the whole K12 part transports states.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes OnBytes.Means VerifiableInference.Desc

theorem rowBounds_terms_ok {S : Statement} {r : Row}
    (hb : RowBounds S r) (ho : OnBytes.Slice.ProxRun.OrderRow r) :
    ∀ t ∈ r.terms.toList, t.v.ok = true := by
  intro t ht
  have hs := hb.1 t ht
  have hord := ho.1 t ht
  rw [Own.tensorInOrder_agrees]
  exact (Own.tensorInOrder_iff _).mpr ⟨hs.small, hs.slice, hord.2, hs.distinct⟩

/-- RunInput contains exactly these two storage classes. This generic
provenance lemma covers both BAT and the unguarded behind-batch. -/
theorem runRows_forall {P : Row → Prop} {S : Statement} {g : Nat} {G : Group}
    (hG : S.groups[g]? = some G)
    (hg : ∀ G ∈ S.groups.toList, ∀ r ∈ G.rows.toList, P r)
    (ho : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, P r) :
    ∀ r ∈ (OnBytes.Slice.runRows S G).toList, P r := by
  intro r hr
  unfold OnBytes.Slice.runRows at hr
  simp only [Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter] at hr
  rcases hr with (hr | hr) | hr
  · exact hg G (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG)) r hr.1
  · rw [← Array.foldl_toList] at hr
    rcases mem_samples S r _ _ hr with hr | ⟨o, _, x, hx, hr⟩
    · cases hr
    · exact ho x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx)) r hr
  · exact hg G (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hG)) r hr.1

theorem runRows_terms_ok {t : K12.T12} (hb : StateBounds t) (ho : StateOrder t)
    {g : Nat} {G : Group} (hG : t.st.groups[g]? = some G) :
    ∀ r ∈ (OnBytes.Slice.runRows t.st G).toList,
      ∀ term ∈ r.terms.toList, term.v.ok = true := by
  apply runRows_forall (P := fun r => ∀ term ∈ r.terms.toList, term.v.ok = true) hG
  · intro G hG r hr
    exact rowBounds_terms_ok (hb.2.2.1 G hG r hr) (ho.1 G hG r hr)
  · intro o ho' r hr
    exact rowBounds_terms_ok (hb.2.2.2 o ho' r hr) (ho.2.1 o ho' r hr)

/-- No extra width or term-slice premise remains at a batch checkpoint.
StateBounds attaches the public layout budget to the actual input, and
RowsRel supplies RowIn, GroupOk, ShapeOk and coefficient order. -/
theorem batch_checkpoint_safe {plan : List Fmt.M1.Stage}
    {E : K12.T12 → K12.T12 → Prop} {t t' : K12.T12} (h : PlanRel plan E t t')
    {d d' : _root_.Desc.Plain.DState Unit} (hst : d.st = t.st)
    {g : Nat} {input : RunInput} {chi : OnBytes.E} {row : GroupRow}
    (hb : Ground.beginRunP d g = some (input, d'))
    (hbatch : Own.batch d'.st g input chi = some row) :
    K12Shape.Safe (input.layout.k + input.layout.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, K12Shape.Safe (d'.st.tableBits k.oracle .main) k.c := by
  have hi : InOrder d.st := hst ▸ h.2.1.2.1
  obtain ⟨G, hG, he, _⟩ := beginRunP_inv hb
  have hL : d.st.layout g = some input.layout := by
    rw [he]
    exact layout_eq d.st g G hG
  have hn := h.2.2.1.2.1 g input.layout (hst ▸ hL)
  have ht : ∀ r ∈ input.rows.toList, ∀ term ∈ r.terms.toList,
      term.part = .main → term.v.ok = true := by
    rw [he]
    intro r hr term ht _
    exact runRows_terms_ok h.2.2.1 h.2.1.1.2.1.2 (hst ▸ hG) r
      (by simpa only [hst] using hr) term ht
  exact batch_rows_safe hi hb ht hn.1 hbatch

/-- Omission-tolerant form view with the producer order attached. -/
def BoundedFormView (n : Nat) (f f' : Form) : Prop :=
  WidthView n f f' ∧ StoreOrder f ∧ StoreOrder f'

theorem boundedFormView_scale {n : Nat} {f f' : Form}
    (h : BoundedFormView n f f') (x : OnBytes.E) :
    BoundedFormView n (f.scale x) (f'.scale x) :=
  ⟨K12Shape.normalizedView_scale Model.Reading.gl h.1 x,
    OnBytes.Slice.ProxRun.orderForm_scale h.2.1 x,
    OnBytes.Slice.ProxRun.orderForm_scale h.2.2 x⟩

theorem boundedFormView_plus {n : Nat} {f f' g g' : Form}
    (hf : BoundedFormView n f f') (hg : BoundedFormView n g g') :
    BoundedFormView n (f.plus g) (f'.plus g') :=
  ⟨K12Shape.normalizedView_plus Model.Reading.gl hf.1 hg.1,
    (K12Shape.safe_plus ⟨hf.1.1, hf.2.1⟩ ⟨hg.1.1, hg.2.1⟩).2,
    (K12Shape.safe_plus ⟨hf.1.2.1, hf.2.2⟩ ⟨hg.1.2.1, hg.2.2⟩).2⟩

theorem boundedFormView_fixLow {n : Nat} {f f' : Form}
    (h : BoundedFormView n f f') (gamma : List OnBytes.E) (eps : OnBytes.E)
    (hg : gamma.length ≤ n) :
    BoundedFormView (n - gamma.length) (f.fixLow gamma eps) (f'.fixLow gamma eps) :=
  ⟨K12Shape.normalizedView_fixLow Model.Reading.gl h.1 h.2.1 h.2.2 gamma eps hg,
    K12Shape.order_fixLow h.2.1 gamma eps, K12Shape.order_fixLow h.2.2 gamma eps⟩

theorem boundedFormView_insertChoice {n : Nat} {f f' : Form}
    (h : BoundedFormView n f f') (pos count value : Nat)
    (hp : pos ≤ n) (hn : n + count ≤ 63) :
    BoundedFormView (n + count) (f.insertChoice pos count value)
      (f'.insertChoice pos count value) :=
  ⟨K12Shape.normalizedView_insertChoice Model.Reading.gl h.1 h.2.1 h.2.2
      pos count value hp hn,
    (K12Shape.safe_insertChoice ⟨h.1.1, h.2.1⟩ pos count value hp hn).2,
    (K12Shape.safe_insertChoice ⟨h.1.2.1, h.2.2⟩ pos count value hp hn).2⟩

/-- Both unchecked switchLift insertions use the same collected numeric budget. -/
theorem boundedFormView_switchLift {n : Nat} {f f' : Form}
    (h : BoundedFormView n f f') (cut : RowCut) (rb tb : Nat)
    (hc : cut.bits ≤ n) (hd : n + (rb - cut.bits) ≤ tb) (hn : tb ≤ 63) :
    BoundedFormView tb (switchLift f n cut rb tb) (switchLift f' n cut rb tb) := by
  have h1 := boundedFormView_insertChoice h cut.bits (rb - cut.bits)
    (cut.firstRow / 2 ^ cut.bits) hc (by omega)
  have h2 := boundedFormView_insertChoice h1 (n + (rb - cut.bits))
    (tb - (n + (rb - cut.bits))) 0 (by omega) (by omega)
  have he : n + (rb - cut.bits) + (tb - (n + (rb - cut.bits))) = tb := by omega
  simpa only [switchLift, he] using h2

end FlashVerify.Lane.Prox.K12CoeffIndep
