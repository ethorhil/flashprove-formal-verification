import FlashVerify.Lane.Prox.K12View
import FlashVerify.Lane.Prox.K12ShapeOkViews

/-! The omission-tolerant width invariant at every stored Form slot.
Widths are bound to the actual oracle or the pending layout/code, never inferred
from a live tensor. The reviewed exact-shape view remains available unchanged;
`WidthView` is the omission-tolerant form relation for its replacement.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

namespace FlashVerify.Lane.Prox.K12CoeffIndep
open OnBytes VerifiableInference.Desc

/-- Public-width version of SameDeltaView; unlike the legacy exact-shape relation,
it permits omitted zero summands. Order is deliberately a separate conjunct. -/
abbrev WidthView (n : Nat) (a b : Form) : Prop :=
  K12Shape.NormalizedDeltaView Model.Reading.gl n a b

def RowShape (S : Statement) (r : Row) : Prop :=
  ∀ f ∈ r.forms.toList,
    K12Shape.ShapeOk (fun o => S.tableBits o .main) f.oracle (K12Shape.shape f.c)

def KeptShape (S : Statement) (ks : Array KeptForm) : Prop :=
  ∀ k ∈ ks.toList,
    K12Shape.ShapeOk (fun o => S.tableBits o .main) k.oracle (K12Shape.shape k.c)

/-- ShapeOk at all stored Form slots, including oracle samples and pending claims.
This predicate does not claim validity of non-Form summands, group membership,
or the layout. Those are distinct `RowIn`/`GroupOk` obligations of batching. -/
def StateShape (t : K12.T12) : Prop :=
  (∀ g ∈ t.st.groups.toList, ∀ r ∈ g.rows.toList, RowShape t.st r) ∧
  (∀ o ∈ t.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape t.st r) ∧
  match t.pass with
  | .nothing | .switched _ _ _ => True
  | .claim r L =>
      K12Shape.FormOk (L.k + L.logEll) (K12Shape.shape r.c) ∧ KeptShape t.st r.kept
  | .single r _ =>
      K12Shape.FormOk (t.st.codes.base.getD r.code default).logEll
        (K12Shape.shape r.c) ∧ KeptShape t.st r.kept

/-- Invariants are conjuncts of the transport relation, not of the equivalence.
This works with either the legacy view or any omission-tolerant state equivalence. -/
def ShapeRel (E : K12.T12 → K12.T12 → Prop) (t t' : K12.T12) : Prop :=
  E t t' ∧ (StateShape t ∧ StateOrder t) ∧ (StateShape t' ∧ StateOrder t')

theorem shapeRel_refl (E : K12.T12 → K12.T12 → Prop) (hrefl : Reflexive E)
    {t : K12.T12} (hs : StateShape t) (ho : StateOrder t) : ShapeRel E t t :=
  ⟨hrefl t, ⟨hs, ho⟩, ⟨hs, ho⟩⟩

theorem widthView_of_exact {n : Nat} {f g : Form} (h : SameDeltaView f g)
    (hf : K12Shape.FormOk n (K12Shape.shape f))
    (hg : K12Shape.FormOk n (K12Shape.shape g)) : WidthView n f g :=
  ⟨hf, hg, h.2⟩

theorem widthView_zeroComplete {n : Nat} {f : Form}
    (hf : K12Shape.FormOk n (K12Shape.shape f)) (ts : List Tensor)
    (ht : K12Shape.FormOk n (K12Shape.shape ({ tensors := ts } : Form))) :
    WidthView n f (K12Shape.zeroComplete f ts) :=
  K12Shape.zeroComplete_view Model.Reading.gl hf ts ht

/-- Omission-tolerant BASE bridge: equal Delta values give equal raw dense
arrays after fixing the last row bit. No exact shape or tensor count is used. -/
theorem widthView_base_dense {n : Nat} {f g : Form} (h : WidthView (n + 1) f g)
    (ho : StoreOrder f) (ho' : StoreOrder g) :
    K12.dense (f.fixLow [zeroE]) n = K12.dense (g.fixLow [zeroE]) n := by
  have hf : WidthView n (f.fixLow [zeroE]) (g.fixLow [zeroE]) := by
    simpa using K12Shape.normalizedView_fixLow Model.Reading.gl h ho ho'
      [zeroE] oneE (by simp)
  apply dense_congr_of_delta hf.2.2 n
  · intro v hv
    exact (hf.1.tensors (First.Shape.tensorSh v)
      (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
  · intro v hv
    exact (hf.2.1.tensors (First.Shape.tensorSh v)
      (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension

theorem widthView_base_formFits {n : Nat} {f g : Form} (h : WidthView (n + 1) f g)
    (ho : StoreOrder f) (ho' : StoreOrder g) :
    Own.formFits (f.fixLow [zeroE]) n = Own.formFits (g.fixLow [zeroE]) n := by
  have hf : WidthView n (f.fixLow [zeroE]) (g.fixLow [zeroE]) := by
    simpa using K12Shape.normalizedView_fixLow Model.Reading.gl h ho ho'
      [zeroE] oneE (by simp)
  exact K12Shape.normalizedView_formFits Model.Reading.gl hf
    (K12Shape.order_fixLow ho [zeroE] oneE) (K12Shape.order_fixLow ho' [zeroE] oneE)

theorem claimAt_widthView (K : Codes) (cur : Params.IoppStage) (row : GroupRow)
    (code : Code) (hcode : K.base[cur.code]? = some code) {c' : Form}
    (h : WidthView (ceilLog2 code.ell + 1) row.c c')
    (ho : StoreOrder row.c) (ho' : StoreOrder c') :
    K12.claimAt K cur row = K12.claimAt K cur { row with c := c' } := by
  have hd := widthView_base_dense h ho ho'
  simp only [K12.claimAt, hcode, bind, Option.bind, pure, hd]

/-- The exact missing dimensional premise in the earlier insertion obstruction
now follows from the oracle-bound envelope. -/
theorem rowShape_insert_bound {S : Statement} {r : Row} (hs : RowShape S r)
    {f : MainForm} (hf : f ∈ r.forms.toList) {v : Tensor} (hv : v ∈ f.c.tensors) :
    S.rowBits f.oracle .main ≤ v.vars := by
  have hd := ((hs f hf).tensors (First.Shape.tensorSh v)
    (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
  change v.vars = S.tableBits f.oracle .main at hd
  rw [hd]
  exact Nat.le_add_right _ _

/-- FRONT leaves the state unchanged, so any extra concrete shape invariant is preserved. -/
theorem front_shape_view (ft : Nat) (p : K12.P12) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (ShapeRel SEquiv)
      ((K12.guardedProximityTestParts.front p).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs out hd
  change (K12.guardedProximityTestParts.front p).decide t rs gs = .ok out at hd
  change ∃ out', (K12.guardedProximityTestParts.front p).decide t' rs gs = .ok out' ∧ _
  rw [front_decide_checks] at hd ⊢
  rw [← frontChecks_congr p hr.1 hr.2.1.2 hr.2.2.2]
  cases hcheck : frontChecks p t with
  | error e => simp [hcheck, Except.map] at hd
  | ok u =>
    simp only [hcheck, Except.map, Except.ok.injEq] at hd
    subst out
    exact ⟨t', rfl, hr⟩

end FlashVerify.Lane.Prox.K12CoeffIndep
