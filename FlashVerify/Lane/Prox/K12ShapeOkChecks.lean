import FlashVerify.Lane.Prox.K12ShapeOkMakers
import FlashVerify.Lane.Prox.K12ShapeNormalize
import FlashVerify.Lane.Prox.K12ShapeG28

/-! Complete form guards from omission-tolerant invariants. The non-form
metadata read by G28 and foldRowFits remains explicit: it is public numeric
data and is not implied by an invariant on c alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm OrderRow)
open VerifiableInference.Desc.First.Shape

structure FoldShapeOk (ell ellZk : Nat) (tb : Nat → Nat) (F : FoldShape)
    (row : Sh.GroupMk) : Prop where
  main : FormOk (F.layout.k + ceilLog2 ell) row.c
  mask : row.d = ellZk * 2 ^ F.layout.h
  kept : ∀ k ∈ row.kept,
    (match F.layout.members.idxOf? k.1 with
      | some i => F.layout.kept.getD i false
      | none => false) = true ∧ FormOk (tb k.1) k.2

theorem foldRowFitsS_of_shapeOk {ell ellZk : Nat} {tb : Nat → Nat}
    {F : FoldShape} {row : Sh.GroupMk} (h : FoldShapeOk ell ellZk tb F row) :
    foldRowFitsS ell ellZk tb F row = true := by
  change First.Shape.foldRowFitsS ell ellZk tb F row = true
  unfold First.Shape.foldRowFitsS
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨(formOk_iff _ _).mp h.main, h.mask⟩, ?_⟩
  intro k hk
  exact ⟨(h.kept k hk).1, (formOk_iff _ _).mp (h.kept k hk).2⟩

theorem foldRowFits_of_shapeOk {S : Statement} {F : FoldShape} {row : GroupRow}
    (h : FoldShapeOk (S.codes.base.getD F.code default).ell
      (S.codes.mask.getD F.maskCode default).ell (S.tableBits · .main) F (Sh.groupMk row))
    (ho : Sh.OrderG row) : Own.foldRowFits S F row = true := by
  rw [foldRowFits_eq ho]
  exact foldRowFitsS_of_shapeOk h

/-- With valid form envelopes, only public mask-length and kept-membership
metadata remains. These clauses may be false; no count of tensors is read. -/
theorem foldRowFits_decided {S : Statement} {F : FoldShape} {row : GroupRow}
    (hm : FormOk (F.layout.k + ceilLog2 (S.codes.base.getD F.code default).ell)
      (shape row.c))
    (hk : ∀ k ∈ row.kept.toList, FormOk (S.tableBits k.oracle .main) (shape k.c))
    (ho : Sh.OrderG row) :
    Own.foldRowFits S F row =
      (row.d.size == (S.codes.mask.getD F.maskCode default).ell * 2 ^ F.layout.h &&
        row.kept.all fun f => match F.layout.members.idxOf? f.oracle with
          | some i => F.layout.kept.getD i false
          | none => false) := by
  have hm' := safe_fit ⟨hm, ho.1⟩
  unfold Own.foldRowFits
  dsimp only
  rw [hm', Bool.true_and]
  congr 1
  rw [← Array.all_toList, ← Array.all_toList]
  apply all_congr_mem
  intro k hmem
  rw [safe_fit ⟨hk k hmem, ho.2 k hmem⟩, Bool.and_true]
  rfl

def G28ShapeOk (S : Statement) (G : Group) (row : Row) : Prop :=
  ∀ f ∈ row.forms.toList,
    Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0 = true ∧
      FormOk (S.tableBits f.oracle .main) (shape f.c)

theorem g28_of_shapeOk {S : Statement} {G : Group} {row : Row}
    (h : G28ShapeOk S G row) (ho : OrderRow row) : g28 S G row = true := by
  unfold g28
  rw [← Array.all_toList, List.all_eq_true]
  intro f hf
  rw [Bool.and_eq_true]
  refine ⟨(h f hf).1, ?_⟩
  rw [formFits_eq (ho.2 f hf)]
  exact (formOk_iff _ _).mp (h f hf).2

/-- With form validity, G28 depends only on places/membership/table dimensions. -/
theorem g28_decided {S : Statement} {G : Group} {row : Row}
    (hm : ∀ f ∈ row.forms.toList, FormOk (S.tableBits f.oracle .main) (shape f.c))
    (ho : OrderRow row) :
    g28 S G row = row.forms.all (fun f =>
      Own.placeFits S G f.oracle .main (S.tableBits f.oracle .main) 0) := by
  unfold g28
  rw [← Array.all_toList, ← Array.all_toList]
  apply all_congr_mem
  intro f hf
  rw [safe_fit ⟨hm f hf, ho.2 f hf⟩, Bool.and_true]

/-- Every stored main form can be completed independently, without changing
the switch's complete G28 form guard, including its place/membership clauses. -/
theorem zeroComplete_g28 (S : Statement) (G : Group) (row : Row)
    (templates : Nat → List Tensor)
    (ht : ∀ f ∈ row.forms.toList,
      FormOk (S.tableBits f.oracle .main)
        (shape ({ tensors := templates f.oracle } : Form)))
    (ho : ∀ f ∈ row.forms.toList, ∀ t ∈ templates f.oracle, t.InOrder) :
    g28 S G { row with forms := row.forms.map fun f =>
      { f with c := zeroComplete f.c (templates f.oracle) } } = g28 S G row := by
  unfold g28
  dsimp only
  rw [← Array.all_toList, Array.toList_map, List.all_map, ← Array.all_toList]
  apply all_congr_mem
  intro f hf
  dsimp only [Function.comp_apply]
  rw [zeroComplete_formFits f.c (templates f.oracle) _ (ht f hf) (ho f hf)]

theorem zeroComplete_foldRowFits (S : Statement) (F : FoldShape) (row : GroupRow)
    (ts : List Tensor)
    (ht : FormOk (F.layout.k + ceilLog2 (S.codes.base.getD F.code default).ell)
      (shape ({ tensors := ts } : Form))) (ho : ∀ t ∈ ts, t.InOrder) :
    Own.foldRowFits S F { row with c := zeroComplete row.c ts } =
      Own.foldRowFits S F row := by
  unfold Own.foldRowFits
  dsimp only
  rw [zeroComplete_formFits row.c ts _ ht ho]

/-- Padding preserves BASE's form guard when the entering form and templates
are valid at the planned pre-fix width. This handles dense templates too. -/
theorem zeroComplete_base_formFits {n : Nat} {f : Form} (hf : Safe (n + 1) f)
    (ts : List Tensor) (ht : Safe (n + 1) ({ tensors := ts } : Form)) :
    Own.formFits ((zeroComplete f ts).fixLow [zeroE]) n =
      Own.formFits (f.fixLow [zeroE]) n := by
  have hs : Safe (n + 1) (zeroComplete f ts) :=
    ⟨zeroComplete_shapeOk hf.1 ts ht.1, zeroComplete_order hf.2 ts ht.2⟩
  have h1 := safe_fit (safe_fixLow hs [zeroE] oneE (by simp))
  have h2 := safe_fit (safe_fixLow hf [zeroE] oneE (by simp))
  simpa using h1.trans h2.symm

section Values
variable {K : Type} [CommRing K] (rho : Model.Reading K)

/-- The normalized nonterminal view is closed under the actual fold maker,
with the public coordinate bound and the separate order invariant. -/
theorem normalizedView_fixLow {n : Nat} {f f' : Form}
    (h : NormalizedDeltaView rho n f f') (ho : OrderForm f) (ho' : OrderForm f')
    (g : List E) (x : E) (hg : g.length ≤ n) :
    NormalizedDeltaView rho (n - g.length) (f.fixLow g x) (f'.fixLow g x) := by
  have hs := safe_fixLow ⟨h.1, ho⟩ g x hg
  have hs' := safe_fixLow ⟨h.2.1, ho'⟩ g x hg
  refine ⟨hs.1, hs'.1, ?_⟩
  have hf : ∀ v ∈ f.tensors, g.length ≤ v.vars ∧ v.InOrder := by
    intro v hv
    have hn := (h.1.tensors (tensorSh v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
    change v.vars = n at hn
    refine ⟨?_, ho v hv⟩
    rw [hn]; exact hg
  have hf' : ∀ v ∈ f'.tensors, g.length ≤ v.vars ∧ v.InOrder := by
    intro v hv
    have hn := (h.2.1.tensors (tensorSh v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
    change v.vars = n at hn
    refine ⟨?_, ho' v hv⟩
    rw [hn]; exact hg
  intro j
  rw [Form.fixLow_val rho f g x hf, Form.fixLow_val rho f' g x hf']
  rw [show (fun j => rho.val (f.entry j)) = (fun j => rho.val (f'.entry j))
    from funext h.2.2]

theorem zeroComplete_fold_view {n : Nat} {f : Form} (hf : Safe n f)
    (ts : List Tensor) (ht : Safe n ({ tensors := ts } : Form))
    (g : List E) (x : E) (hg : g.length ≤ n) :
    NormalizedDeltaView rho (n - g.length) (f.fixLow g x)
      ((zeroComplete f ts).fixLow g x) :=
  normalizedView_fixLow rho (zeroComplete_view rho hf.1 ts ht.1) hf.2
    (zeroComplete_order hf.2 ts ht.2) g x hg

end Values

end FlashVerify.Lane.Prox.K12Shape

namespace FlashVerify.Lane.Prox.K12BaseValue
open OnBytes VerifiableInference.Desc
open FlashVerify.Lane.Prox.K12Shape

/-- Concrete replacement for BV's exact ShapeLemma: the BASE envelope is
on the post-fix shape, and coefficient order is an independent producer fact. -/
structure ShapeOkLemma (plan : ShapePlan) (idx : Nat) (c : Form) (vars : Nat) : Prop where
  width : plan idx = vars
  order : OnBytes.Slice.ProxRun.OrderForm c
  valid : ShapeOk plan idx ((shape c).fixLow 1)

theorem formFits_of_shapeOk {plan : ShapePlan} {idx vars : Nat} {c : Form}
    (h : ShapeOkLemma plan idx c vars) :
    Own.formFits (c.fixLow [zeroE]) vars = true := by
  rw [← h.width]
  exact base_formFits_of_shapeOk h.valid h.order

end FlashVerify.Lane.Prox.K12BaseValue
