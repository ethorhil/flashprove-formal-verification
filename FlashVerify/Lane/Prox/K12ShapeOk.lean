import FlashVerify.Lane.Prox.K12Shape
import OnBytes.Slice.BlkTensCut

/-! K12-6S, contract 18: a validity envelope, rather than an exact tensor list.
There is deliberately no tensor-count bound. The numeric conditions are on
every PRESENT tensor; coefficient order remains a separate producer invariant.
The plan is an indexed list of variable counts, never a list read from live forms.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm)
open VerifiableInference.Desc.First.Shape

/-- All numeric conditions read by formFits, without any tensor-count condition. -/
structure TensorOk (vars : Nat) (t : TensorShape) : Prop where
  dimension : t.pairs = vars
  small : t.pairs ≤ 63
  slice : t.denseVars = [] ∨ t.first + 2 ^ t.denseVars.length ≤ t.values
  distinct : t.denseVars.Nodup

structure FormOk (vars : Nat) (f : FormShape) : Prop where
  tensors : ∀ t ∈ f.tensors, TensorOk vars t
  entries : ∀ e ∈ f.entries, e < 2 ^ vars

abbrev ShapePlan := Nat → Nat
def ShapeOk (plan : ShapePlan) (i : Nat) (f : FormShape) : Prop := FormOk (plan i) f

theorem tensorOk_iff (vars : Nat) (t : TensorShape) :
    TensorOk vars t ↔ (t.pairs == vars && tensorOrderS t) = true := by
  have hi : t.denseVars.isEmpty = true ↔ t.denseVars = [] := by
    cases t.denseVars <;> simp
  simp only [tensorOrderS, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, hi]
  exact ⟨fun h => ⟨h.dimension, ⟨⟨h.small, h.slice⟩, h.distinct⟩⟩,
    fun ⟨hd, ⟨⟨hn, hs⟩, ho⟩⟩ => ⟨hd, hn, hs, ho⟩⟩

theorem formOk_iff (vars : Nat) (f : FormShape) :
    FormOk vars f ↔ formFitsS f vars = true := by
  change FormOk vars f ↔ First.Shape.formFitsS f vars = true
  simp only [First.Shape.formFitsS, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, h.entries⟩
    simpa only [Bool.and_eq_true] using (tensorOk_iff vars t).mp (h.tensors t ht)
  · rintro ⟨ht, he⟩
    refine ⟨fun t hm => (tensorOk_iff vars t).mpr ?_, he⟩
    simpa only [Bool.and_eq_true] using ht t hm

/-- The order-aware API for K12-BV. No universal arbitrary-form equality is assumed. -/
theorem formFits_of_shapeOk {plan : ShapePlan} {i : Nat} {f : Form}
    (hs : ShapeOk plan i (shape f)) (ho : OrderForm f) :
    Own.formFits f (plan i) = true := by
  rw [formFits_eq ho]
  exact (formOk_iff _ _).mp hs

theorem base_formFits_of_shapeOk {plan : ShapePlan} {i : Nat} {f : Form}
    (hs : ShapeOk plan i ((shape f).fixLow 1)) (ho : OrderForm f) :
    Own.formFits (f.fixLow [zeroE]) (plan i) = true := by
  rw [base_formFits_eq ho]
  exact (formOk_iff _ _).mp hs

/-- Tensor or entry omission is harmless, including arbitrary duplicates in the survivor list. -/
theorem formOk_subset {n : Nat} {a b : FormShape} (h : FormOk n b)
    (ht : ∀ t ∈ a.tensors, t ∈ b.tensors) (he : ∀ e ∈ a.entries, e ∈ b.entries) :
    FormOk n a :=
  ⟨fun t hm => h.tensors t (ht t hm), fun e hm => h.entries e (he e hm)⟩

theorem formOk_empty (n : Nat) : FormOk n ⟨[], []⟩ := by
  constructor <;> intro _ h <;> cases h

theorem formOk_plus {n : Nat} {a b : FormShape} (ha : FormOk n a) (hb : FormOk n b) :
    FormOk n (a.plus b) := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hb.tensors t ht
    · exact ha.tensors t ht
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hb.entries e he
    · exact ha.entries e he

theorem formOk_scale {n : Nat} {f : Form} (h : FormOk n (shape f)) (x : E) :
    FormOk n (shape (f.scale x)) := by rw [shape_scale]; exact h

theorem formOk_plain_tensor {n : Nat} {t : Tensor} (hd : t.vars = n)
    (hp : t.denseVars = []) (hn : n ≤ 63) :
    FormOk n (shape (Form.ofTensor t)) := by
  refine ⟨?_, fun _ h => nomatch h⟩
  intro u hu
  rw [List.mem_singleton.mp hu]
  refine ⟨hd, ?_, Or.inl hp, ?_⟩
  · change t.vars ≤ 63
    rw [hd]; exact hn
  · change t.denseVars.Nodup
    rw [hp]; exact List.nodup_nil

/-- This is the previously obstructed maker: any seed values, any partial cut,
any number of surviving summands. No successful form check is used. -/
theorem tensorBelow_shapeOk (t : Tensor) (hp : t.denseVars = [])
    (start count len : Nat) (out : List Tensor)
    (h : tensorBelow t start count len = some out) (hn : t.vars ≤ 63) :
    ∀ u ∈ out, FormOk t.vars (shape (Form.ofTensor u)) ∧
      OrderForm (Form.ofTensor u) := by
  intro u hu
  obtain ⟨hd, hp'⟩ := OnBytes.Slice.tensorBelow_shape_at t hp start count len out h u hu
  refine ⟨formOk_plain_tensor hd hp' hn, ?_⟩
  intro v hv
  rw [List.mem_singleton.mp hv]
  exact OnBytes.Slice.ProxRun.inOrder_of_plain hp'

/-- Both forms pass at the PLANNED width, regardless of how many tensors survive. -/
theorem formFits_congr_shapeOk {plan : ShapePlan} {i : Nat} {f g : Form}
    (hf : ShapeOk plan i (shape f)) (hg : ShapeOk plan i (shape g))
    (of : OrderForm f) (og : OrderForm g) :
    Own.formFits f (plan i) = Own.formFits g (plan i) :=
  (formFits_of_shapeOk hf of).trans (formFits_of_shapeOk hg og).symm

end FlashVerify.Lane.Prox.K12Shape
