import FlashVerify.Lane.Prox.K12ShapeOk

/-! Zero-padding API for CI. This supplies a normalized view; the old CI
FormShapeView (exact shape equality) intentionally is not asserted here.
Padding is at a declared width. An empty form fits even at unrelated widths,
so agreement at EVERY width would be false after adding a nonempty tensor.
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

/-- Templates may carry dense slices; multiplying their scalar by zero preserves
their shape and dense-pair order, while removing their semantic contribution. -/
def zeroPadding (templates : List Tensor) : Form :=
  { tensors := templates.map (·.scale zeroE) }

def zeroComplete (f : Form) (templates : List Tensor) : Form :=
  f.plus (zeroPadding templates)

theorem zeroPadding_shape (ts : List Tensor) :
    shape (zeroPadding ts) = shape ({ tensors := ts } : Form) := by
  exact shape_scale ({ tensors := ts } : Form) zeroE

theorem zeroPadding_order (ts : List Tensor)
    (ho : ∀ t ∈ ts, t.InOrder) : OrderForm (zeroPadding ts) := by
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  exact (ho t ht).scale zeroE

theorem zeroComplete_order {f : Form} (ho : OrderForm f) (ts : List Tensor)
    (ht : ∀ t ∈ ts, t.InOrder) : OrderForm (zeroComplete f ts) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact zeroPadding_order ts ht v hv
  · exact ho v hv

theorem zeroComplete_shapeOk {n : Nat} {f : Form} (hf : FormOk n (shape f))
    (ts : List Tensor) (ht : FormOk n (shape ({ tensors := ts } : Form))) :
    FormOk n (shape (zeroComplete f ts)) := by
  unfold zeroComplete
  rw [shape_plus, zeroPadding_shape]
  exact formOk_plus hf ht

section Values
variable {K : Type} [CommRing K] (rho : Model.Reading K)

theorem zeroPadding_value (ts : List Tensor) (j : Nat) :
    rho.val ((zeroPadding ts).entry j) = 0 := by
  rw [Form.entry_val]
  simp only [zeroPadding, List.map_map, Function.comp_def, Tensor.entry_scale, rho.zero, mul_zero]
  simp

theorem zeroComplete_value (f : Form) (ts : List Tensor) (j : Nat) :
    rho.val ((zeroComplete f ts).entry j) = rho.val (f.entry j) := by
  rw [zeroComplete, Form.entry_plus, zeroPadding_value, add_zero]

/-- The structural part of the normalized view retains the public validity
envelope, not the value-dependent list of present/omitted tensors. -/
def NormalizedDeltaView (n : Nat) (f g : Form) : Prop :=
  FormOk n (shape f) ∧ FormOk n (shape g) ∧
    ∀ j, rho.val (f.entry j) = rho.val (g.entry j)

theorem zeroComplete_view {n : Nat} {f : Form} (hf : FormOk n (shape f))
    (ts : List Tensor) (ht : FormOk n (shape ({ tensors := ts } : Form))) :
    NormalizedDeltaView rho n f (zeroComplete f ts) :=
  ⟨hf, zeroComplete_shapeOk hf ts ht, fun j => (zeroComplete_value rho f ts j).symm⟩

end Values

/-- Padding cannot change a form-fit outcome at its declared width, even if
the original form does not fit. It uses valid templates, not their count. -/
theorem zeroComplete_formFits (f : Form) (ts : List Tensor) (n : Nat)
    (ht : FormOk n (shape ({ tensors := ts } : Form)))
    (ho : ∀ t ∈ ts, t.InOrder) :
    Own.formFits (zeroComplete f ts) n = Own.formFits f n := by
  have hp : Own.formFits (zeroPadding ts) n = true := by
    rw [formFits_eq (zeroPadding_order ts ho), zeroPadding_shape]
    exact (formOk_iff _ _).mp ht
  unfold Own.formFits zeroComplete Form.plus at *
  dsimp only at *
  simp only [List.all_append, zeroPadding, List.nil_append, List.all_nil,
    Bool.and_true] at *
  rw [hp, Bool.true_and]

/-- The width qualification is necessary: adding a valid one-variable zero
tensor changes the empty form's outcome at the unrelated zero-variable width. -/
theorem zeroComplete_wrong_width :
    Own.formFits ({} : Form) 0 = true ∧
      Own.formFits (zeroComplete {} [Tensor.eq [zeroE]]) 0 = false := by
  decide +kernel

/-- Exact-shape CI views must be replaced: even zero padding is visible to
their old structural projection. -/
theorem zeroComplete_changes_exact_shape {f : Form} {ts : List Tensor} (ht : ts ≠ []) :
    shape (zeroComplete f ts) ≠ shape f := by
  intro he
  have hl := congrArg (fun s : FormShape => s.tensors.length) he
  have hz : ts.length = 0 := by
    simp only [shape, First.Shape.formSh, zeroComplete, zeroPadding, Form.plus,
      List.length_map, List.length_append] at hl
    omega
  exact ht (List.eq_nil_of_length_eq_zero hz)

end FlashVerify.Lane.Prox.K12Shape
