import FlashVerify.Lane.Prox.K12ShapeOkChecks

/-! Congruences for CI's normalized view, indexed by the public width.
Coefficient order is supplied separately, as required by contract 18. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm)
open VerifiableInference.Desc.First.Shape
variable {K : Type} [CommRing K] (rho : Model.Reading K)

theorem normalizedView_refl {n : Nat} {f : Form} (h : FormOk n (shape f)) :
    NormalizedDeltaView rho n f f := ⟨h, h, fun _ => rfl⟩

theorem normalizedView_symm {n : Nat} {f g : Form}
    (h : NormalizedDeltaView rho n f g) : NormalizedDeltaView rho n g f :=
  ⟨h.2.1, h.1, fun j => (h.2.2 j).symm⟩

theorem normalizedView_trans {n : Nat} {f g h : Form}
    (a : NormalizedDeltaView rho n f g) (b : NormalizedDeltaView rho n g h) :
    NormalizedDeltaView rho n f h := ⟨a.1, b.2.1, fun j => (a.2.2 j).trans (b.2.2 j)⟩

theorem normalizedView_scale {n : Nat} {f g : Form}
    (h : NormalizedDeltaView rho n f g) (x : E) :
    NormalizedDeltaView rho n (f.scale x) (g.scale x) := by
  refine ⟨formOk_scale h.1 x, formOk_scale h.2.1 x, ?_⟩
  intro j
  rw [Form.entry_scale rho, Form.entry_scale rho, h.2.2 j]

theorem normalizedView_plus {n : Nat} {f f' g g' : Form}
    (hf : NormalizedDeltaView rho n f f') (hg : NormalizedDeltaView rho n g g') :
    NormalizedDeltaView rho n (f.plus g) (f'.plus g') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shape_plus]; exact formOk_plus hf.1 hg.1
  · rw [shape_plus]; exact formOk_plus hf.2.1 hg.2.1
  · intro j
    rw [Form.entry_plus rho, Form.entry_plus rho, hf.2.2 j, hg.2.2 j]

theorem normalizedView_addForm {n : Nat} {f f' g g' : Form}
    (hf : NormalizedDeltaView rho n f f') (hg : NormalizedDeltaView rho n g g') (x : E) :
    NormalizedDeltaView rho n (f.addForm g x) (f'.addForm g' x) :=
  normalizedView_plus rho hf (normalizedView_scale rho hg x)

theorem normalizedView_insertChoice {n : Nat} {f f' : Form}
    (h : NormalizedDeltaView rho n f f') (ho : OrderForm f) (ho' : OrderForm f')
    (pos count value : Nat) (hp : pos ≤ n) (hn : n + count ≤ 63) :
    NormalizedDeltaView rho (n + count) (f.insertChoice pos count value)
      (f'.insertChoice pos count value) := by
  have hs := safe_insertChoice ⟨h.1, ho⟩ pos count value hp hn
  have hs' := safe_insertChoice ⟨h.2.1, ho'⟩ pos count value hp hn
  refine ⟨hs.1, hs'.1, ?_⟩
  have hd : ∀ v ∈ f.tensors, pos ≤ v.vars := by
    intro v hv
    have he := (h.1.tensors (tensorSh v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
    change v.vars = n at he
    rw [he]; exact hp
  have hd' : ∀ v ∈ f'.tensors, pos ≤ v.vars := by
    intro v hv
    have he := (h.2.1.tensors (tensorSh v) (List.mem_map.mpr ⟨v, hv, rfl⟩)).dimension
    change v.vars = n at he
    rw [he]; exact hp
  intro j
  rw [Form.entry_insertChoice rho f pos count value j hd,
    Form.entry_insertChoice rho f' pos count value j hd', h.2.2]

/-- Check agreement under the normalized view uses order, not equal tensor lists. -/
theorem normalizedView_formFits {n : Nat} {f g : Form}
    (h : NormalizedDeltaView rho n f g) (ho : OrderForm f) (ho' : OrderForm g) :
    Own.formFits f n = Own.formFits g n := by
  exact (safe_fit ⟨h.1, ho⟩).trans (safe_fit ⟨h.2.1, ho'⟩).symm

end FlashVerify.Lane.Prox.K12Shape
