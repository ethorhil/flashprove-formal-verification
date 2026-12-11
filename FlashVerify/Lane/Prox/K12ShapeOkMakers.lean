import FlashVerify.Lane.Prox.K12ShapeOk
import Johnson.Desc.K2.Honest.Returns.FixLowFits
import Johnson.Desc.K2.Honest.Returns.FormFit

/-! Numeric validity and coefficient order through the form-valued makers.
These lemmas derive output checks from producer invariants, rather than using
the acceptance of those output checks as a premise. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc
open OnBytes.Slice.ProxRun (OrderForm)
open VerifiableInference.Desc.First.Shape

def Safe (n : Nat) (f : Form) : Prop := FormOk n (shape f) ∧ OrderForm f

theorem safe_of_fit {n : Nat} {f : Form} (h : Own.formFits f n = true) : Safe n f := by
  have ho : OrderForm f := by
    obtain ⟨ht, _⟩ := (Own.formFits_iff _ _).mp h
    intro t hm
    exact ⟨(ht t hm).2.2.2.2, (ht t hm).2.2.2.1⟩
  refine ⟨(formOk_iff _ _).mpr ?_, ho⟩
  rwa [← formFits_eq ho]

theorem safe_fit {n : Nat} {f : Form} (h : Safe n f) : Own.formFits f n = true := by
  rw [formFits_eq h.2]
  exact (formOk_iff _ _).mp h.1

theorem safe_empty (n : Nat) : Safe n {} :=
  ⟨formOk_empty n, OnBytes.Slice.ProxRun.orderForm_empty⟩

theorem safe_plus {n : Nat} {f g : Form} (hf : Safe n f) (hg : Safe n g) :
    Safe n (f.plus g) := by
  refine ⟨?_, ?_⟩
  · rw [shape_plus]; exact formOk_plus hf.1 hg.1
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hg.2 t ht
    · exact hf.2 t ht

theorem safe_scale {n : Nat} {f : Form} (h : Safe n f) (x : E) :
    Safe n (f.scale x) :=
  ⟨formOk_scale h.1 x, OnBytes.Slice.ProxRun.orderForm_scale h.2 x⟩

theorem safe_addEntry {n : Nat} {f : Form} (h : Safe n f) (e : Nat) (x : E)
    (he : e < 2 ^ n) : Safe n (f.addEntry e x) := by
  refine ⟨⟨h.1.tensors, ?_⟩, h.2⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact he
  · exact h.1.entries j hj

/-- This covers dense door tensors as well as plain SEND/cut tensors. -/
theorem safe_fixLow {n : Nat} {f : Form} (h : Safe n f) (g : List E) (x : E)
    (hg : g.length ≤ n) : Safe (n - g.length) (f.fixLow g x) :=
  safe_of_fit (K2.Honest.Returns.formFits_fixLow (safe_fit h) g x hg)

theorem safe_insertChoice {n : Nat} {f : Form} (h : Safe n f)
    (pos count value : Nat) (hp : pos ≤ n) (hn : n + count ≤ 63) :
    Safe (n + count) (f.insertChoice pos count value) :=
  safe_of_fit (K2.Honest.Returns.formFits_insert f n pos count value (safe_fit h) hp hn)

theorem safe_switchLift {n : Nat} {f : Form} (h : Safe n f)
    (cut : RowCut) (rb tb : Nat) (hc : cut.bits ≤ n)
    (hd : n + (rb - cut.bits) ≤ tb) (hn : tb ≤ 63) :
    Safe tb (switchLift f n cut rb tb) :=
  safe_of_fit (K2.Honest.Returns.formFits_lift f n cut rb tb (safe_fit h) hc hd hn)

/-- Omission refers to the surviving actual tensors, not their coefficients. -/
theorem safe_omit {n : Nat} {f g : Form} (h : Safe n f)
    (ht : ∀ t ∈ g.tensors, t ∈ f.tensors)
    (he : ∀ e ∈ g.entries, e ∈ f.entries) : Safe n g := by
  refine ⟨formOk_subset h.1 ?_ ?_, fun t hm => h.2 t (ht t hm)⟩
  · intro t hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨v, ht v hv, rfl⟩
  · intro e hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨v, he v hv, rfl⟩

/-- Maker induction with variable widths computed from the public operations.
The cut constructor permits every supported tensorBelow decomposition. -/
inductive Produced : Nat → Form → Prop where
  | empty (n : Nat) : Produced n {}
  | plain (t : Tensor) (hp : t.denseVars = []) (hn : t.vars ≤ 63) :
      Produced t.vars (Form.ofTensor t)
  | cut (t : Tensor) (hp : t.denseVars = []) (hn : t.vars ≤ 63)
      (start count len : Nat) (out : List Tensor)
      (h : tensorBelow t start count len = some out) (u : Tensor) (hu : u ∈ out) :
      Produced t.vars (Form.ofTensor u)
  | plus {n : Nat} {f g : Form} : Produced n f → Produced n g → Produced n (f.plus g)
  | scale {n : Nat} {f : Form} : Produced n f → (x : E) → Produced n (f.scale x)
  | entry {n : Nat} {f : Form} : Produced n f → (e : Nat) → (x : E) →
      e < 2 ^ n → Produced n (f.addEntry e x)
  | fix {n : Nat} {f : Form} : Produced n f → (g : List E) → (x : E) →
      g.length ≤ n → Produced (n - g.length) (f.fixLow g x)
  | insert {n : Nat} {f : Form} : Produced n f → (pos count value : Nat) →
      pos ≤ n → n + count ≤ 63 → Produced (n + count) (f.insertChoice pos count value)
  | omission {n : Nat} {f g : Form} : Produced n f →
      (∀ t ∈ g.tensors, t ∈ f.tensors) → (∀ e ∈ g.entries, e ∈ f.entries) → Produced n g

theorem produced_safe {n : Nat} {f : Form} (h : Produced n f) : Safe n f := by
  induction h with
  | empty n => exact safe_empty n
  | plain t hp hn =>
    refine ⟨formOk_plain_tensor rfl hp hn, ?_⟩
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact OnBytes.Slice.ProxRun.inOrder_of_plain hp
  | cut t hp hn start count len out h u hu =>
    exact tensorBelow_shapeOk t hp start count len out h hn u hu
  | plus _ _ ihf ihg => exact safe_plus ihf ihg
  | scale _ x ih => exact safe_scale ih x
  | entry _ e x he ih => exact safe_addEntry ih e x he
  | fix _ g x hg ih => exact safe_fixLow ih g x hg
  | insert _ pos count value hp hn ih => exact safe_insertChoice ih pos count value hp hn
  | omission _ ht he ih => exact safe_omit ih ht he

theorem produced_shapeOk {plan : ShapePlan} {i n : Nat} {f : Form}
    (h : Produced n f) (hn : n = plan i) : ShapeOk plan i (shape f) := by
  change FormOk (plan i) (shape f)
  rw [← hn]
  exact (produced_safe h).1

end FlashVerify.Lane.Prox.K12Shape
