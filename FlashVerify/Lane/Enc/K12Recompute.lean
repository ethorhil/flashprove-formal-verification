import OnBytes.Iop.Fold
import FlashVerify.Lane.Prox.K12ShapeOk

/-! SW-0j's small Prox/Encoding interface, extracted unchanged from SwitchState
so relational consumers do not import switch serialization and size proofs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.SwitchState

/-- **[K12, Prox] What the last K12 supplies: a validity plan for the shape of the carried claim's
form `c`, a relation on `c`, and the value of `d[1]`, at K12's own input `I`, outside the switch
fragment** (SW-0j; contract 17 and the lead decisions of 9 Nov and of the "c handling" note in
docs/step4-status.md). `I` is K12's choice. `c`'s SHAPE is only required to be valid
(`K12Shape.ShapeOk plan (slot i) (shape c)`, i.e. `FormOk`: contract 18's envelope, never
`shape c = shapeRecipe plan i`; views normalize missing tensors as zero). **Intended instantiation
(Prox, in its own files):** `rel i c := ∀ j < i, DeltaSpec Δ_j (door_j c) γ_j ε_j` (Batch's
`K10Delta.DeltaSpec`; the Δ part only, no shape condition), so that no `R.c` value is ever built;
`d1 i` is the recomputed `d[1]`. The switch side never inspects `c`: the carried row is the one
rebuilt row that holds `c`, and only by value (`switchLift`), and the generator rows do not read it
(SwitchWidths' `gens_map_setTarget`). -/
structure K12RecomputeR (I : Type) where
  plan : FlashVerify.Lane.Prox.K12Shape.ShapePlan
  slot : I → Nat
  rel : I → OnBytes.Form → Prop
  d1 : I → Array OnBytes.E

/-- **K12's validity (shape and order) and relation hold of the old claim's form, and its `d[1]` is the old claim's.**
(Replaces SW-0i's literal `K12Recompute.At`, `old.c = R.c i ∧ d[1] = R.d1 i`.) -/
def K12RecomputeR.AtR {I : Type} (R : K12RecomputeR I) (i : I) (old : OnBytes.SingleRows) : Prop :=
  FlashVerify.Lane.Prox.K12Shape.ShapeOk R.plan (R.slot i) (FlashVerify.Lane.Prox.K12Shape.shape old.c) ∧
    OnBytes.Slice.ProxRun.OrderForm old.c ∧ R.rel i old.c ∧ old.d.getD 1 #[] = R.d1 i

/-- A small built instance: the relation can be met (empty form, trivial relation, `d[1] = #[]`). -/
theorem K12RecomputeR.atR_example :
    (K12RecomputeR.mk (I := Unit) (fun _ => 0) (fun _ => 0) (fun _ _ => True) (fun _ => #[])).AtR ()
      ({} : OnBytes.SingleRows) := by
  refine ⟨⟨?_, ?_⟩, ?_, trivial, ?_⟩
  · intro t ht; simp [FlashVerify.Lane.Prox.K12Shape.shape, VerifiableInference.Desc.First.Shape.formSh] at ht
  · intro e he; simp [FlashVerify.Lane.Prox.K12Shape.shape, VerifiableInference.Desc.First.Shape.formSh] at he
  · intro v hv; simp at hv
  · simp

end FlashVerify.Lane.Enc.SwitchState
