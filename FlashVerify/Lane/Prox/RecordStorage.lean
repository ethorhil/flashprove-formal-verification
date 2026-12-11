import FlashVerify.Lane.Prox.PartState

/-! Storage coverage is stronger than dimensional validity. In particular,
the backing array of a stretch run is not described by `Coeffs.size`.
These bounds describe the actual buffers read by the existing carrier.
They are producer obligations, not extra circuit soundness hypotheses. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure TensorStorage (pairs dense values : Nat) (t : OnBytes.Tensor) : Prop where
  pairCount : t.pairs.length ≤ pairs
  denseCount : t.denseVars.length ≤ dense
  valueCount : t.values.size ≤ values

structure FormStorageBounds (tensors entries pairs dense values : Nat) (f : OnBytes.Form) : Prop where
  tensorCount : f.tensors.length ≤ tensors
  entryCount : f.entries.length ≤ entries
  tensor : ∀ t ∈ f.tensors, TensorStorage pairs dense values t

abbrev FormStorage (w : RowSize) (f : OnBytes.Form) :=
  FormStorageBounds w.tensors w.entries w.pairs w.dense w.values f

def CoeffStorage (own stretch : Nat) : OnBytes.Coeffs → Prop
  | .own data => data.size ≤ own
  | .stretch data _ _ => data.size ≤ stretch

structure RowStorageBounds (w : RowSize) (terms : Array OnBytes.Term)
    (singles : Array OnBytes.Single) (runs : Array OnBytes.Run)
    (forms : Array OnBytes.MainForm) : Prop where
  termCount : terms.size ≤ w.terms
  singleCount : singles.size ≤ w.singles
  runCount : runs.size ≤ w.runs
  formCount : forms.size ≤ w.forms
  term : ∀ t ∈ terms, TensorStorage w.pairs w.dense w.values t.v
  run : ∀ v ∈ runs, CoeffStorage w.own w.stretch v.coeffs
  form : ∀ f ∈ forms, FormStorage w f.c

abbrev RowStorage (w : RowSize) (r : OnBytes.Row) :=
  RowStorageBounds w r.terms r.units r.runs r.forms

theorem tensorAbs_storage {pairs dense values : Nat}
    (x : TensorCells pairs dense values (F P)) :
    TensorStorage pairs dense values (tensorAbs x) := by
  constructor <;> simp only [tensorAbs, List.length_map, List.length_take,
    Array.size_map, List.size_toArray, Vector.length_toList] <;> omega

theorem formAbs_storage {w : RowSize}
    (x : FormCells w.tensors w.entries w.pairs w.dense w.values (F P)) :
    FormStorage w (formAbs x) := by
  constructor
  · simp only [formAbs, List.length_map, List.length_take, Vector.length_toList]
    omega
  · simp only [formAbs, List.length_map, List.length_take, Vector.length_toList]
    omega
  · intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    exact tensorAbs_storage v

theorem runAbs_storage {own stretch : Nat} (x : RunCells own stretch (F P)) :
    CoeffStorage own stretch (runAbs x).coeffs := by
  unfold runAbs
  split <;> simp only [CoeffStorage, Array.size_map, List.size_toArray,
    List.length_take, Vector.length_toList] <;> omega

theorem rowAbs_storage {w : RowSize} (x : RowCells w (F P)) :
    RowStorage w (rowAbs x) := by
  constructor
  · simp only [rowAbs, Array.size_map, List.size_toArray, List.length_take,
      Vector.length_toList]; omega
  · simp only [rowAbs, Array.size_map, List.size_toArray, List.length_take,
      Vector.length_toList]; omega
  · simp only [rowAbs, Array.size_map, List.size_toArray, List.length_take,
      Vector.length_toList]; omega
  · simp only [rowAbs, Array.size_map, List.size_toArray, List.length_take,
      Vector.length_toList]; omega
  · intro t ht
    simp only [rowAbs, List.map_toArray, List.mem_toArray, List.mem_map] at ht
    obtain ⟨v, _, rfl⟩ := ht
    exact tensorAbs_storage v.tensor
  · intro v hv
    simp only [rowAbs, List.map_toArray, List.mem_toArray, List.mem_map] at hv
    obtain ⟨v, _, rfl⟩ := hv
    exact runAbs_storage v
  · intro f hf
    simp only [rowAbs, List.map_toArray, List.mem_toArray, List.mem_map] at hf
    obtain ⟨v, _, rfl⟩ := hf
    exact formAbs_storage v.form

/-- A lossless carrier binding entails storage coverage. This is a useful
failure test before attempting any coefficient/canonicality transport. -/
theorem rowStorage_of_cells {w : RowSize} {r : OnBytes.Row}
    (x : RowCells w (F P))
    (h : { r with target := OnBytes.zeroE } = rowAbs x) : RowStorage w r := by
  have hs := rowAbs_storage x
  rw [← h] at hs
  exact hs

/-- A legal one-entry stretch can hide an arbitrarily large backing buffer.
Logical run length cannot stand in for carrier storage coverage. -/
theorem stretch_storage_obstruction (capacity : Nat) :
    ∃ c : OnBytes.Coeffs, c.size = 1 ∧ c.ok = true ∧
      ¬ CoeffStorage 0 capacity c := by
  refine ⟨.stretch (Array.replicate (capacity + 1) 0) 0 1, rfl, ?_, ?_⟩
  · simp [OnBytes.Coeffs.ok]
  · simp [CoeffStorage]

end FlashVerify.Lane.Prox.PartState
