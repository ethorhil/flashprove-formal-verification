import FlashVerify.Lane.Batch.K9AddRows
import FlashVerify.Lane.Batch.K9Batch

/-!
# Physical addressed word updates for K9

`cellC` checks address equality and constrains `old + weight * coefficient` at that address,
copying the old cell at every other address. `updateC n` applies this to every cell in a word
vector. All output words, including the untouched ones, are constrained; no output-array
equality is a prover assumption. `update_words` is exact Array.modify equality, not just equality
of field readings. No address can alias modulo P when n <= P.

This is the dense word-array kernel. Its connection to the nested fork's authenticated row/slot
arrays and mark/counter state, and the ordered oneWords program, is a separate integration duty.
The source word, coefficient and weight must come from the actual claim and fork readers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2000

namespace FlashVerify.Lane.Batch.K9WordRows

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext toE)
open OnBytes (E addE mulE)
open OnBytes.Slice (readE)

/-- Local form of Clean/Gadgets/IsZeroField.lean's two-witness selector, avoiding an
uncached upstream import. -/
def selectMain (x : Expression (F P)) : Circuit (F P) (Expression (F P)) := do
  let z ← witness (.ite (x =? 0) 0 x⁻¹)
  let b <== 1 - x * z
  b * x === 0
  return b

instance selectElaborated : ElaboratedCircuit (F P) field field selectMain := by
  elaborate_circuit

theorem select_soundness : Soundness (Input := field) (Output := field) (F P) selectMain (fun _ => True)
    (fun x b => b = if x = 0 then 1 else 0) := by
  circuit_proof_all [selectMain]

theorem select_completeness : Completeness (Input := field) (Output := field) (F P) selectMain (fun _ => True) := by
  circuit_proof_all [selectMain]

def selectC : FormalCircuit (F P) field field where
  main := selectMain
  Spec x b := b = if x = 0 then 1 else 0
  soundness := select_soundness
  completeness := select_completeness

structure CellIn (F : Type) where
  address : F
  key : F
  old : Ext F
  weight : Ext F
  coefficient : Ext F
deriving ProvableStruct

def cellMain (x : Var CellIn (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let b ← selectC (x.address - x.key)
  E3.MAdd ⟨x.old, ⟨b * x.weight.c0, b * x.weight.c1, b * x.weight.c2⟩, x.coefficient⟩

instance cellElaborated : ElaboratedCircuit (F P) CellIn Ext cellMain := by
  elaborate_circuit

def CellSpec (x : CellIn (F P)) (o : Ext (F P)) : Prop :=
  toE o = if x.address = x.key then toE x.old + toE x.weight * toE x.coefficient
    else toE x.old

theorem cell_soundness : GeneralFormalCircuit.Soundness (F P) cellMain
    (fun _ _ => True) (fun x o _ => CellSpec x o) := by
  circuit_proof_start [cellMain, selectC, E3.MAdd, CellSpec]
  obtain ⟨hb, hm⟩ := h_holds
  rw [hb] at hm
  by_cases he : input_address = input_key
  · simp only [he, sub_self, ↓reduceIte, one_mul] at hm ⊢
    exact hm
  · simp only [sub_eq_zero, he, ↓reduceIte, zero_mul] at hm ⊢
    change _ = _ + (0 : Cb.Gl.E) * _ at hm
    simpa only [zero_mul, add_zero] using hm

theorem cell_completeness : GeneralFormalCircuit.Completeness (F P) cellMain
    (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [cellMain, selectC, E3.MAdd]

def cellC : GeneralFormalCircuit (F P) CellIn Ext where
  main := cellMain
  elaborated := cellElaborated
  Spec x o _ := CellSpec x o
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := cell_soundness
  completeness := cell_completeness

theorem read_eOf (x : Ext (F P)) : readE (K9Batch.eOf x) = toE x := by
  rw [K9Batch.eOf, OnBytes.Slice.readE_ofTriple]
  change OnBytes.Slice.toE (OnBytes.Slice.ofE (toE x)) = toE x
  exact OnBytes.Slice.toE_ofE _

theorem canon_eOf (x : Ext (F P)) : FlashVerify.Log.canonE (K9Batch.eOf x) := by
  change x.c0.val % 2 ^ 64 < P ∧ x.c1.val % 2 ^ 64 < P ∧ x.c2.val % 2 ^ 64 < P
  exact ⟨lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt _),
    lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt _),
    lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt _)⟩

/-- Canonical word spelling upgrades the arithmetic constraint to exact word equality. -/
theorem cell_words {x : CellIn (F P)} {o : Ext (F P)} (hs : CellSpec x o) :
    K9Batch.eOf o = if x.address = x.key then
      addE (K9Batch.eOf x.old) (mulE (K9Batch.eOf x.weight) (K9Batch.eOf x.coefficient))
      else K9Batch.eOf x.old := by
  apply OnBytes.Slice.readE_inj
  · exact K9Sums.okE_of_canonE (canon_eOf o)
  · split
    · exact K9Sums.okE_of_canonE (canonE_addE _ _)
    · exact K9Sums.okE_of_canonE (canon_eOf x.old)
  · rw [read_eOf]
    split <;> simp only [OnBytes.Slice.readE_add, OnBytes.Slice.readE_mul, read_eOf]
    · simpa only [CellSpec, if_pos ‹x.address = x.key›] using hs
    · simpa only [CellSpec, if_neg ‹¬x.address = x.key›] using hs

structure UpdateIn (n : Nat) (F : Type) where
  address : F
  words : Vector (Ext F) n
  weight : Ext F
  coefficient : Ext F
deriving ProvableStruct

def cellAt {n : Nat} {K : Type} (x : UpdateIn n K) (key : K) (j : Fin n) : CellIn K :=
  ⟨x.address, key, x.words[j], x.weight, x.coefficient⟩

def updateMain (n : Nat) [NeZero n] (x : Var (UpdateIn n) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.mapFinRange n fun j => cellC (cellAt x (j.val : F P) j)

instance updateElaborated (n : Nat) [NeZero n] : ElaboratedCircuit (F P) (UpdateIn n)
    (ProvableVector Ext n) (updateMain n) := by elaborate_circuit

def UpdateSpec {n : Nat} (x : UpdateIn n (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ j : Fin n, CellSpec (cellAt x (j.val : F P) j) o[j]

theorem cellAt_eval {n : Nat} (env : Environment (F P)) (x : Var (UpdateIn n) (F P))
    (j : Fin n) :
    ProvableStruct.eval env (cellAt x (j.val : F P) j) =
      cellAt (ProvableStruct.eval env x) (j.val : F P) j := by
  simp only [cellAt, circuit_norm, explicit_provable_type]
  rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
  rfl

theorem update_soundness (n : Nat) [NeZero n] : GeneralFormalCircuit.Soundness (F P) (updateMain n)
    (fun _ _ => True) (fun x o _ => UpdateSpec x o) := by
  circuit_proof_start [updateMain, cellC, UpdateSpec]
  intro j
  have h := h_holds j
  have hx : ProvableStruct.eval env
      (⟨input_var_address, input_var_words,
        ⟨input_var_weight_c0, input_var_weight_c1, input_var_weight_c2⟩,
        ⟨input_var_coefficient_c0, input_var_coefficient_c1, input_var_coefficient_c2⟩⟩ :
          UpdateIn n (Expression (F P))) =
      (⟨input_address, input_words, ⟨input_weight_c0, input_weight_c1, input_weight_c2⟩,
        ⟨input_coefficient_c0, input_coefficient_c1, input_coefficient_c2⟩⟩ : UpdateIn n (F P)) := by
    simpa only [circuit_norm, explicit_provable_type, UpdateIn.mk.injEq, Ext.mk.injEq] using h_input
  rw [cellAt_eval, hx] at h
  simpa only [eval_vector, Vector.getElem_map, Vector.getElem_mapFinRange,
    circuit_norm, explicit_provable_type] using h

theorem update_completeness (n : Nat) [NeZero n] : GeneralFormalCircuit.Completeness (F P) (updateMain n)
    (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [updateMain, cellC]

def updateC (n : Nat) [NeZero n] : GeneralFormalCircuit (F P) (UpdateIn n) (ProvableVector Ext n) where
  main := updateMain n
  elaborated := updateElaborated n
  Spec x o _ := UpdateSpec x o
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := update_soundness n
  completeness := update_completeness n

def words {n : Nat} (x : Vector (Ext (F P)) n) : Array E := x.toArray.map K9Batch.eOf

theorem address_iff {n : Nat} (hn : n ≤ P) (a : F P) (j : Fin n) :
    a = (j.val : F P) ↔ a.val = j.val := by
  have hj : j.val < P := lt_of_lt_of_le j.isLt hn
  constructor
  · intro h
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  · intro h
    apply ZMod.val_injective P
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj, h]

/-- All cells, even off the selected address, are constrained. Out-of-range addresses perform
the same no-op as upstream Array.modify; the guard row separately checks the claimed interval. -/
theorem update_words {n : Nat} (hn : n ≤ P) {x : UpdateIn n (F P)}
    {o : Vector (Ext (F P)) n} (hs : UpdateSpec x o) :
    words o = (words x.words).modify x.address.val
      (fun v => addE v (mulE (K9Batch.eOf x.weight) (K9Batch.eOf x.coefficient))) := by
  apply Array.ext
  · simp [words]
  · intro j hj ho
    have hjn : j < n := by simpa [words] using hj
    have h := cell_words (hs ⟨j, hjn⟩)
    simp only [cellAt] at h
    have hi : x.address = (j : F P) ↔ x.address.val = j := address_iff hn x.address ⟨j, hjn⟩
    simp only [words, Array.getElem_map, Vector.getElem_toArray] at hj ho ⊢
    rw [Array.getElem_modify]
    simpa only [hi, words, Array.getElem_map, Vector.getElem_toArray, Fin.getElem_fin] using h

theorem cell_length (x : Var CellIn (F P)) : cellC.localLength x = 5 := by
  simp [cellC, cellMain, selectC, selectMain, E3.MAdd, E3.maddMain,
    E3.witnessEq, circuit_norm]

theorem update_length (n : Nat) [NeZero n] (x : Var (UpdateIn n) (F P)) :
    (updateC n).localLength x = 5 * n := by
  simp [updateC, updateMain, cellC, cellMain, selectC, selectMain, E3.MAdd,
    E3.maddMain, E3.witnessEq, circuit_norm, Nat.mul_comm]

end FlashVerify.Lane.Batch.K9WordRows
