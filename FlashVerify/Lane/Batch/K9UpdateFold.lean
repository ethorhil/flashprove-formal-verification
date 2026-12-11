import FlashVerify.Lane.Batch.K9WordEffects

/-! A fixed-shape physical program of dense word updates. Successive outputs are wired
directly to successive inputs. This is a circuit, not an existential semantic trace. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9UpdateFold

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext)
open K9WordRows K9WordEffects

structure Input (n m : Nat) (F : Type) where
  initial : Vector (Ext F) n
  ops : Vector (Op F) m
deriving ProvableStruct

def mkInput {K : Type} {n : Nat} (v : Vector (Ext K) n) (op : Op K) : UpdateIn n K :=
  ⟨op.address, v, op.weight, op.coefficient⟩

def main (n m : Nat) [NeZero n] (x : Var (Input n m) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.foldl x.ops x.initial fun v op => updateC n (mkInput v op)

instance elaborated (n m : Nat) [NeZero n] :
    ElaboratedCircuit (F P) (Input n m) (ProvableVector Ext n) (main n m) := by
  elaborate_circuit

/-- The exact word semantics, with no prescribed intermediate arrays. -/
def Spec {n m : Nat} (x : Input n m (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  words o = x.ops.toList.foldl (fun a op => a.modify op.address.val
    (fun v => OnBytes.addE v (OnBytes.mulE (K9Batch.eOf op.weight)
      (K9Batch.eOf op.coefficient)))) (words x.initial)

def applyOp (a : Array OnBytes.E) (op : Op (F P)) : Array OnBytes.E :=
  a.modify op.address.val (fun v => OnBytes.addE v
    (OnBytes.mulE (K9Batch.eOf op.weight) (K9Batch.eOf op.coefficient)))

theorem soundness (n m : Nat) [NeZero n] [NeZero m] (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (main n m)
      (fun _ _ => True) (fun x o _ => Spec x o) := by
  circuit_proof_start [main, updateC, mkInput]
  let outAt (k : Nat) : Vector (Ext (F P)) n := eval env
    (Vector.mapFinRange n fun j =>
      (⟨var ⟨i₀ + k * (n * 5) + j.val * 5 + 2⟩,
        var ⟨i₀ + k * (n * 5) + j.val * 5 + 2 + 1⟩,
        var ⟨i₀ + k * (n * 5) + j.val * 5 + 2 + 1 + 1⟩⟩ : Var Ext (F P)))
  have opRead (k : Nat) (hk : k < m) :
      ProvableStruct.eval env input_var_ops[k] = input_ops[k] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, h_input.2]
  have hmpos : 0 < m := NeZero.pos m
  have hfirst : UpdateSpec (mkInput input_initial input_ops[0]) (outAt 0) := by
    simpa only [mkInput, opRead 0 (NeZero.pos m), outAt, Nat.zero_mul, Nat.add_zero]
      using h_holds.1
  have hnext (k : Nat) (hk : k + 1 < m) :
      UpdateSpec (mkInput (outAt k) input_ops[k + 1]) (outAt (k + 1)) := by
    simpa only [mkInput, opRead (k + 1) hk, outAt] using h_holds.2 k hk
  have hind : ∀ k (hk : k < m), words (outAt k) =
      (input_ops.toList.take (k + 1)).foldl applyOp (words input_initial) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h := update_words hn hfirst
      simpa [mkInput, List.take_add_one, applyOp, Vector.getElem?_eq_getElem hmpos] using h
    | succ k ih =>
      intro hk
      have h := update_words hn (hnext k hk)
      change words (outAt (k + 1)) = applyOp (words (outAt k)) input_ops[k + 1] at h
      rw [h, ih (by omega)]
      conv_rhs => rw [List.take_add_one]
      rw [List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
  have hf := hind (m - 1) (by have := NeZero.pos m; omega)
  have hm : m - 1 + 1 = m := by have := NeZero.pos m; omega
  rw [hm] at hf
  have htake : input_ops.toList.take m = input_ops.toList := by simp
  rw [htake] at hf
  rw [if_pos (NeZero.pos m)]
  exact hf

theorem completeness (n m : Nat) [NeZero n] [NeZero m] :
    GeneralFormalCircuit.Completeness (F P) (main n m)
      (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, updateC, mkInput]

def circuit (n m : Nat) [NeZero n] [NeZero m] (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (Input n m) (ProvableVector Ext n) where
  main := main n m
  elaborated := elaborated n m
  Spec x o _ := Spec x o
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := soundness n m hn
  completeness := completeness n m

theorem localLength (n m : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (x : Var (Input n m) (F P)) : (circuit n m hn).localLength x = 5 * n * m := by
  simp [circuit, main, updateC, updateMain, cellC, cellMain, selectC, selectMain,
    E3.MAdd, E3.maddMain, E3.witnessEq, circuit_norm, Nat.mul_comm, Nat.mul_left_comm]

end FlashVerify.Lane.Batch.K9UpdateFold
