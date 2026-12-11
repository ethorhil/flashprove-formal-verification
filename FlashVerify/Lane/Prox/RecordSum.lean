import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.RecordRow

/-! # The coefficient-addition fold as a circuit

The inputs here are contributions computed by term/unit/run/form circuits.
Connecting those producers remains necessary before this can assert rowL.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def sumExtExpr : List (Ext (Expression (F P))) → Ext (Expression (F P))
  | [] => ⟨0, 0, 0⟩
  | x :: xs => addV x (sumExtExpr xs)

theorem addV_eval (env : Environment (F P)) (a b : Ext (Expression (F P))) :
    toE (ProvableStruct.eval env (addV a b)) =
      toE (ProvableStruct.eval env a) + toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;>
    simp only [ext_eval, addV, toE,
      Code.Cubic.add_c0, Code.Cubic.add_c1, Code.Cubic.add_c2]
  all_goals rfl

theorem sumExtExpr_eval (env : Environment (F P)) :
    ∀ xs : List (Ext (Expression (F P))),
      toE (ProvableStruct.eval env (sumExtExpr xs)) =
        (xs.map fun x => toE (ProvableStruct.eval env x)).sum
  | [] => by
    simp only [sumExtExpr, ext_eval, toE, List.map_nil, List.sum_nil, Expression.eval]
    rfl
  | x :: xs => by
    rw [sumExtExpr, addV_eval, sumExtExpr_eval]
    rfl

def sumMain (n : Nat) (i : Var (ProvableVector Ext n) (F P)) :
    Circuit (F P) (Var Ext (F P)) :=
  witnessEq (sumExtExpr i.toList)

instance sumElaborated (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector Ext n) Ext (sumMain n) := by
  elaborate_circuit

def sumSpec {n : Nat} (i : Vector (Ext (F P)) n) (o : Ext (F P)) : Prop :=
  toE o = (i.toList.map toE).sum

theorem sum_soundness (n : Nat) :
    Soundness (F P) (sumMain n) (fun _ => True) sumSpec := by
  circuit_proof_start [sumMain, witnessEq]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have ho : toE (⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ : Ext (F P)) =
      toE (ProvableStruct.eval env (sumExtExpr input_var.toList)) := by
    apply Code.Cubic.ext
    · exact h0
    · exact h1
    · exact h2
  change toE (⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ : Ext (F P)) = _
  rw [ho, sumExtExpr_eval]
  rw [← h_input, eval_vector, Vector.toList_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change toE (ProvableStruct.eval env x) = toE (eval env x)
  exact congrArg toE (ProvableStruct.eval_eq_eval env x).symm

theorem sum_completeness (n : Nat) :
    Completeness (F P) (sumMain n) (fun _ => True) := by
  circuit_proof_start [sumMain, witnessEq]
  exact h_env

def sum (n : Nat) : FormalCircuit (F P) (ProvableVector Ext n) Ext where
  main := sumMain n
  Spec := sumSpec
  soundness := sum_soundness n
  completeness := sum_completeness n

theorem foldl_add_sum (xs : List Cb.Gl.E) (s : Cb.Gl.E) :
    xs.foldl (· + ·) s = s + xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

theorem sum_value {n : Nat} (i : Vector (Ext (F P)) n) (o : Ext (F P)) (h : sumSpec i o) :
    element o = (i.toArray.map element).foldl OnBytes.addE OnBytes.zeroE := by
  have hf := fold_add_decode i.toList (fun _ => true) element 0
  simp only [↓reduceIte, decode, element_read, enc_zero] at hf
  rw [← List.foldl_map] at hf
  rw [foldl_add_sum, zero_add] at hf
  change enc (toE o) = _
  rw [h, hf]
  simp only [Array.foldl_map]
  exact Array.foldl_toList _

end FlashVerify.Lane.Prox.Record
