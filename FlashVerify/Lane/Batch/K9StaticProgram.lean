import FlashVerify.Lane.Batch.K9StaticUpdates

/-!
Static schedules with a shared operand bank. Source references and run/non-run tags are
layout constants, not witness-selected instructions. Every operation reads the previous
operation's constrained word output. There is no intermediate source-log producer premise.

The generic bank below does not yet supply the complete fork/claim codec and scheduling proof
for K9. In particular, an arbitrary source bank does not establish the claim weight powers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9StaticProgram

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext)
open K9WordRows

structure Control (F : Type) where
  enabled : F
  address : F
deriving ProvableStruct

/-- Only source references and the run tag occur in the plan. -/
structure Instruction (c : Nat) where
  left : Fin c
  right : Fin c
  coefficient : Fin c
  run : Bool

structure Input (n c m : Nat) (F : Type) where
  initial : Vector (Ext F) n
  sources : Vector (Ext F) c
  controls : Vector (Control F) m
deriving ProvableStruct

def opsOf {n c m : Nat} {K : Type} [Zero K] [One K]
    (plan : Vector (Instruction c) m) (x : Input n c m K) : Vector (K9StaticUpdates.Op K) m :=
  Vector.mapFinRange m fun j =>
    ⟨x.controls[j].enabled, if plan[j].run then 1 else 0, x.controls[j].address,
      x.sources[plan[j].left], x.sources[plan[j].right], x.sources[plan[j].coefficient]⟩

def main (n c m : Nat) [NeZero n] (plan : Vector (Instruction c) m)
    (x : Var (Input n c m) (F P)) : Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.foldl (opsOf plan x) x.initial fun v op => K9StaticUpdates.circuit n (v,op)

instance elaborated (n c m : Nat) [NeZero n] (plan : Vector (Instruction c) m) :
    ElaboratedCircuit (F P) (Input n c m) (ProvableVector Ext n) (main n c m plan) := by
  elaborate_circuit

def Spec {n c m : Nat} (plan : Vector (Instruction c) m) (x : Input n c m (F P))
    (o : Vector (Ext (F P)) n) : Prop :=
  (∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1) ∧
    words o = (opsOf plan x).toList.foldl K9StaticUpdates.applyOp (words x.initial)

theorem ops_eval {n c m : Nat} (plan : Vector (Instruction c) m)
    (env : Environment (F P)) (x : Var (Input n c m) (F P)) :
    eval env (opsOf plan x) = opsOf plan (eval env x) := by
  cases x
  apply Vector.ext
  intro j hj
  simp only [opsOf, eval_vector, Vector.getElem_map, Vector.getElem_mapFinRange,
    circuit_norm, explicit_provable_type, Fin.getElem_fin]
  all_goals split <;> simp [circuit_norm, explicit_provable_type, eval_vector]

theorem soundness (n c m : Nat) [NeZero n] [NeZero m]
    (plan : Vector (Instruction c) m) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (main n c m plan) (fun _ _ => True)
      (fun x o _ => Spec plan x o) := by
  circuit_proof_start [main, K9StaticUpdates.circuit]
  let input : Input n c m (F P) := ⟨input_initial,input_sources,input_controls⟩
  let input_var : Var (Input n c m) (F P) :=
    ⟨input_var_initial,input_var_sources,input_var_controls⟩
  have hread : eval env input_var = input := by
    simpa only [input_var, input, circuit_norm, explicit_provable_type, Input.mk.injEq]
      using h_input
  let stepWidth := 8 + (3 + (1 + (1 + (1 + (1 + (1 + n*5))))))
  let outAt (k : Nat) : Vector (Ext (F P)) n := eval env
    (Vector.mapFinRange n fun j =>
      (⟨var ⟨i₀ + k * stepWidth + 16 + j.val * 5 + 2⟩,
        var ⟨i₀ + k * stepWidth + 16 + j.val * 5 + 2 + 1⟩,
        var ⟨i₀ + k * stepWidth + 16 + j.val * 5 + 2 + 1 + 1⟩⟩ :
        Var Ext (F P)))
  have hop (k : Nat) (hk : k < m) :
      ProvableStruct.eval env ((opsOf plan input_var)[k]) = (opsOf plan input)[k] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, ops_eval, hread]
  dsimp only [input_var, input] at hop
  have hmpos : 0 < m := NeZero.pos m
  have hfirst : K9StaticUpdates.Spec (input_initial, (opsOf plan input)[0]) (outAt 0) := by
    simpa only [outAt, stepWidth, input, input_var, hop, Nat.zero_mul, Nat.add_zero,
      Nat.add_assoc, Nat.reduceAdd, Nat.zero_add]
      using h_holds.1
  have hnext (k : Nat) (hk : k + 1 < m) :
      K9StaticUpdates.Spec (outAt k, (opsOf plan input)[k + 1]) (outAt (k + 1)) := by
    simpa only [outAt, stepWidth, input, input_var, hop, Nat.add_assoc, Nat.reduceAdd, Nat.zero_add]
      using h_holds.2 k hk
  have hs (k : Nat) (hk : k < m) :
      ∃ v, K9StaticUpdates.Spec (v,(opsOf plan input)[k]) (outAt k) := by
    cases k with
    | zero => exact ⟨input_initial,hfirst⟩
    | succ k => exact ⟨outAt k,hnext k hk⟩
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨v,h⟩ := hs j j.isLt
    simpa only [opsOf, Vector.getElem_mapFinRange, input] using h.1
  · have hind : ∀ k (hk : k < m), words (outAt k) =
        ((opsOf plan input).toList.take (k + 1)).foldl K9StaticUpdates.applyOp
          (words input_initial) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h := K9StaticUpdates.word_effect hn hfirst
        simpa [List.take_add_one, Vector.getElem?_eq_getElem (NeZero.pos m)] using h
      | succ k ih =>
        intro hk
        rw [K9StaticUpdates.word_effect hn (hnext k hk), ih (by omega)]
        conv_rhs => rw [List.take_add_one]
        rw [List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        rfl
    have hf := hind (m - 1) (by have := NeZero.pos m; omega)
    have hm : m - 1 + 1 = m := by have := NeZero.pos m; omega
    rw [hm, show (opsOf plan input).toList.take m = (opsOf plan input).toList by simp] at hf
    rw [if_pos (NeZero.pos m)]
    simpa only [outAt, stepWidth, input, input_var, Nat.add_assoc, Nat.reduceAdd, Nat.zero_add] using hf

theorem completeness (n c m : Nat) [NeZero n] [NeZero m]
    (plan : Vector (Instruction c) m) :
    GeneralFormalCircuit.Completeness (F P) (main n c m plan)
      (fun x _ _ => ∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1)
      (fun _ _ _ => True) := by
  circuit_proof_start [main, K9StaticUpdates.circuit]
  let input : Input n c m (F P) := ⟨input_initial,input_sources,input_controls⟩
  let input_var : Var (Input n c m) (F P) :=
    ⟨input_var_initial,input_var_sources,input_var_controls⟩
  have hread : eval env.toEnvironment input_var = input := by
    simpa only [input_var, input, circuit_norm, explicit_provable_type, Input.mk.injEq,
      ProvableStruct.eval_eq_eval_prover] using h_input
  have he (k : Nat) (hk : k < m) :
      ProvableStruct.eval env.toEnvironment ((opsOf plan input_var)[k]) =
        (opsOf plan input)[k] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector, ops_eval, hread]
  dsimp only [input_var, input] at he
  have ok (k : Nat) (hk : k < m) :
      (((opsOf plan input)[k]).enabled = 0 ∨ ((opsOf plan input)[k]).enabled = 1) ∧
      (((opsOf plan input)[k]).run = 0 ∨ ((opsOf plan input)[k]).run = 1) := by
    simp only [opsOf, Vector.getElem_mapFinRange, input]
    exact ⟨h_assumptions ⟨k,hk⟩, by cases h : plan[k].run <;> simp⟩
  constructor
  · simpa only [input, input_var, he] using ok 0 (NeZero.pos m)
  · intro k hk
    simpa only [input, input_var, he] using ok (k+1) hk

def circuit (n c m : Nat) [NeZero n] [NeZero m]
    (plan : Vector (Instruction c) m) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (Input n c m) (ProvableVector Ext n) where
  main := main n c m plan
  elaborated := elaborated n c m plan
  Spec x o _ := Spec plan x o
  ProverAssumptions x _ _ := ∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1
  ProverSpec _ _ _ := True
  soundness := soundness n c m plan hn
  completeness := completeness n c m plan

theorem localLength (n c m : Nat) [NeZero n] [NeZero m]
    (plan : Vector (Instruction c) m) (hn : n ≤ P) (x : Var (Input n c m) (F P)) :
    (circuit n c m plan hn).localLength x = (16 + 5 * n) * m := by
  simp [circuit, main, K9StaticUpdates.circuit, K9StaticUpdates.main,
    K9RunZero.circuit, K9RunZero.main, selectC, selectMain, E3.Mul, E3.mulMain,
    updateC, updateMain, cellC, cellMain, E3.MAdd, E3.maddMain, E3.witnessEq,
    circuit_norm, Nat.mul_comm, ← Nat.add_assoc]

theorem inputWidth (n c m : Nat) : ProvableType.size (Input n c m) = 3*n + 3*c + 2*m := by
  change n*3 + (c*3 + (m*(1+(1+0)) + 0)) = _
  omega

end FlashVerify.Lane.Batch.K9StaticProgram
