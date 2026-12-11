import FlashVerify.Lane.Batch.K9RunZero

/-!
A fixed-width instruction for the static K9 word bank. Both the row enable and the run tag
are checked bits. The zero test is always present, so changing a run coefficient never changes
the circuit shape. The old words are supplied by the preceding instruction's output.

This is the arithmetic instruction, not a claim/fork codec. A schedule must still bind its
controls and source operands to the claim, and marshal the word bank to the nested fork.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9StaticUpdates

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext toE)
open K9WordRows

structure Op (F : Type) where
  enabled : F
  run : F
  address : F
  left : Ext F
  right : Ext F
  coefficient : Ext F
deriving ProvableStruct

abbrev Input (n : Nat) := ProvablePair (ProvableVector Ext n) Op

def scaled {K : Type} [Mul K] (a : K) (w : Ext K) : Ext K :=
  ⟨a * w.c0, a * w.c1, a * w.c2⟩

def updateInput {n : Nat} {K : Type} (v : Vector (Ext K) n) (op : Op K)
    (w : Ext K) : UpdateIn n K := ⟨op.address, v, w, op.coefficient⟩

def main (n : Nat) [NeZero n] (x : Var (Input n) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  x.2.enabled * (x.2.enabled - 1) === 0
  x.2.run * (x.2.run - 1) === 0
  let z ← K9RunZero.circuit x.2.coefficient
  let factor ← E3.Mul ⟨x.2.left, x.2.right⟩
  let rz <== x.2.run * z
  let active <== x.2.enabled * (1 - rz)
  let w0 <== active * factor.c0
  let w1 <== active * factor.c1
  let w2 <== active * factor.c2
  updateC n (updateInput x.1 x.2 ⟨w0,w1,w2⟩)

instance elaborated (n : Nat) [NeZero n] :
    ElaboratedCircuit (F P) (Input n) (ProvableVector Ext n) (main n) := by
  elaborate_circuit

def zeroFlag (x : Ext (F P)) : F P :=
  if x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 then 1 else 0

def active (op : Op (F P)) : F P := op.enabled * (1 - op.run * zeroFlag op.coefficient)

def Spec {n : Nat} (x : Input n (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  (x.2.enabled = 0 ∨ x.2.enabled = 1) ∧ (x.2.run = 0 ∨ x.2.run = 1) ∧
    ∃ factor : Ext (F P), E3.mulSpec ⟨x.2.left, x.2.right⟩ factor ∧
      UpdateSpec (updateInput x.1 x.2 (scaled (active x.2) factor)) o

theorem updateInput_eval {n : Nat} (env : Environment (F P))
    (v : Var (ProvableVector Ext n) (F P)) (op : Var Op (F P)) (w : Var Ext (F P)) :
    ProvableStruct.eval env (updateInput v op w) =
      updateInput (eval env v) (ProvableStruct.eval env op) (ProvableStruct.eval env w) := by
  simp only [updateInput, circuit_norm, explicit_provable_type]

theorem soundness (n : Nat) [NeZero n] :
    GeneralFormalCircuit.Soundness (F P) (main n) (fun _ _ => True)
      (fun x o _ => Spec x o) := by
  circuit_proof_start [main, K9RunZero.circuit, E3.Mul, updateC]
  have hop : ProvableStruct.eval env input_var.2 = input.2 := congrArg Prod.snd h_input
  have hv : eval env input_var.1 = input.1 := congrArg Prod.fst h_input
  simp only [updateInput_eval, hop, hv] at h_holds
  rcases h_holds with ⟨hen, hrun, hz, hfactor, hrz, ha, hw0, hw1, hw2, hu⟩
  unfold K9RunZero.Spec at hz
  refine ⟨?_, ?_, _, hfactor, ?_⟩
  · rcases mul_eq_zero.mp hen with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · rcases mul_eq_zero.mp hrun with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · simpa only [scaled, updateInput, active, zeroFlag, hz, hrz, ha, hw0, hw1, hw2,
      circuit_norm, explicit_provable_type] using hu

theorem completeness (n : Nat) [NeZero n] :
    GeneralFormalCircuit.Completeness (F P) (main n)
      (fun x _ _ => (x.2.enabled = 0 ∨ x.2.enabled = 1) ∧
        (x.2.run = 0 ∨ x.2.run = 1)) (fun _ _ _ => True) := by
  circuit_proof_start [main, K9RunZero.circuit, E3.Mul, updateC]
  have hop : ProvableStruct.eval env.toEnvironment input_var.2 = input.2 :=
    congrArg Prod.snd h_input
  rw [hop]
  rcases h_assumptions with ⟨he, hr⟩
  rcases he with he | he <;> rcases hr with hr | hr <;> simp_all

def circuit (n : Nat) [NeZero n] :
    GeneralFormalCircuit (F P) (Input n) (ProvableVector Ext n) where
  main := main n
  elaborated := elaborated n
  Spec x o _ := Spec x o
  ProverAssumptions x _ _ := (x.2.enabled = 0 ∨ x.2.enabled = 1) ∧
    (x.2.run = 0 ∨ x.2.run = 1)
  ProverSpec _ _ _ := True
  soundness := soundness n
  completeness := completeness n

theorem zeroFlag_words (x : Ext (F P)) :
    zeroFlag x = K9Batch.bitOf (OnBytes.isZeroE (K9Batch.eOf x)) :=
  K9RunZero.flag (show K9RunZero.Spec x (zeroFlag x) from rfl)

theorem active_cases {op : Op (F P)}
    (he : op.enabled = 0 ∨ op.enabled = 1) (hr : op.run = 0 ∨ op.run = 1) :
    active op = if op.enabled = 1 ∧
      ¬(op.run = 1 ∧ OnBytes.isZeroE (K9Batch.eOf op.coefficient) = true) then 1 else 0 := by
  rw [active, zeroFlag_words]
  rcases he with he | he <;> rcases hr with hr | hr <;>
    cases hz : OnBytes.isZeroE (K9Batch.eOf op.coefficient) <;>
    simp [he, hr, hz, K9Batch.bitOf]

theorem scaled_zero (w : Ext (F P)) : scaled 0 w = ⟨0,0,0⟩ := by simp [scaled]

theorem scaled_one (w : Ext (F P)) : scaled 1 w = w := by cases w; simp [scaled]

theorem update_zero {n : Nat} {v : Vector (Ext (F P)) n} {op : Op (F P)}
    {o : Vector (Ext (F P)) n}
    (hs : UpdateSpec (updateInput v op ⟨0,0,0⟩) o) : words o = words v := by
  apply congrArg words
  apply Vector.ext
  intro i hi
  have h := hs ⟨i,hi⟩
  have ht : toE o[i] = toE v[i] := by
    unfold CellSpec cellAt updateInput at h
    change toE o[i] = if _ then toE v[i] + (0 : Cb.Gl.E) * _ else toE v[i] at h
    simpa only [zero_mul, add_zero, ite_self] using h
  exact congrArg (fun z : Cb.Gl.E => (⟨z.c0,z.c1,z.c2⟩ : Ext (F P))) ht

def applyOp (a : Array OnBytes.E) (op : Op (F P)) : Array OnBytes.E :=
  if op.enabled = 1 ∧ ¬(op.run = 1 ∧ OnBytes.isZeroE (K9Batch.eOf op.coefficient) = true)
  then a.modify op.address.val fun v => OnBytes.addE v
    (OnBytes.mulE (OnBytes.mulE (K9Batch.eOf op.left) (K9Batch.eOf op.right))
      (K9Batch.eOf op.coefficient))
  else a

theorem word_effect {n : Nat} (hn : n ≤ P) {x : Input n (F P)}
    {o : Vector (Ext (F P)) n} (hs : Spec x o) : words o = applyOp (words x.1) x.2 := by
  rcases hs with ⟨he,hr,factor,hf,hu⟩
  have ha := active_cases he hr
  unfold applyOp
  split
  · rename_i hb
    rw [if_pos hb] at ha
    rw [ha, scaled_one] at hu
    rw [update_words hn hu]
    have hfactor := K9WordEffects.run_factor_words hf rfl rfl
    simp only [updateInput, hfactor]
  · rename_i hb
    rw [if_neg hb] at ha
    rw [ha, scaled_zero] at hu
    exact update_zero hu

theorem localLength (n : Nat) [NeZero n] (x : Var (Input n) (F P)) :
    (circuit n).localLength x = 16 + 5 * n := by
  simp [circuit, main, K9RunZero.circuit, K9RunZero.main, K9WordRows.selectC,
    K9WordRows.selectMain, E3.Mul, E3.mulMain, updateC, updateMain,
    cellC, cellMain, selectC, selectMain, E3.MAdd, E3.maddMain, E3.witnessEq,
    circuit_norm, Nat.mul_comm, ← Nat.add_assoc] <;> omega

end FlashVerify.Lane.Batch.K9StaticUpdates
