import FlashVerify.Lane.Batch.K9StaticProgram
import FlashVerify.Lane.Batch.K9StaticPowers

/-! Fixed instruction schedules with computed claim powers. A source operand cannot substitute
for a claim weight: each instruction's left factor is wired from the power table. Exponents,
source references and run tags are plan constants; enables and addresses are input cells.
Fork decoding, claim guards and the plan/claim correspondence are separate remaining duties.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9WeightedProgram

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext toE)
open K9WordRows

structure Instruction (c d : Nat) where
  exponent : Fin (d+2)
  right : Fin c
  coefficient : Fin c
  run : Bool

structure Input (n c m : Nat) (F : Type) where
  initial : Vector (Ext F) n
  theta : Ext F
  sources : Vector (Ext F) c
  controls : Vector (K9StaticProgram.Control F) m
deriving ProvableStruct

def compile {c d m : Nat} (plan : Vector (Instruction c d) m) :
    Vector (K9StaticProgram.Instruction (c+(d+2))) m :=
  plan.map fun i => ⟨⟨c+i.exponent.val,by have := i.exponent.isLt; omega⟩,
    ⟨i.right.val,by have := i.right.isLt; omega⟩,
    ⟨i.coefficient.val,by have := i.coefficient.isLt; omega⟩,i.run⟩

def withPowers {K : Type} {n c m d : Nat} (x : Input n c m K)
    (p : Vector (Ext K) (d+2)) : K9StaticProgram.Input n (c+(d+2)) m K :=
  ⟨x.initial,x.sources ++ p,x.controls⟩

def main (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) (x : Var (Input n c m) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  let powers ← K9StaticPowers.circuit d x.theta
  K9StaticProgram.circuit n (c+(d+2)) m (compile plan) hn (withPowers x powers)

instance elaborated (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) :
    ElaboratedCircuit (F P) (Input n c m) (ProvableVector Ext n)
      (main n c m d hn plan) := by elaborate_circuit

def Spec {n c m d : Nat} (plan : Vector (Instruction c d) m) (x : Input n c m (F P))
    (o : Vector (Ext (F P)) n) : Prop :=
  ∃ powers : Vector (Ext (F P)) (d+2), K9StaticPowers.Spec x.theta powers ∧
    K9StaticProgram.Spec (compile plan) (withPowers x powers) o

theorem soundness (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) :
    GeneralFormalCircuit.Soundness (F P) (main n c m d hn plan) (fun _ _ => True)
      (fun x o _ => Spec plan x o) := by
  circuit_proof_start [main, K9StaticPowers.circuit, K9StaticProgram.circuit, withPowers]
  have hsources : eval env input_var_sources = input_sources := by tauto
  have happ {a b : Nat} (v : Vector (Ext (Expression (F P))) a)
      (w : Vector (Ext (Expression (F P))) b) :
      (eval env (v ++ w) : Vector (Ext (F P)) (a+b)) =
        (eval env v : Vector (Ext (F P)) a) ++ (eval env w : Vector (Ext (F P)) b) := by
    simp only [eval_vector, Vector.map_append]
  refine ⟨_,h_holds.1,?_⟩
  simpa only [happ, hsources] using h_holds.2

theorem completeness (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) :
    GeneralFormalCircuit.Completeness (F P) (main n c m d hn plan)
      (fun x _ _ => ∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1)
      (fun _ _ _ => True) := by
  circuit_proof_start [main, K9StaticPowers.circuit, K9StaticProgram.circuit, withPowers]
  exact h_assumptions

def circuit (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) :
    GeneralFormalCircuit (F P) (Input n c m) (ProvableVector Ext n) where
  main := main n c m d hn plan
  elaborated := elaborated n c m d hn plan
  Spec x o _ := Spec plan x o
  ProverAssumptions x _ _ := ∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1
  ProverSpec _ _ _ := True
  soundness := soundness n c m d hn plan
  completeness := completeness n c m d hn plan

def powers {d : Nat} (theta : Ext (F P)) : Vector (Ext (F P)) (d+2) :=
  Vector.mapFinRange (d+2) fun j => K9AddRows.cell (toE theta ^ j.val)

theorem powers_exact {d : Nat} {theta : Ext (F P)}
    {v : Vector (Ext (F P)) (d+2)} (h : K9StaticPowers.Spec theta v) : v = powers theta := by
  apply Vector.ext
  intro j hj
  have ht := h ⟨j,hj⟩
  have he : toE v[j] = toE (powers theta)[j] := by
    simpa only [powers, Vector.getElem_mapFinRange, K9AddRows.toE_cell] using ht
  exact congrArg (fun z : Cb.Gl.E => (⟨z.c0,z.c1,z.c2⟩ : Ext (F P))) he

theorem power_row {d : Nat} {theta : Ext (F P)}
    {v : Vector (Ext (F P)) (d+2)} (h : K9StaticPowers.Spec theta v)
    (j : Fin (d+1)) :
    E3.mulSpec ⟨v[j.val],theta⟩ v[j.val+1] := by
  change toE v[j.val+1] = toE v[j.val] * toE theta
  have h0 : toE v[j.val] = toE theta ^ j.val := by
    simpa only [Fin.getElem_fin] using h ⟨j.val,by have := j.isLt; omega⟩
  have h1 : toE v[j.val+1] = toE theta ^ (j.val+1) := by
    simpa only [Fin.getElem_fin] using h ⟨j.val+1,by omega⟩
  rw [h1,h0]
  exact pow_succ _ _

/-- The checked table supplies the exact upstream claim weight at the plan's exponent.
The theta source and exponent/claim correspondence are the layout's source duties. -/
theorem weight_word {d : Nat} {theta : Ext (F P)}
    {v : Vector (Ext (F P)) (d+2)} (h : K9StaticPowers.Spec theta v)
    (f : OnBytes.Model.Fork) (cl : VerifiableInference.Desc.Claim) (j : Fin (d+2))
    (ht : toE theta = OnBytes.Slice.readE f.theta) (hj : j.val = K9Sums.expOf f cl) :
    K9Batch.eOf v[j] = K9Sums.wOf f cl := by
  apply K9WordEffects.exact_of_read
  · rw [K9Sums.wOf_eq]
    exact canonE_powE _ _
  · rw [K9Sums.read_wOf, ← ht, ← hj]
    exact h j

/-- The final bank is an exact word program whose weights come from theta, with no free
intermediate power or arithmetic-trace premise. -/
theorem word_effect {n c m d : Nat} {plan : Vector (Instruction c d) m}
    {x : Input n c m (F P)} {o : Vector (Ext (F P)) n} (hs : Spec plan x o) :
    (∀ j : Fin m, x.controls[j].enabled = 0 ∨ x.controls[j].enabled = 1) ∧
      words o = (K9StaticProgram.opsOf (compile plan) (withPowers x (powers x.theta))).toList.foldl
        K9StaticUpdates.applyOp (words x.initial) := by
  obtain ⟨p,hp,hs⟩ := hs
  rw [powers_exact hp] at hs
  exact hs

theorem localLength (n c m d : Nat) [NeZero n] [NeZero m] (hn : n ≤ P)
    (plan : Vector (Instruction c d) m) (x : Var (Input n c m) (F P)) :
    (circuit n c m d hn plan).localLength x = 3*(d+1)+(16+5*n)*m := by
  simp [circuit, main, K9StaticPowers.circuit, K9StaticPowers.main, getOffset,
    K9StaticProgram.circuit, K9StaticProgram.main, K9StaticUpdates.circuit,
    K9StaticUpdates.main, K9RunZero.circuit, K9RunZero.main, selectC, selectMain,
    E3.Mul, E3.mulMain, updateC, updateMain, cellC, cellMain, E3.MAdd, E3.maddMain,
    E3.witnessEq, circuit_norm, Nat.mul_comm, ← Nat.add_assoc]

end FlashVerify.Lane.Batch.K9WeightedProgram
