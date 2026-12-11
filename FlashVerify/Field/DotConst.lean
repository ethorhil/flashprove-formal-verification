import FlashVerify.Field.EqTable

/-!
# A dot product with constant words

`DotConst n w`: Σ_{t<n} w_t · e_t for n cells e_t of E and n constant base-field words w_t (a fixed
table's entries). Linear: three witness cells, each constrained to a sum of n terms. With `EqTable`
this is FlashProve's table value `tableAt` = Σ_t τ[t] · eqTab(u)[t] (docs/tables-design.md).
-/

namespace FlashVerify.E3

/-- The sum of a list of expressions. -/
def exprSum : List (Expression (F P)) → Expression (F P)
  | [] => 0
  | x :: l => x + exprSum l

theorem eval_exprSum (env : Environment (F P)) :
    ∀ l : List (Expression (F P)), Expression.eval env (exprSum l) = (l.map (Expression.eval env)).sum
  | [] => by simp [exprSum, circuit_norm]
  | x :: l => by simp [exprSum, circuit_norm, eval_exprSum env l]

/-- Σ_t w_t · e_t, coordinate by coordinate, as expressions. -/
def dotExpr (n : ℕ) (w : Fin n → F P) (e : Vector (Var Ext (F P)) n) : Var Ext (F P) :=
  ⟨exprSum ((List.finRange n).map fun t => Expression.const (w t) * e[t].c0),
   exprSum ((List.finRange n).map fun t => Expression.const (w t) * e[t].c1),
   exprSum ((List.finRange n).map fun t => Expression.const (w t) * e[t].c2)⟩

def dotMain (n : ℕ) (w : Fin n → F P) (e : Var (ProvableVector Ext n) (F P)) :
    Circuit (F P) (Var Ext (F P)) :=
  witnessEq (dotExpr n w e)

instance dotElaborated (n : ℕ) (w : Fin n → F P) :
    ElaboratedCircuit (F P) (ProvableVector Ext n) Ext (dotMain n w) := by
  elaborate_circuit

def dotSpec (n : ℕ) (w : Fin n → F P) (e : Vector (Ext (F P)) n) (o : Ext (F P)) : Prop :=
  toE o = ((List.finRange n).map fun t => (w t : Cb.Gl.F) • toE e[t]).sum

theorem sum_c0 {α : Type} (f : α → Cb.Gl.E) : ∀ l : List α, (l.map f).sum.c0 = (l.map fun t => (f t).c0).sum
  | [] => rfl
  | x :: l => by simp [Code.Cubic.add_c0, sum_c0 f l]
theorem sum_c1 {α : Type} (f : α → Cb.Gl.E) : ∀ l : List α, (l.map f).sum.c1 = (l.map fun t => (f t).c1).sum
  | [] => rfl
  | x :: l => by simp [Code.Cubic.add_c1, sum_c1 f l]
theorem sum_c2 {α : Type} (f : α → Cb.Gl.E) : ∀ l : List α, (l.map f).sum.c2 = (l.map fun t => (f t).c2).sum
  | [] => rfl
  | x :: l => by simp [Code.Cubic.add_c2, sum_c2 f l]

theorem dot_soundness (n : ℕ) (w : Fin n → F P) :
    Soundness (F P) (dotMain n w) (fun _ => True) (dotSpec n w) := by
  circuit_proof_start [dotMain, witnessEq, dotExpr]
  obtain ⟨h0, h1, h2⟩ := h_holds
  have he : ∀ t : Fin n, ProvableStruct.eval env input_var[t.val] = input[t.val] := by
    intro t
    rw [← h_input, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hc : ∀ t : Fin n, Expression.eval env input_var[t.val].c0 = input[t.val].c0 ∧
      Expression.eval env input_var[t.val].c1 = input[t.val].c1 ∧
      Expression.eval env input_var[t.val].c2 = input[t.val].c2 := by
    intro t
    have := he t
    rw [← this]
    simp [circuit_norm, explicit_provable_type]
  apply Code.Cubic.ext
  · simp only [toE, sum_c0, Code.Cubic.smul_c0]
    rw [h0, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm, (hc t).1]
  · simp only [toE, sum_c1, Code.Cubic.smul_c1]
    rw [h1, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm, (hc t).2.1]
  · simp only [toE, sum_c2, Code.Cubic.smul_c2]
    rw [h2, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm, (hc t).2.2]

theorem dot_completeness (n : ℕ) (w : Fin n → F P) :
    Completeness (F P) (dotMain n w) (fun _ => True) := by
  circuit_proof_start [dotMain, witnessEq, dotExpr]
  simp_all

/-- **A dot product with constant words** w (a fixed table's entries) in E. -/
def DotConst (n : ℕ) (w : Fin n → F P) : FormalCircuit (F P) (ProvableVector Ext n) Ext where
  main := dotMain n w
  Spec := dotSpec n w
  soundness := dot_soundness n w
  completeness := dot_completeness n w

end FlashVerify.E3
