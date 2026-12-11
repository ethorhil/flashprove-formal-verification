import FlashVerify.Field.EqEval
import OnBytes.Slice.ProgMle

/-!
# The table of all equality weights of a point in E

FlashProve's `eqTable z` (`OnBytes/Field/Mle.lean`) starts from [1] and, for each coordinate x of z,
doubles the table: the old table times (1 − x), then the old table times x. Entry i is then
`OnBytes.Slice.eqW k z i` = ∏_t (z_t if bit t of i is 1, else 1 − z_t) (`readV_eqTable`).

`TabStep m`: one doubling step on a table of m entries: m `Mul` gadgets (x times each entry); the
lower half is the entry minus that product (linear, no cells).
-/

namespace FlashVerify.E3

structure TabIn (m : ℕ) (F : Type) where
  T : Vector (Ext F) m
  x : Ext F
deriving ProvableStruct

def tabMain (m : ℕ) (i : Var (TabIn m) (F P)) : Circuit (F P) (Var (ProvableVector Ext (m + m)) (F P)) := do
  let hi ← Circuit.map i.T fun w => Mul ⟨w, i.x⟩
  return (i.T.zipWith subV hi) ++ hi

instance tabElaborated (m : ℕ) : ElaboratedCircuit (F P) (TabIn m) (ProvableVector Ext (m + m)) (tabMain m) := by
  elaborate_circuit

def tabSpec (m : ℕ) (i : TabIn m (F P)) (o : Vector (Ext (F P)) (m + m)) : Prop :=
  ∀ (j : ℕ) (hj : j < m + m),
    toE o[j] = if h : j < m then toE i.T[j] * (1 - toE i.x) else toE i.T[j - m] * toE i.x

theorem tab_soundness (m : ℕ) : Soundness (F P) (tabMain m) (fun _ => True) (tabSpec m) := by
  circuit_proof_start [tabMain, Mul, mulSpec]
  obtain ⟨hT0, hx0, hx1, hx2⟩ := h_input
  set X := toE ⟨input_x_c0, input_x_c1, input_x_c2⟩ with hX
  have hT : ∀ j (hj : j < m), toE (ProvableStruct.eval env input_var_T[j]) = toE input_T[j] := by
    intro j hj
    rw [← hT0, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hH : ∀ j (hj : j < m), toE (ProvableStruct.eval env
      (⟨var ⟨i₀ + j * 3⟩, var ⟨i₀ + j * 3 + 1⟩, var ⟨i₀ + j * 3 + 1 + 1⟩⟩ : Var Ext (F P))) =
      toE input_T[j] * X := by
    intro j hj
    have := h_holds ⟨j, hj⟩
    rw [hT j hj] at this
    simpa [circuit_norm, explicit_provable_type] using this
  have hsub : ∀ (A B : Var Ext (F P)), toE (ProvableStruct.eval env (subV A B)) =
      toE (ProvableStruct.eval env A) - toE (ProvableStruct.eval env B) := by
    intro A B
    apply Code.Cubic.ext <;> simp [subV, toE, circuit_norm, explicit_provable_type]
  intro j hj
  rw [eval_vector, Vector.getElem_map, Vector.getElem_append]
  split
  · rename_i hjm
    rw [Vector.getElem_zipWith, ProvableStruct.eval_eq_eval, hsub, Vector.getElem_mapIdx,
      hH j hjm, hT j hjm]
    ring
  · rename_i hjm
    rw [Vector.getElem_mapIdx, ProvableStruct.eval_eq_eval, hH (j - m) (by omega)]

/-! ## FlashProve's weights, one coordinate at a time -/

/-- Adding a coordinate: below 2^j the new top bit is 0 (factor 1 − z_j), above it is 1 (factor
z_j). -/
theorem eqW_succ (j : ℕ) (z : ℕ → Cb.Gl.E) (i : ℕ) (hi : i < 2 ^ (j + 1)) :
    OnBytes.Slice.eqW (j + 1) z i =
      if i < 2 ^ j then OnBytes.Slice.eqW j z i * (1 - z j)
      else OnBytes.Slice.eqW j z (i - 2 ^ j) * z j := by
  simp only [OnBytes.Slice.eqW_def, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  by_cases h : i < 2 ^ j
  · have hb : i.testBit j = false := Nat.testBit_lt_two_pow h
    rw [if_pos h, hb]; simp
  · have hj1 : i / 2 ^ j = 1 := by
      rw [pow_succ] at hi
      apply Nat.div_eq_of_lt_le <;> omega
    have hb : i.testBit j = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hj1]; rfl
    rw [if_neg h, hb, if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    have hti : t.val < j := t.isLt
    have ht : (i - 2 ^ j).testBit t = i.testBit t := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      congr 2
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ j = 2 ^ t.val * (2 * q) :=
        ⟨2 ^ (j - t.val - 1), by rw [← pow_succ', ← pow_add]; congr 1; omega⟩
      have hge : 2 ^ j ≤ i := by omega
      have e1 : i = (i - 2 ^ j) + 2 ^ t.val * (2 * q) := by omega
      conv_rhs => rw [e1]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      omega
    rw [ht]

theorem tab_completeness (m : ℕ) : Completeness (F P) (tabMain m) (fun _ => True) := by
  circuit_proof_start [tabMain, Mul]

/-- One doubling step of the table. -/
def TabStep (m : ℕ) : FormalCircuit (F P) (TabIn m) (ProvableVector Ext (m + m)) where
  main := tabMain m
  Spec := tabSpec m
  soundness := tab_soundness m
  completeness := tab_completeness m

/-! ## The table of a point with k coordinates -/

/-- The table's spec: entry i is FlashProve's weight `eqW k z i`. -/
def eqTabSpec (k : ℕ) (z : Vector (Ext (F P)) k) (o : Vector (Ext (F P)) (2 ^ k)) : Prop :=
  ∀ (i : ℕ) (hi : i < 2 ^ k), toE o[i] = OnBytes.Slice.eqW k (fun t => toE (z.toList.getD t ⟨0, 0, 0⟩)) i

theorem two_pow_succ' (k : ℕ) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; omega

/-- From the table of the first k coordinates, the table of k + 1. -/
def succMain (k : ℕ) (prev : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)))
    (z : Var (ProvableVector Ext (k + 1)) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext (2 ^ (k + 1))) (F P)) := do
  let T ← prev z.pop
  let o ← TabStep (2 ^ k) ⟨T, z[k]⟩
  return o.cast (two_pow_succ' k)

instance succElaborated (k : ℕ) (prev : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k))) :
    ElaboratedCircuit (F P) (ProvableVector Ext (k + 1)) (ProvableVector Ext (2 ^ (k + 1))) (succMain k prev) := by
  elaborate_circuit

/-- The step's arithmetic on values. -/
theorem succ_math (k : ℕ) (z : Vector (Ext (F P)) (k + 1)) (T : Vector (Ext (F P)) (2 ^ k))
    (O : Vector (Ext (F P)) (2 ^ k + 2 ^ k)) (hT : eqTabSpec k z.pop T)
    (hO : ∀ (j : ℕ) (hj : j < 2 ^ k + 2 ^ k), toE O[j] =
      if h : j < 2 ^ k then toE T[j] * (1 - toE z[k]) else toE T[j - 2 ^ k] * toE z[k]) :
    eqTabSpec (k + 1) z (O.cast (two_pow_succ' k)) := by
  intro i hi
  have hz : ∀ t, t < k → (z.pop.toList.getD t ⟨0, 0, 0⟩) = z.toList.getD t ⟨0, 0, 0⟩ := by
    intro t ht
    have ht' : t < k + 1 := by omega
    simp [List.getD_eq_getElem?_getD, ht, ht']
  have hzk : toE z[k] = toE (z.toList.getD k ⟨0, 0, 0⟩) := by
    simp [List.getD_eq_getElem?_getD]
  rw [Vector.getElem_cast, hO i (by rw [two_pow_succ']; exact hi), eqW_succ k _ i hi]
  have hW : ∀ m, OnBytes.Slice.eqW k (fun t => toE (z.pop.toList.getD t ⟨0, 0, 0⟩)) m =
      OnBytes.Slice.eqW k (fun t => toE (z.toList.getD t ⟨0, 0, 0⟩)) m := by
    intro m
    simp only [OnBytes.Slice.eqW_def]
    apply Finset.prod_congr rfl
    intro t _
    rw [hz t.val t.isLt]
  split
  · rename_i h
    rw [hT i h, hzk]; exact congrArg (· * _) (hW _)
  · rename_i h
    rw [hT (i - 2 ^ k) (by rw [pow_succ] at hi; omega), hzk]; exact congrArg (· * _) (hW _)

theorem eval_cast {n m : ℕ} (env : Environment (F P)) (v : Var (ProvableVector Ext n) (F P)) (h : n = m) :
    eval env (v.cast h) = (eval env v).cast h := by
  subst h; rfl

theorem succ_soundness (k : ℕ) (prev : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)))
    (hA : ∀ z, prev.Assumptions z) (hS : ∀ z o, prev.Spec z o → eqTabSpec k z o) :
    Soundness (F P) (succMain k prev) (fun _ => True) (eqTabSpec (k + 1)) := by
  circuit_proof_start [succMain, TabStep, tabSpec]
  obtain ⟨hp, ho⟩ := h_holds
  have hT := hS _ _ (hp (hA _))
  have hpop : eval env (Vector.pop input_var) = input.pop := by
    rw [← h_input, eval_vector, eval_vector]
    ext i hi
    simp
  have hk : toE (ProvableStruct.eval env input_var[k]) = toE input[k] := by
    rw [← h_input, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hT' : eqTabSpec k input.pop (eval env (prev.output (Vector.pop input_var) i₀)) := by
    convert hT using 1; exact hpop.symm
  rw [eval_cast]
  refine ⟨?_, Or.inr (hA _)⟩
  exact succ_math k input _ _ hT' (fun j hj => by rw [← hk]; exact ho j hj)

theorem succ_completeness (k : ℕ) (prev : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)))
    (hA : ∀ z, prev.Assumptions z) :
    Completeness (F P) (succMain k prev) (fun _ => True) := by
  circuit_proof_start [succMain, TabStep]
  exact hA _

/-- The step as a circuit, given the table circuit for k coordinates and its spec. -/
def eqTabSucc (k : ℕ) (prev : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)))
    (hA : ∀ z, prev.Assumptions z) (hS : ∀ z o, prev.Spec z o → eqTabSpec k z o)
    (hR : prev.channelsWithRequirements = []) :
    FormalCircuit (F P) (ProvableVector Ext (k + 1)) (ProvableVector Ext (2 ^ (k + 1))) where
  main := succMain k prev
  Spec := eqTabSpec (k + 1)
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [succMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [hR]
  soundness := succ_soundness k prev hA hS
  completeness := succ_completeness k prev hA

/-- No coordinates: the table [1]. -/
def tab0Main (_ : Var (ProvableVector Ext 0) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext (2 ^ 0)) (F P)) :=
  pure (#v[oneV].cast (by norm_num))

instance tab0Elaborated : ElaboratedCircuit (F P) (ProvableVector Ext 0) (ProvableVector Ext (2 ^ 0)) tab0Main := by
  elaborate_circuit

theorem tab0_soundness : Soundness (F P) tab0Main (fun _ => True) (eqTabSpec 0) := by
  circuit_proof_start [tab0Main]
  intro i hi
  have : i = 0 := by omega
  subst this
  rw [eval_cast]
  simp only [Vector.getElem_cast, OnBytes.Slice.eqW_def, Finset.univ_eq_empty, Finset.prod_empty]
  apply Code.Cubic.ext <;> simp [toE, oneV, circuit_norm, explicit_provable_type, eval_vector]

def eqTab0 : FormalCircuit (F P) (ProvableVector Ext 0) (ProvableVector Ext (2 ^ 0)) where
  main := tab0Main
  Spec := eqTabSpec 0
  soundness := tab0_soundness
  completeness := by circuit_proof_start [tab0Main]

/-- The table circuit for k coordinates, with its facts. -/
def eqTableP : (k : ℕ) → { c : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)) //
    (∀ z, c.Assumptions z) ∧ (∀ z o, c.Spec z o → eqTabSpec k z o) ∧ c.channelsWithRequirements = [] }
  | 0 => ⟨eqTab0, fun _ => trivial, fun _ _ h => h, rfl⟩
  | k + 1 =>
    let r := eqTableP k
    ⟨eqTabSucc k r.1 r.2.1 r.2.2.1 r.2.2.2, fun _ => trivial, fun _ _ h => h, rfl⟩

/-- **The table of all equality weights** of a point with k coordinates in E: entry i is FlashProve's
`eqW k z i`, as `eqTable` computes it (`OnBytes.Slice.readV_eqTable`). About 3 · 2^k cells. -/
def EqTable (k : ℕ) : FormalCircuit (F P) (ProvableVector Ext k) (ProvableVector Ext (2 ^ k)) :=
  (eqTableP k).1

theorem eqTable_spec (k : ℕ) {z : Vector (Ext (F P)) k} {o : Vector (Ext (F P)) (2 ^ k)}
    (h : (EqTable k).Spec z o) : eqTabSpec k z o := (eqTableP k).2.2.1 z o h

end FlashVerify.E3
