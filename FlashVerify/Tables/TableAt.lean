import FlashVerify.Field.DotConst

/-!
# A fixed table as a multilinear polynomial at a point

FlashProve's lookup reads each call's table only through `Forest.tableAt c u`
(`OnBytes/Model/Look.lean:283`): Σ_t τ[t] · eqTab(u)[t], where `eqTab` (`OnBytes/Model/Frame.lean:112`)
gives coordinate 0 of u to the TOP bit of t. `EqTable` gives coordinate 0 to the lowest bit, so the
circuit feeds it the reversed point (wiring only).

`TableAt k w`: EqTable k on u reversed, then DotConst (2^k) w. Spec: Σ_t w_t · eqW k (u reversed) t.

The tie (namespace `FlashVerify.Tables`): `readE_tableBody` reads `tableAt`'s body in E, and
`tableBody_of_spec` says the circuit's output is that value when the words are FlashProve's τ words
(`toF`). The last link, `Forest.tableAt c u = tableBody rows u` when `c.tau = some rows`, is by
unfolding, and waits for `OnBytes.Model.Look` to be built.
-/

namespace FlashVerify.E3

/-- The point's coordinates, the last one first, read in E. -/
def revPt (k : ℕ) (u : Vector (Ext (F P)) k) : ℕ → Cb.Gl.E :=
  fun j => toE (u.reverse.toList.getD j ⟨0, 0, 0⟩)

/-- Σ_{t < 2^k} w_t · eqW k (u reversed) t: the table with words w at the point u. -/
def tableVal (k : ℕ) (w : Fin (2 ^ k) → F P) (u : Vector (Ext (F P)) k) : Cb.Gl.E :=
  ((List.finRange (2 ^ k)).map fun t => (w t : Cb.Gl.F) • OnBytes.Slice.eqW k (revPt k u) t.val).sum

def tableMain (k : ℕ) (w : Fin (2 ^ k) → F P) (u : Var (ProvableVector Ext k) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let T ← EqTable k u.reverse
  DotConst (2 ^ k) w T

instance tableElaborated (k : ℕ) (w : Fin (2 ^ k) → F P) :
    ElaboratedCircuit (F P) (ProvableVector Ext k) Ext (tableMain k w) := by
  elaborate_circuit

def tableSpec (k : ℕ) (w : Fin (2 ^ k) → F P) (u : Vector (Ext (F P)) k) (o : Ext (F P)) : Prop :=
  toE o = tableVal k w u

theorem eqTable_assumptions (k : ℕ) (z : Vector (Ext (F P)) k) : (EqTable k).Assumptions z :=
  (eqTableP k).2.1 z

theorem table_soundness (k : ℕ) (w : Fin (2 ^ k) → F P) :
    Soundness (F P) (tableMain k w) (fun _ => True) (tableSpec k w) := by
  circuit_proof_start [tableMain, DotConst, dotSpec]
  obtain ⟨hT, hD⟩ := h_holds
  have hrev : eval env (Vector.reverse input_var) = input.reverse := by
    rw [← h_input, eval_vector, eval_vector]
    ext i hi
    simp
  rw [hrev] at hT
  have hS := eqTable_spec k (hT (eqTable_assumptions k _))
  refine ⟨?_, Or.inr (eqTable_assumptions k _)⟩
  refine hD.trans ?_
  simp only [tableVal]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [hrev] at *
  rw [hS t.val t.isLt]
  rfl

theorem table_completeness (k : ℕ) (w : Fin (2 ^ k) → F P) :
    Completeness (F P) (tableMain k w) (fun _ => True) := by
  circuit_proof_start [tableMain, DotConst]
  exact eqTable_assumptions k _

/-- **A fixed table with words w, at the point u** (k coordinates in E, coordinate 0 the top bit of
the row number, as FlashProve's `eqTab` has it): Σ_t w_t · eqW k (u reversed) t. About 3 · 2^k + 3
cells: the equality table, then one linear sum. -/
def TableAt (k : ℕ) (w : Fin (2 ^ k) → F P) : FormalCircuit (F P) (ProvableVector Ext k) Ext where
  main := tableMain k w
  Spec := tableSpec k w
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [tableMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP k).2.2.2]
  soundness := table_soundness k w
  completeness := table_completeness k w

end FlashVerify.E3

/-! ## FlashProve's `tableAt`, read in E

`Forest.tableAt c u` with `c.tau = some rows` (`OnBytes/Model/Look.lean:283`) is
`(List.range et.size).foldl (fun s t => addE s (scaleE (rows.getD t 0) (et.getD t zeroE))) zeroE`
with `et = eqTab u`, and `eqTab u = u.foldl eqTabStep #[oneE]` (`OnBytes/Model/Frame.lean:104,112`).
`OnBytes.Model.Look` is not built yet, so the lemmas below are stated on those bodies, with the step's
two entries as functions; the last link (`Forest.tableAt c u = tableBody rows u`) is by unfolding. -/

namespace FlashVerify.Tables
open OnBytes OnBytes.Slice FlashVerify.E3

/-- A fold that pushes two entries for each entry a: g a, then h a. -/
theorem foldl_push2 (g h : E → E) (t acc : Array E) :
    (t.foldl (fun n a => (n.push (g a)).push (h a)) acc).toList =
      acc.toList ++ t.toList.flatMap (fun a => [g a, h a]) := by
  rw [← Array.foldl_toList]
  generalize t.toList = l
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Entry t of such a list: g or h of entry t / 2. -/
theorem readL_flatMap2 (g h : E → E) : ∀ (l : List E) (t : ℕ), t < 2 * l.length →
    readL (l.flatMap fun a => [g a, h a]) t =
      readE (if t % 2 = 0 then g (l.getD (t / 2) zeroE) else h (l.getD (t / 2) zeroE))
  | [], t, ht => by simp at ht
  | a :: l, t, ht => by
    rw [List.flatMap_cons]
    match t with
    | 0 => rfl
    | 1 => rfl
    | t + 2 =>
      have ht' : t < 2 * l.length := by simp at ht; omega
      show readL (l.flatMap fun a => [g a, h a]) t = _
      rw [readL_flatMap2 g h l t ht']
      have e1 : (t + 2) % 2 = t % 2 := by omega
      have e2 : (t + 2) / 2 = t / 2 + 1 := by omega
      rw [e1, e2]
      rfl

/-- FlashProve's table of weights, on lists: each step doubles the table, entry a becoming
a − a·x, a·x (`eqTabStep`). -/
def tabL (z : List E) : List E :=
  z.foldl (fun T x => T.flatMap fun a => [subE a (mulE a x), mulE a x]) [oneE]

theorem tabL_snoc (z : List E) (x : E) :
    tabL (z ++ [x]) = (tabL z).flatMap fun a => [subE a (mulE a x), mulE a x] := by
  simp [tabL, List.foldl_append]

theorem length_tabL : ∀ z : List E, (tabL z).length = 2 ^ z.length := by
  intro z
  induction z using List.reverseRecOn with
  | nil => rfl
  | append_singleton z x ih =>
    rw [tabL_snoc, List.length_flatMap, List.length_append, List.length_singleton, pow_succ]
    simp [ih]

/-- The weight with a new lowest coordinate. -/
theorem eqW_succ_low (n : ℕ) (z : ℕ → Cb.Gl.E) (t : ℕ) :
    eqW (n + 1) z t = (if t % 2 = 1 then z 0 else 1 - z 0) * eqW n (fun j => z (j + 1)) (t / 2) := by
  simp only [eqW_def, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Nat.testBit_zero,
    Nat.testBit_div_two]
  congr 1
  by_cases h : t % 2 = 1 <;> simp [h]

/-- **Entry t of FlashProve's table of weights**: coordinate j of z goes with bit (len − 1 − j) of t,
that is, eqW of the reversed point. -/
theorem readL_tabL : ∀ (z : List E) (t : ℕ), t < 2 ^ z.length →
    readL (tabL z) t = eqW z.length (fun j => readL z.reverse j) t := by
  intro z
  induction z using List.reverseRecOn with
  | nil =>
    intro t ht
    have : t = 0 := by simpa using ht
    subst this
    simp [tabL, eqW_def, readL_cons_zero, readE_one]
  | append_singleton z x ih =>
    intro t ht
    rw [List.length_append, List.length_singleton, pow_succ] at ht
    rw [tabL_snoc, readL_flatMap2 _ _ _ _ (by rw [length_tabL]; omega), List.length_append,
      List.length_singleton, eqW_succ_low, List.reverse_append, List.reverse_singleton,
      List.singleton_append, readL_cons_zero]
    have hA : readE ((tabL z).getD (t / 2) zeroE) = eqW z.length (fun j => readL z.reverse j) (t / 2) :=
      ih (t / 2) (by omega)
    have hz : (fun j => readL (x :: z.reverse) (j + 1)) = fun j => readL z.reverse j := by
      funext j; rfl
    rw [hz, ← hA]
    by_cases h : t % 2 = 0
    · rw [if_pos h, if_neg (by omega), readE_sub, readE_mul]; ring
    · rw [if_neg h, if_pos (by omega), readE_mul]; ring

/-- FlashProve's `eqTab` body on arrays (`OnBytes/Model/Frame.lean:104–112`, the `let` unfolded). -/
def eqTabBody (u : Array E) : Array E :=
  u.foldl (fun t zv => t.foldl (fun n a => (n.push (subE a (mulE a zv))).push (mulE a zv))
    (Array.emptyWithCapacity (2 * t.size))) #[oneE]

theorem eqTabBody_toList (u : Array E) : (eqTabBody u).toList = tabL u.toList := by
  unfold eqTabBody tabL
  rw [← Array.foldl_toList]
  generalize u.toList = l
  suffices ∀ (a : Array E) (T : List E), a.toList = T →
      (l.foldl (fun t zv => t.foldl (fun n a => (n.push (subE a (mulE a zv))).push (mulE a zv))
        (Array.emptyWithCapacity (2 * t.size))) a).toList =
      l.foldl (fun T x => T.flatMap fun a => [subE a (mulE a x), mulE a x]) T from this _ _ rfl
  induction l with
  | nil => intro a T h; simpa using h
  | cons x l ih =>
    intro a T h
    simp only [List.foldl_cons]
    apply ih
    rw [foldl_push2, h]
    simp

/-- FlashProve's `tableAt` body for an explicit table (`OnBytes/Model/Look.lean:283–291`). -/
def tableBody (rows : Array UInt64) (u : Array E) : E :=
  (List.range (eqTabBody u).size).foldl
    (fun s t => addE s (scaleE (rows.getD t 0) ((eqTabBody u).getD t zeroE))) zeroE

theorem readE_foldl_dot (rows : Array UInt64) (et : Array E) : ∀ (L : List ℕ) (s : E),
    readE (L.foldl (fun s t => addE s (scaleE (rows.getD t 0) (et.getD t zeroE))) s) =
      readE s + (L.map fun t => toF (rows.getD t 0) • readV et t).sum
  | [], s => by simp
  | t :: L, s => by
    rw [List.foldl_cons, readE_foldl_dot rows et L, readE_add, readE_scale, List.map_cons,
      List.sum_cons, add_assoc]
    rfl

/-- **FlashProve's table value, read in E**: Σ_t τ_t · eqW (u reversed) t. -/
theorem readE_tableBody (rows : Array UInt64) (u : Array E) :
    readE (tableBody rows u) =
      ((List.range (2 ^ u.size)).map fun t =>
        toF (rows.getD t 0) • eqW u.size (fun j => readL u.toList.reverse j) t).sum := by
  have hsize : (eqTabBody u).size = 2 ^ u.size := by
    rw [← Array.length_toList, eqTabBody_toList, length_tabL, Array.length_toList]
  unfold tableBody
  rw [readE_foldl_dot, readE_zero, zero_add, hsize]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [readV_eq_readL, eqTabBody_toList, readL_tabL _ _ (by simpa using ht), Array.length_toList]

theorem eqW_congr (n : ℕ) (z z' : ℕ → Cb.Gl.E) (h : ∀ j, j < n → z j = z' j) (t : ℕ) :
    eqW n z t = eqW n z' t := by
  simp only [eqW_def]
  exact Finset.prod_congr rfl fun j _ => by rw [h j.val j.isLt]

/-- **The circuit computes FlashProve's table value.** If cell j of the circuit's point reads as
coordinate j of u, and the words are FlashProve's τ words read in F, then the circuit's output reads
as `tableAt`'s body (`readE_tableBody`). -/
theorem tableBody_of_spec (k : ℕ) (rows : Array UInt64) (u : Array E) (hu : u.size = k)
    (v : Vector (Ext (F P)) k) (hv : ∀ j (hj : j < k), toE v[j] = readL u.toList j) (o : Ext (F P))
    (h : (TableAt k (fun t => toF (rows.getD t.val 0))).Spec v o) :
    toE o = readE (tableBody rows u) := by
  subst hu
  rw [readE_tableBody]
  refine h.trans ?_
  unfold tableVal
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp]
  congr 1
  apply eqW_congr
  intro j hj
  have hl : u.toList.length = u.size := Array.length_toList
  simp only [revPt, List.getD_eq_getElem?_getD, Vector.toList_reverse, List.getElem?_reverse
    (by simpa using hj), readL]
  rw [List.getElem?_reverse (by simpa using hj), Vector.length_toList, hl,
    List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, Vector.getElem_toList]
  have := hv (u.size - 1 - j) (by omega)
  rw [this, readL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

end FlashVerify.Tables
