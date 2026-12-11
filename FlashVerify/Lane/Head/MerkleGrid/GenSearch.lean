import FlashVerify.Lane.Head.MerkleGrid.Gen

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2W (5): the generator's binary search finds the opening's hint row

Card RC-2W (Head lane). `gridInput` (`GenInput.lean`) reads a grid row's parents from the hint row
its binary search `search` picks. Here:

* `bs`: the search on numbers; **`bs_eq`**: on keys that increase strictly below `n ≤ 2^i`, it
  finds the row `j0 < n` whose key is the target key;
* **`search_spec`**: the IR program `search` (its `let`-steps, evaluated by CLean's
  `Witgen.evalSteps`) computes `bs` on the hint table's keys;
* **`gridInput_par`**: so the parent cells `gridInput` fills evaluate to hint row `j0`'s cells
  `1 + 32 t + q`, when the hint's row count is `n ≤ 2^20`, its keys increase strictly below `n`, and
  the message's key is row `j0`'s key. With `gridRow_par` (those cells are the generated row `gridRow`'s parents
  when the rows are `hintRowOf`) and `gridRow_proverReq` (the generated row `gridRow` meets the circuit's prover
  assumptions), the generator's rows are accepted.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open Witgen

/-! ## The search on numbers -/

/-- The binary search on numbers: `i` halvings from `lo`, keeping the last row `< n` whose key is
`≤ k`. -/
def bs (keyOf : ℕ → ℕ) (n k : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | i + 1, lo =>
    if lo + 2 ^ i < n ∧ ¬ k < keyOf (lo + 2 ^ i) then bs keyOf n k i (lo + 2 ^ i)
    else bs keyOf n k i lo

/-- **The search finds the row.** Keys increasing strictly below `n`, the target `k` the key of row
`j0 < n`, and `lo ≤ j0 < lo + 2^i`: the search ends at `j0`. -/
theorem bs_eq (keyOf : ℕ → ℕ) (n k j0 : ℕ)
    (hinc : ∀ c j, c < j → j < n → keyOf c < keyOf j) (hj : j0 < n) (hk : keyOf j0 = k) :
    ∀ i lo, lo ≤ j0 → j0 < lo + 2 ^ i → bs keyOf n k i lo = j0
  | 0, lo, h1, h2 => by simp only [bs]; simp at h2; omega
  | i + 1, lo, h1, h2 => by
    simp only [bs]
    rw [pow_succ] at h2
    split_ifs with h
    · refine bs_eq keyOf n k j0 hinc hj hk i (lo + 2 ^ i) ?_ (by omega)
      by_contra hc
      have := hinc j0 (lo + 2 ^ i) (by omega) h.1
      exact h.2 (by omega)
    · refine bs_eq keyOf n k j0 hinc hj hk i lo h1 ?_
      by_contra hc
      apply h
      refine ⟨by omega, fun hlt => ?_⟩
      rcases Nat.lt_or_eq_of_le (show lo + 2 ^ i ≤ j0 by omega) with h3 | h3
      · have := hinc _ _ h3 hj; omega
      · rw [h3] at hlt; omega

/-! ## The `let`-steps -/

section Steps
variable (env : ProverEnvironment (F P))

theorem size_evalSteps : ∀ (l : List (Step (F P))) (locals : Array ((F P) ⊕ UInt64)) (idx : ℕ),
    (evalSteps env l locals idx).size = locals.size + l.length
  | [], _, _ => by simp [evalSteps]
  | .letF _ :: l, locals, idx => by
    simp only [evalSteps]; rw [size_evalSteps l]; simp; omega
  | .letU _ :: l, locals, idx => by
    simp only [evalSteps]; rw [size_evalSteps l]; simp; omega

/-- Earlier locals stay. -/
theorem evalSteps_get_lt : ∀ (l : List (Step (F P))) (locals : Array ((F P) ⊕ UInt64)) (idx j : ℕ),
    j < locals.size → (evalSteps env l locals idx)[j]? = locals[j]?
  | [], _, _, _, _ => by simp [evalSteps]
  | .letF _ :: l, locals, idx, j, hj => by
    simp only [evalSteps]
    rw [evalSteps_get_lt l _ idx j (by simp; omega), Array.getElem?_push_lt hj]
    simp [hj]
  | .letU _ :: l, locals, idx, j, hj => by
    simp only [evalSteps]
    rw [evalSteps_get_lt l _ idx j (by simp; omega), Array.getElem?_push_lt hj]
    simp [hj]

theorem evalSteps_append : ∀ (l₁ l₂ : List (Step (F P))) (locals : Array ((F P) ⊕ UInt64)) (idx : ℕ),
    evalSteps env (l₁ ++ l₂) locals idx = evalSteps env l₂ (evalSteps env l₁ locals idx) idx
  | [], _, _, _ => rfl
  | .letF _ :: l₁, l₂, locals, idx => by simp only [List.cons_append, evalSteps]; exact evalSteps_append l₁ l₂ _ idx
  | .letU _ :: l₁, l₂, locals, idx => by simp only [List.cons_append, evalSteps]; exact evalSteps_append l₁ l₂ _ idx

/-- A `letU` step's value, in the context of the steps before it. -/
theorem evalSteps_push_letU (s : Array (Step (F P))) (e : U64Expr (F P)) (idx : ℕ) :
    (evalSteps env (s.push (.letU e)).toList #[] idx)[s.size]? =
      some (.inr (e.eval { env, locals := evalSteps env s.toList #[] idx, idx })) := by
  rw [Array.toList_push, evalSteps_append]
  simp only [evalSteps]
  rw [Array.getElem?_push]
  simp [size_evalSteps]

end Steps

/-! ## The search's `let`-steps compute `bs` -/

section Search
variable (env : ProverEnvironment (F P)) (a T d : ℕ)

/-- The key of hint row `j` (column 0, as `val`; `0` past the table). -/
def keyOfH (j : ℕ) : ℕ :=
  FiniteField.val (((env.hint (hintRow a T d) (rowW d))[j]?.getD default)[0]'(by simp [rowW]))

theorem P_lt_64 : P < 2 ^ 64 := by rw [P_eq']; norm_num

theorem val_lt_64 (x : F P) : FiniteField.val x < 2 ^ 64 :=
  lt_trans (FiniteField.val_lt x) P_lt_64

theorem toNat_ofNat_64 {x : ℕ} (h : x < 2 ^ 64) : (UInt64.ofNat x).toNat = x := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- Locals that agree with the steps' values below `m`. -/
def Agree (L L' : Array ((F P) ⊕ UInt64)) (m : ℕ) : Prop := ∀ j < m, L[j]? = L'[j]?

/-- **The search's `let`-steps compute `bs`** on the hint's keys: key in local 0, row count in
local 1, `lo` worth `v`; the result is worth `bs … i v` in every locals array that agrees with the
steps' values. -/
theorem search_spec (idx K Nn : ℕ) (hK : K < 2 ^ 64) (hN : Nn < 2 ^ 64) :
    ∀ (i : ℕ) (s : Array (Step (F P))) (v : ℕ) (lo : U64Expr (F P)),
      2 ≤ s.size →
      (evalSteps env s.toList #[] idx)[0]? = some (.inr (UInt64.ofNat K)) →
      (evalSteps env s.toList #[] idx)[1]? = some (.inr (UInt64.ofNat Nn)) →
      v + 2 ^ i < 2 ^ 64 →
      (∀ L, Agree L (evalSteps env s.toList #[] idx) s.size →
        lo.eval { env, locals := L, idx } = UInt64.ofNat v) →
      (∃ l, (search a T d (.localVar 0) (.localVar 1) i lo s).2.toList = s.toList ++ l) ∧
      ∀ L, Agree L (evalSteps env (search a T d (.localVar 0) (.localVar 1) i lo s).2.toList #[] idx)
          (search a T d (.localVar 0) (.localVar 1) i lo s).2.size →
        (search a T d (.localVar 0) (.localVar 1) i lo s).1.eval { env, locals := L, idx } =
          UInt64.ofNat (bs (keyOfH env a T d) Nn K i v)
  | 0, s, v, lo, _, _, _, _, hlo => ⟨⟨[], by simp [search, Witgen.M.pure_def]⟩, fun L hL => by
      simpa [search, bs] using hlo L hL⟩
  | i + 1, s, v, lo, h2, h0, h1, hv, hlo => by
    -- the step's value
    set E : U64Expr (F P) := .ite (.and (.lt (.add lo (.const (UInt64.ofNat (2 ^ i)))) (.localVar 1))
      (.not (.lt (.localVar 0) (keyAt a T d (.add lo (.const (UInt64.ofNat (2 ^ i))))))))
      (.add lo (.const (UInt64.ofNat (2 ^ i)))) lo with hE
    have hpow : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set v' := if v + 2 ^ i < Nn ∧ ¬ K < keyOfH env a T d (v + 2 ^ i) then v + 2 ^ i else v with hv'
    have hEv : E.eval { env, locals := evalSteps env s.toList #[] idx, idx } = UInt64.ofNat v' := by
      have hlo0 := hlo _ (fun _ _ => rfl)
      have hc : (U64Expr.add lo (.const (UInt64.ofNat (2 ^ i)))).eval
          { env, locals := evalSteps env s.toList #[] idx, idx } = UInt64.ofNat (v + 2 ^ i) := by
        simp only [U64Expr.eval, hlo0, UInt64.ofNat_add]
      have hlt1 : (UInt64.ofNat (v + 2 ^ i) < UInt64.ofNat Nn) ↔ v + 2 ^ i < Nn := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_64 (by omega), toNat_ofNat_64 hN]
      have hkey : (keyAt a T d (.add lo (.const (UInt64.ofNat (2 ^ i))))).eval
          { env, locals := evalSteps env s.toList #[] idx, idx } =
            UInt64.ofNat (keyOfH env a T d (v + 2 ^ i)) := by
        have hidx : (UInt64.ofNat (v + 2 ^ i)).toNat = v + 2 ^ i := toNat_ofNat_64 (by omega)
        simp only [keyAt, U64Expr.eval, FExpr.eval, keyOfH, hlo0, ← UInt64.ofNat_add, hidx]
        rfl
      have hlt2 : (UInt64.ofNat K < UInt64.ofNat (keyOfH env a T d (v + 2 ^ i))) ↔
          K < keyOfH env a T d (v + 2 ^ i) := by
        rw [UInt64.lt_iff_toNat_lt, toNat_ofNat_64 hK,
          toNat_ofNat_64 (show keyOfH env a T d (v + 2 ^ i) < 2 ^ 64 from val_lt_64 _)]
      have hl0 : U64Expr.eval { env, locals := evalSteps env s.toList #[] idx, idx } (.localVar 0) =
          UInt64.ofNat K := by simp only [U64Expr.eval, h0]
      have hl1 : U64Expr.eval { env, locals := evalSteps env s.toList #[] idx, idx } (.localVar 1) =
          UInt64.ofNat Nn := by simp only [U64Expr.eval, h1]
      rw [hE, U64Expr.eval]
      simp only [BExpr.eval]
      simp only [hc, hkey, hl0, hl1, hlo0]
      rw [hv']
      by_cases hcnd : v + 2 ^ i < Nn ∧ ¬ K < keyOfH env a T d (v + 2 ^ i)
      · rw [if_pos hcnd]
        have hb : (decide (UInt64.ofNat (v + 2 ^ i) < UInt64.ofNat Nn) &&
            !decide (UInt64.ofNat K < UInt64.ofNat (keyOfH env a T d (v + 2 ^ i)))) = true := by
          rw [decide_eq_true (hlt1.mpr hcnd.1), decide_eq_false (fun h => hcnd.2 (hlt2.mp h))]; rfl
        rw [if_pos hb]
      · rw [if_neg hcnd]
        have hb : (decide (UInt64.ofNat (v + 2 ^ i) < UInt64.ofNat Nn) &&
            !decide (UInt64.ofNat K < UInt64.ofNat (keyOfH env a T d (v + 2 ^ i)))) = false := by
          rcases not_and_or.mp hcnd with h | h
          · rw [decide_eq_false (fun h' => h (hlt1.mp h'))]; rfl
          · rw [decide_eq_true (hlt2.mpr (not_not.mp h))]
            cases decide (UInt64.ofNat (v + 2 ^ i) < UInt64.ofNat Nn) <;> rfl
        rw [if_neg (by rw [hb]; decide)]
    -- the rest of the search, from the pushed step
    have hsize : (s.push (.letU E)).size = s.size + 1 := by simp
    have hpre : ∀ j < s.size, (evalSteps env (s.push (.letU E)).toList #[] idx)[j]? =
        (evalSteps env s.toList #[] idx)[j]? := fun j hj => by
      rw [Array.toList_push, evalSteps_append, evalSteps_get_lt _ _ _ _ _ (by rw [size_evalSteps]; simpa using hj)]
    have hrec := search_spec idx K Nn hK hN i (s.push (.letU E)) v' (.localVar s.size)
      (by rw [hsize]; omega) (by rw [hpre 0 (by omega), h0]) (by rw [hpre 1 (by omega), h1])
      (by rw [hv']; split_ifs <;> rw [pow_succ] at hv <;> omega)
      (fun L hL => by
        have := hL s.size (by rw [hsize]; omega)
        rw [evalSteps_push_letU, hEv] at this
        simp only [U64Expr.eval, this])
    have hstep : search a T d (.localVar 0) (.localVar 1) (i + 1) lo s =
        search a T d (.localVar 0) (.localVar 1) i (.localVar s.size) (s.push (.letU E)) := by
      simp only [search, Witgen.letU_def, Witgen.M.bind_def, hE]
    rw [hstep]
    refine ⟨?_, fun L hL => ?_⟩
    · obtain ⟨l, hl⟩ := hrec.1
      exact ⟨.letU E :: l, by rw [hl, Array.toList_push]; simp⟩
    · rw [hrec.2 L hL]
      simp only [bs, hv']
      split_ifs <;> rfl

end Search

/-! ## The parents `gridInput` fills -/

section Par
variable {a T d : ℕ}

/-- `gridInput`'s first two steps: the key and the row count. -/
def gridS0 (m : Var (OMsgP 1 a T d) (F P)) : Array (Step (F P)) :=
  ((#[] : Array (Step (F P))).push (.letU (keyE m))).push
    (.letU (.val (.hintGet (hintN a T d) 1 (.const 0) ⟨0, by norm_num⟩)))

/-- `gridInput`'s steps: the key, the row count, the search. -/
theorem gridInput_run (m : Var (OMsgP 1 a T d) (F P)) :
    gridInput m #[] =
      (⟨cl m.base.cfg, m.base.R.map cl,
        #v[⟨cl m.base.b[0], cl m.base.lf[0], m.paths[0].map cl,
          parCells a T d (search a T d (.localVar 0) (.localVar 1) searchSteps (.const 0) (gridS0 m)).1⟩],
        zc _, zc _, #v[selCells T d m.base.b[0]], 1, 0, #v[.multiplicity]⟩,
        (search a T d (.localVar 0) (.localVar 1) searchSteps (.const 0) (gridS0 m)).2) := by
  simp only [gridInput, gridS0, Witgen.letU_def, Witgen.M.bind_def, Witgen.M.pure_def,
    Array.size_push, Array.size_empty, zero_add]

/-- **The parents the generator fills are hint row `j0`'s cells.** In the context of `gridInput`'s
own steps (as `evalInput` evaluates its cells), if the row-count table holds `Nn ≤ 2^20`, the keys of
the row table increase strictly below `Nn`, and the message's key (local 0) is row `j0`'s key
(`j0 < Nn`), then parent cell `(t, q)` is hint row `j0`'s column `1 + 32 t + q`. -/
theorem gridInput_par (env : ProverEnvironment (F P)) (idx : ℕ) (m : Var (OMsgP 1 a T d) (F P))
    (mult : F P) (Nn j0 : ℕ) (hNn : Nn ≤ 2 ^ searchSteps)
    (hn : FiniteField.val (((env.hint (hintN a T d) 1)[0]?.getD default)[0]'(by norm_num)) = Nn)
    (hinc : ∀ c j, c < j → j < Nn → keyOfH env a T d c < keyOfH env a T d j) (hj : j0 < Nn)
    (hk : (keyE m).eval { env, locals := #[], idx } = UInt64.ofNat (keyOfH env a T d j0))
    (t : Fin d) (q : Fin 32) :
    let p := gridInput m #[]
    Air.Flat.WitnessGeneration.Cell.eval
        (Air.Flat.WitnessGeneration.inputContext p.2.toList env idx) mult (p.1.s[0].par[t][q]) =
      ((env.hint (hintRow a T d) (rowW d))[j0]?.getD default)[1 + 32 * t.val + q.val]'(parIdx_lt t q) := by
  show Air.Flat.WitnessGeneration.Cell.eval
      (Air.Flat.WitnessGeneration.inputContext (gridInput m #[]).2.toList env idx) mult
      ((gridInput m #[]).1.s[0].par[t][q]) = _
  rw [gridInput_run]
  generalize hr : search a T d (.localVar 0) (.localVar 1) searchSteps (.const 0) (gridS0 m) = r
  show Air.Flat.WitnessGeneration.Cell.eval
      (Air.Flat.WitnessGeneration.inputContext r.2.toList env idx) mult ((parCells a T d r.1)[t][q]) = _
  have hK : keyOfH env a T d j0 < 2 ^ 64 := val_lt_64 _
  have hN : Nn < 2 ^ 64 := by rw [← hn]; exact val_lt_64 _
  have e0 : (evalSteps env (gridS0 m).toList #[] idx)[0]? =
      some (.inr (UInt64.ofNat (keyOfH env a T d j0))) := by
    simp [gridS0, evalSteps, hk]
  have e1 : (evalSteps env (gridS0 m).toList #[] idx)[1]? = some (.inr (UInt64.ofNat Nn)) := by
    simp [gridS0, evalSteps, U64Expr.eval, FExpr.eval, hn]
  have hspec := search_spec env a T d idx (keyOfH env a T d j0) Nn hK hN searchSteps (gridS0 m) 0
    (.const 0) (by simp [gridS0]) e0 e1 (by simp [searchSteps]) (fun L _ => by simp [U64Expr.eval])
  rw [hr] at hspec
  have hval := hspec.2 _ (fun _ _ => rfl)
  rw [bs_eq (keyOfH env a T d) Nn _ j0 hinc hj rfl searchSteps 0 (Nat.zero_le _)
    (by simp only [zero_add]; omega)] at hval
  have hj64 : j0 < 2 ^ 64 := by
    have : 2 ^ searchSteps < 2 ^ 64 := by simp [searchSteps]
    omega
  simp only [parCells, Fin.getElem_fin, Vector.getElem_ofFn, Air.Flat.WitnessGeneration.Cell.eval,
    Air.Flat.WitnessGeneration.inputContext, FExpr.eval]
  simp only [hval, toNat_ofNat_64 hj64]

end Par

end FlashVerify.Lane.Head.MerkleGrid
