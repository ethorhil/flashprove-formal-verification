import FlashVerify.Field.E3
import Mathlib.Algebra.BigOperators.Fin

/-!
# Horner's rule in E

`Horner n`: the value at x of the polynomial with the n coefficients c (the constant first), as a
chain of n `MAdd` gadgets over the reversed coefficients, exactly as FlashProve's `polyEval c x =
c.reverse.foldl (fun r a => maddE a r x) zeroE` (`OnBytes/Field/Mle.lean`). Spec: the output is
Σ_{k<n} c_k x^k in `Cb.Gl.E`, the closed form FlashProve proves for its own routine
(`OnBytes.Slice.readE_polyEval`).
-/

namespace FlashVerify.E3

/-- The Horner value of a list of coefficients, the highest first, from `r`. -/
def hornerE (x : Cb.Gl.E) : List Cb.Gl.E → Cb.Gl.E → Cb.Gl.E
  | [], r => r
  | a :: l, r => hornerE x l (a + r * x)

theorem hornerE_eq (x : Cb.Gl.E) : ∀ (l : List Cb.Gl.E) (r : Cb.Gl.E),
    hornerE x l r = r * x ^ l.length + ∑ k ∈ Finset.range l.length, l.reverse.getD k 0 * x ^ k
  | [], r => by simp [hornerE]
  | a :: l, r => by
    rw [hornerE, hornerE_eq x l, List.length_cons, Finset.sum_range_succ]
    have hlast : (a :: l).reverse.getD l.length 0 = a := by
      simp [List.getD_eq_getElem?_getD]
    have hlow : ∀ k ∈ Finset.range l.length, (a :: l).reverse.getD k 0 * x ^ k =
        l.reverse.getD k 0 * x ^ k := fun k hk => by
      have hk' : k < l.reverse.length := by simpa using hk
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
    rw [Finset.sum_congr rfl hlow, hlast]
    ring

theorem hornerE_append (x : Cb.Gl.E) (a : Cb.Gl.E) : ∀ (l : List Cb.Gl.E) (r : Cb.Gl.E),
    hornerE x (l ++ [a]) r = a + hornerE x l r * x
  | [], r => rfl
  | b :: l, r => by rw [List.cons_append, hornerE, hornerE, hornerE_append x a l]

/-! ## The circuit -/

structure HornerIn (n : ℕ) (F : Type) where
  c : Vector (Ext F) n
  x : Ext F
deriving ProvableStruct

/-- The zero of E, as constants. -/
def zeroV : Var Ext (F P) := ⟨0, 0, 0⟩

def hornerMain (n : ℕ) (i : Var (HornerIn n) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl i.c.reverse zeroV fun r a => MAdd ⟨a, r, i.x⟩

instance hornerElaborated (n : ℕ) :
    ElaboratedCircuit (F P) (HornerIn n) Ext (hornerMain n) := by
  elaborate_circuit

def hornerSpec (n : ℕ) (i : HornerIn n (F P)) (o : Ext (F P)) : Prop :=
  toE o = ∑ k ∈ Finset.range n, toE (i.c.toList.getD k ⟨0, 0, 0⟩) * toE i.x ^ k

theorem horner_soundness (n : ℕ) [NeZero n] : Soundness (F P) (hornerMain n) (fun _ => True) (hornerSpec n) := by
  circuit_proof_start [hornerMain, MAdd, maddSpec]
  obtain ⟨hc, hx0, hx1, hx2⟩ := h_input
  obtain ⟨h_init, h_succ⟩ := h_holds
  set X := toE ⟨input_x_c0, input_x_c1, input_x_c2⟩ with hX
  -- the reversed coefficients, read in E
  have hcr : ∀ k (hk : k < n), toE (ProvableStruct.eval env input_var_c.reverse[k]) =
      toE input_c.reverse[k] := by
    intro k hk
    rw [← hc, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_reverse,
      Vector.getElem_reverse, Vector.getElem_map]
  let R : List Cb.Gl.E := input_c.reverse.toList.map toE
  have hRlen : R.length = n := by simp [R]
  have hR : ∀ k (hk : k < n), R[k]'(by omega) = toE input_c.reverse[k] := by
    intro k hk; simp [R]
  let st (i : ℕ) : Cb.Gl.E := toE ⟨env.get (i₀ + i * 3), env.get (i₀ + i * 3 + 1),
    env.get (i₀ + i * 3 + 1 + 1)⟩
  have hz : toE (ProvableStruct.eval env zeroV) = 0 := by
    apply Code.Cubic.ext <;> simp [toE, zeroV, circuit_norm, explicit_provable_type]
  have hind : ∀ i (hi : i < n), st i = hornerE X (R.take (i + 1)) 0 := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := h_init
      rw [hcr 0 hi, hz, zero_mul, add_zero] at this
      rw [show R.take 1 = [R[0]'(by omega)] by
        rw [List.take_add_one, List.take_zero, List.nil_append, List.getElem?_eq_getElem]; rfl]
      simp only [hornerE, zero_mul, add_zero, hR 0 hi]
      simpa [st] using this
    | succ i ih =>
      intro hi
      have h := h_succ i hi
      rw [hcr (i + 1) hi] at h
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hornerE_append,
        hR (i + 1) hi, ← ih (by omega)]
      exact h
  have hfin := hind (n - 1) (by have := NeZero.pos n; omega)
  have htake : List.take (n - 1 + 1) R = R := by
    rw [show n - 1 + 1 = R.length by have := NeZero.pos n; omega]; exact List.take_length
  rw [htake, hornerE_eq, zero_mul, zero_add, hRlen] at hfin
  simp only [hornerSpec]
  rw [if_pos (NeZero.pos n)]
  have hout : toE (ProvableStruct.eval env (⟨var ⟨i₀ + (n - 1) * 3⟩, var ⟨i₀ + (n - 1) * 3 + 1⟩, var ⟨i₀ + (n - 1) * 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (n - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, hfin]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have hRr : R.reverse = input_c.toList.map toE := by
    simp [R, Vector.toList_reverse, List.map_reverse]
  rw [hRr, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : input_c.toList[k]? <;> rfl

theorem horner_completeness (n : ℕ) [NeZero n] :
    Completeness (F P) (hornerMain n) (fun _ => True) := by
  circuit_proof_start [hornerMain, MAdd]

/-- **Horner's rule**: the value of a polynomial with `n` coefficients in E, the constant first. -/
def Horner (n : ℕ) [NeZero n] : FormalCircuit (F P) (HornerIn n) Ext where
  main := hornerMain n
  Spec := hornerSpec n
  soundness := horner_soundness n
  completeness := horner_completeness n

end FlashVerify.E3
