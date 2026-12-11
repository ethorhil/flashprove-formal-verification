import FlashVerify.Field.Horner
import Alg.Mle

/-!
# The equality polynomial of two points in E

`EqEval k`: ∏_{t<k} eq1(a_t, b_t) with eq1(a, b) = a b + (1 − a)(1 − b) (FlashProve's `Alg.eq1`), as
a fold of two `Mul` gadgets per coordinate: t = a·b, then r ← r · (2t + 1 − a − b). This is the
closed form FlashProve proves for its own routine `eqEval` (`OnBytes.Slice.readE_eqEval`).
-/

namespace FlashVerify.E3

structure EqIn (k : ℕ) (F : Type) where
  a : Vector (Ext F) k
  b : Vector (Ext F) k
deriving ProvableStruct

/-- The one of E, as constants. -/
def oneV : Var Ext (F P) := ⟨1, 0, 0⟩

/-- 2t + 1 − a − b, coordinate-wise. -/
def eqFactor (t a b : Var Ext (F P)) : Var Ext (F P) :=
  ⟨2 * t.c0 + 1 - a.c0 - b.c0, 2 * t.c1 - a.c1 - b.c1, 2 * t.c2 - a.c2 - b.c2⟩

def eqStep (a b r : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let t ← Mul ⟨a, b⟩
  Mul ⟨r, eqFactor t a b⟩

def eqMain (k : ℕ) (i : Var (EqIn k) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  .foldl (i.a.zip i.b) oneV fun r ab => eqStep ab.1 ab.2 r

instance eqElaborated (k : ℕ) : ElaboratedCircuit (F P) (EqIn k) Ext (eqMain k) := by
  elaborate_circuit

def eqSpec (k : ℕ) (i : EqIn k (F P)) (o : Ext (F P)) : Prop :=
  toE o = ∏ t ∈ Finset.range k, Alg.eq1 (toE (i.a.toList.getD t ⟨0, 0, 0⟩)) (toE (i.b.toList.getD t ⟨0, 0, 0⟩))

theorem eq_soundness (k : ℕ) [NeZero k] : Soundness (F P) (eqMain k) (fun _ => True) (eqSpec k) := by
  circuit_proof_start [eqMain, eqStep, Mul, mulSpec]
  obtain ⟨ha, hb⟩ := h_input
  obtain ⟨⟨h0t, h0r⟩, h_succ⟩ := h_holds
  have hA : ∀ t (ht : t < k), toE (ProvableStruct.eval env (input_var_a.zip input_var_b)[t].1) =
      toE input_a[t] := by
    intro t ht
    rw [Vector.getElem_zip, ← ha, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  have hB : ∀ t (ht : t < k), toE (ProvableStruct.eval env (input_var_a.zip input_var_b)[t].2) =
      toE input_b[t] := by
    intro t ht
    rw [Vector.getElem_zip, ← hb, ← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]
  -- the factor 2t + 1 - a - b, evaluated
  have hF : ∀ (n : ℕ) (A B : Var Ext (F P)),
      toE (ProvableStruct.eval env (eqFactor ⟨var ⟨n⟩, var ⟨n + 1⟩, var ⟨n + 1 + 1⟩⟩ A B)) =
        (toE ⟨env.get n, env.get (n + 1), env.get (n + 1 + 1)⟩ +
          toE ⟨env.get n, env.get (n + 1), env.get (n + 1 + 1)⟩) + 1 -
          toE (ProvableStruct.eval env A) - toE (ProvableStruct.eval env B) := by
    intro n A B
    apply Code.Cubic.ext <;>
      simp [eqFactor, toE, circuit_norm, explicit_provable_type] <;> ring
  have h1 : toE (ProvableStruct.eval env oneV) = 1 := by
    apply Code.Cubic.ext <;> simp [toE, oneV, circuit_norm, explicit_provable_type]
  have heq1 : ∀ a b : Cb.Gl.E, Alg.eq1 a b = (a * b + a * b) + 1 - a - b := by
    intro a b; simp only [Alg.eq1]; ring
  let A (t : ℕ) : Cb.Gl.E := toE (input_a.toList.getD t ⟨0, 0, 0⟩)
  let B (t : ℕ) : Cb.Gl.E := toE (input_b.toList.getD t ⟨0, 0, 0⟩)
  have hAt : ∀ t (ht : t < k), toE input_a[t] = A t := by
    intro t ht; simp [A, List.getD_eq_getElem?_getD, ht]
  have hBt : ∀ t (ht : t < k), toE input_b[t] = B t := by
    intro t ht; simp [B, List.getD_eq_getElem?_getD, ht]
  let st (i : ℕ) : Cb.Gl.E :=
    toE ⟨env.get (i₀ + i * 6 + 3), env.get (i₀ + i * 6 + 3 + 1), env.get (i₀ + i * 6 + 3 + 1 + 1)⟩
  have hind : ∀ i (hi : i < k), st i = ∏ t ∈ Finset.range (i + 1), Alg.eq1 (A t) (B t) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hr := h0r
      rw [h1, one_mul, hF, h0t, hA 0 hi, hB 0 hi, hAt 0 hi, hBt 0 hi] at hr
      rw [Finset.prod_range_one, heq1]
      simpa [st] using hr
    | succ i ih =>
      intro hi
      obtain ⟨ht, hr⟩ := h_succ i hi
      rw [hF, ht, hA (i + 1) hi, hB (i + 1) hi, hAt (i + 1) hi, hBt (i + 1) hi] at hr
      rw [Finset.prod_range_succ, ← ih (by omega), heq1]
      exact hr
  have hfin := hind (k - 1) (by have := NeZero.pos k; omega)
  rw [show k - 1 + 1 = k by have := NeZero.pos k; omega] at hfin
  simp only [eqSpec]
  rw [if_pos (NeZero.pos k)]
  have hout : toE (ProvableStruct.eval env (⟨var ⟨i₀ + (k - 1) * 6 + 3⟩, var ⟨i₀ + (k - 1) * 6 + 3 + 1⟩, var ⟨i₀ + (k - 1) * 6 + 3 + 1 + 1⟩⟩ : Var Ext (F P))) = st (k - 1) := by
    simp [st, circuit_norm, explicit_provable_type]
  rw [hout, hfin]

theorem eq_completeness (k : ℕ) [NeZero k] : Completeness (F P) (eqMain k) (fun _ => True) := by
  circuit_proof_start [eqMain, eqStep, Mul]

@[circuit_norm] theorem mul_channelsWithRequirements : Mul.channelsWithRequirements = [] := rfl

@[circuit_norm] theorem ofFn_nil_flatten (k : ℕ) :
    (List.ofFn fun (_ : Fin k) => ([] : List (RawChannel (F P))) ++ []).flatten = [] := by simp

/-- **The equality polynomial** ∏ eq1(a_t, b_t) of two points with `k` coordinates in E. -/
def EqEval (k : ℕ) [NeZero k] : FormalCircuit (F P) (EqIn k) Ext where
  main := eqMain k
  Spec := eqSpec k
  soundness := eq_soundness k
  completeness := eq_completeness k

end FlashVerify.E3
