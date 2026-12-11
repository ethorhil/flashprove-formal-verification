import FlashVerify.Round.Psc
import FlashVerify.Lane.Layers.K5Sum
import FlashVerify.Lane.Layers.HA.Bridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# HA-1 G6 `Powers`: the batch powers `1, x, x², …` of one drawn element

K5's `batch rows` (and K4's `Fl.batch`, `Model.powers`) turns the round's one drawn element `x` into
the members `powersFrom x rows 1 = [1, x, x², …]` (`K5Sum.batch_iff`).

* **`Powers k`**: input `x` and the `k` members from `x²` on as **hint cells** (the honest prover's
  values, as `LogWrite`'s claimed handle); the circuit checks `m₀ = x·x`, `m_{b+1} = m_b·x` (3
  degree-2 constraints each, no witness cell). Output: the `k + 2` members `1, x, m₀, …` (wiring).
  Cost: `3 k` hint cells, `3 k` constraints. Sound with no assumption; complete when the hints are
  the powers.
* `powersSpec`: member `b` means `toE x ^ b`.
* Spec side: `tw_powersFrom` (member `b` of `powersFrom x n 1`, read in the field, is `tw x ^ b`),
  `powers_tie` (cells meaning `x` give members meaning `powersFrom x (k + 2) 1`, entry by entry),
  `batch_tie` (with `K5Sum.batch_iff`: K5's `batch` returns exactly what `Powers` outputs, read in
  the field); `tw_modelPowers` (the `Fl`/`Model.powers` engine: the same powers, G0).
-/

namespace FlashVerify.Lane.Layers.HA

open FlashVerify.E3
open FlashVerify.Round (tw tw_mul tw_one tw_zero toE_eval_mulExpr toE_eval_subV)
open OnBytes (E zeroE oneE mulE)

/-- The input: the drawn element and the members from `x²` on (hints). -/
structure PowIn (k : ℕ) (F : Type) where
  x : Ext F
  m : Vector (Ext F) k
deriving ProvableStruct

/-! ## The product check -/

/-- A product check's cells: `c = a · b`. -/
structure MulIn (F : Type) where
  a : Ext F
  b : Ext F
  c : Ext F
deriving ProvableStruct

/-- `c − a·b`, coordinate-wise (degree 2). -/
def mulGap (i : Var MulIn (F P)) : Var Ext (F P) := subV i.c (mulExpr i.a i.b)

def mulAMain (i : Var MulIn (F P)) : Circuit (F P) Unit := do
  assertZero (mulGap i).c0
  assertZero (mulGap i).c1
  assertZero (mulGap i).c2

instance mulAElaborated : ElaboratedCircuit (F P) MulIn unit mulAMain := by
  elaborate_circuit

theorem toE_gap (env : Environment (F P)) (i : Var MulIn (F P)) :
    toE (ProvableStruct.eval env (mulGap i)) =
      toE (ProvableStruct.eval env i.c) - toE (ProvableStruct.eval env i.a) * toE (ProvableStruct.eval env i.b) := by
  rw [mulGap, toE_eval_subV, toE_eval_mulExpr]

theorem gap_coords (env : Environment (F P)) (i : Var MulIn (F P)) :
    toE (ProvableStruct.eval env (mulGap i)) =
      ⟨Expression.eval env (mulGap i).c0, Expression.eval env (mulGap i).c1,
        Expression.eval env (mulGap i).c2⟩ := by
  simp only [toE, circuit_norm, explicit_provable_type]

theorem eval_mulIn (env : Environment (F P)) (i : Var MulIn (F P)) :
    ProvableStruct.eval env i = ⟨ProvableStruct.eval env i.a, ProvableStruct.eval env i.b,
      ProvableStruct.eval env i.c⟩ := by
  simp only [circuit_norm, explicit_provable_type]

/-- **A product check** (`FormalAssertion`): `c = a · b` in E, three degree-2 constraints, no cell. -/
def MulAssert : FormalAssertion (F P) MulIn where
  main := mulAMain
  Spec i := toE i.c = toE i.a * toE i.b
  soundness := by
    intro i₀ env i_var i h_input _ h_holds
    simp only [mulAMain, circuit_norm] at h_holds
    obtain ⟨h0, h1, h2⟩ := h_holds
    have hg : toE (ProvableStruct.eval env (mulGap i_var)) = 0 := by
      show (⟨_, _, _⟩ : Cb.Gl.E) = 0
      rw [h0, h1, h2]
      exact FlashVerify.Round.toE_zero_ext
    rw [toE_gap] at hg
    rw [← h_input, ProvableStruct.eval_eq_eval, eval_mulIn]
    refine ⟨sub_eq_zero.mp hg, ?_⟩
    simp [mulAMain, circuit_norm]
  completeness := by
    intro i₀ env i_var _ i h_input _ h_spec
    simp only [mulAMain, circuit_norm]
    rw [← h_input, ProvableStruct.eval_eq_eval_prover, eval_mulIn] at h_spec
    have hg := toE_gap env.toEnvironment i_var
    rw [h_spec, sub_self] at hg
    exact ⟨congrArg Code.Cubic.c0 hg, congrArg Code.Cubic.c1 hg, congrArg Code.Cubic.c2 hg⟩

/-! ## The powers -/

/-- The checks `m₀ = x·x`, `m_b = m_{b-1}·x`. -/
def checksV {k : ℕ} (x : Var Ext (F P)) (m : Vector (Var Ext (F P)) k) : Vector (Var MulIn (F P)) k :=
  Vector.ofFn fun b => ⟨if h : b.val = 0 then x else m[b.val - 1]'(by omega), x, m[b]⟩

/-- The members `1, x, m₀, …, m_{k-1}`. -/
def membersV {k : ℕ} (x : Var Ext (F P)) (m : Vector (Var Ext (F P)) k) :
    Vector (Var Ext (F P)) (k + 2) :=
  Vector.ofFn fun b => if h0 : b.val = 0 then ⟨1, 0, 0⟩ else if h : b.val = 1 then x else m[b.val - 2]'(by omega)

instance : Inhabited (Var MulIn (F P)) := ⟨⟨zeroV, zeroV, zeroV⟩⟩

def powMain (k : ℕ) (i : Var (PowIn k) (F P)) : Circuit (F P) (Var (ProvableVector Ext (k + 2)) (F P)) := do
  Circuit.forEach (checksV i.x i.m) fun c => MulAssert c
  return membersV i.x i.m

instance powElaborated (k : ℕ) :
    ElaboratedCircuit (F P) (PowIn k) (ProvableVector Ext (k + 2)) (powMain k) := by
  elaborate_circuit

/-- **The members are the powers**: member `b` means `x ^ b`. -/
def powersSpec (k : ℕ) (x : Ext (F P)) (o : Vector (Ext (F P)) (k + 2)) : Prop :=
  ∀ b (hb : b < k + 2), toE o[b] = toE x ^ b

/-- The hints are the powers from `x²` on. -/
def hintsOk (k : ℕ) (i : PowIn k (F P)) : Prop := ∀ b (hb : b < k), toE i.m[b] = toE i.x ^ (b + 2)

theorem toE_one : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
  apply Code.Cubic.ext <;> rfl

theorem eval_one (env : Environment (F P)) :
    toE (ProvableStruct.eval env (⟨1, 0, 0⟩ : Var Ext (F P))) = 1 := by
  simp only [circuit_norm, explicit_provable_type]
  exact toE_one

theorem eval_membersV {k : ℕ} (env : Environment (F P)) (x : Var Ext (F P))
    (m : Vector (Var Ext (F P)) k) (b : ℕ) (hb : b < k + 2) :
    toE (eval env (membersV x m) : Vector (Ext (F P)) (k + 2))[b] =
      if h0 : b = 0 then 1 else if h : b = 1 then toE (ProvableStruct.eval env x)
        else toE (ProvableStruct.eval env (m[b - 2]'(by omega))) := by
  rw [eval_vector, Vector.getElem_map]
  simp only [membersV, Vector.getElem_ofFn]
  split_ifs with h0 h1
  · rw [ProvableStruct.eval_eq_eval]; exact eval_one env
  · rw [ProvableStruct.eval_eq_eval]
  · rw [ProvableStruct.eval_eq_eval]

/-- The value-level chain: the checks make the hints the powers. -/
theorem chain_pow (X : Cb.Gl.E) (M : ℕ → Cb.Gl.E) (k : ℕ)
    (h0 : 0 < k → M 0 = X * X) (hs : ∀ b, b + 1 < k → M (b + 1) = M b * X) :
    ∀ b, b < k → M b = X ^ (b + 2)
  | 0, hb => by rw [h0 hb]; ring
  | b + 1, hb => by rw [hs b hb, chain_pow X M k h0 hs b (by omega)]; ring

/-- `M b`: hint `b` read in the field (0 past the end). -/
def hintM {k : ℕ} (env : Environment (F P)) (mv : Vector (Var Ext (F P)) k) (b : ℕ) : Cb.Gl.E :=
  if h : b < k then toE (ProvableStruct.eval env mv[b]) else 0

theorem check_at {k : ℕ} (env : Environment (F P)) (xv : Var Ext (F P)) (mv : Vector (Var Ext (F P)) k)
    (b : ℕ) (hb : b < k) (h : toE (ProvableStruct.eval env (checksV xv mv)[b]).c =
      toE (ProvableStruct.eval env (checksV xv mv)[b]).a * toE (ProvableStruct.eval env (checksV xv mv)[b]).b) :
    hintM env mv b = (if b = 0 then toE (ProvableStruct.eval env xv) else hintM env mv (b - 1)) *
      toE (ProvableStruct.eval env xv) := by
  have e : (ProvableStruct.eval env (checksV xv mv)[b] : MulIn (F P)) =
      ⟨ProvableStruct.eval env (if h : b = 0 then xv else mv[b - 1]'(by omega)),
        ProvableStruct.eval env xv, ProvableStruct.eval env mv[b]⟩ := by
    rw [eval_mulIn]
    simp only [checksV, Vector.getElem_ofFn, Fin.getElem_fin]
  rw [e] at h
  change toE (ProvableStruct.eval env mv[b]) = _ * _ at h
  unfold hintM
  rw [dif_pos hb, h]
  congr 1
  by_cases h0 : b = 0
  · subst h0; simp
  · rw [if_neg h0, dif_neg h0, dif_pos (by omega)]

/-- **The checks make the members the powers** (value level). -/
theorem spec_of_checks {k : ℕ} (env : Environment (F P)) (xv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) k)
    (h : ∀ i : Fin k, toE (ProvableStruct.eval env (checksV xv mv)[i.val]).c =
      toE (ProvableStruct.eval env (checksV xv mv)[i.val]).a *
        toE (ProvableStruct.eval env (checksV xv mv)[i.val]).b) :
    powersSpec k (ProvableStruct.eval env xv) (eval env (membersV xv mv)) := by
  set X := toE (ProvableStruct.eval env xv)
  have hM := chain_pow X (hintM env mv) k
    (fun hk => by have := check_at env xv mv 0 hk (h ⟨0, hk⟩); simpa using this)
    (fun b hb => by
      have := check_at env xv mv (b + 1) hb (h ⟨b + 1, hb⟩)
      simpa using this)
  intro b hb
  rw [eval_membersV env xv mv b hb]
  split_ifs with h0 h1
  · subst h0; simp
  · subst h1; simp
  · have e := hM (b - 2) (by omega)
    unfold hintM at e
    rw [dif_pos (by omega)] at e
    rw [e, show b - 2 + 2 = b by omega]

theorem pow_soundness (k : ℕ) : GeneralFormalCircuit.Soundness (Input := PowIn k)
    (Output := ProvableVector Ext (k + 2)) (F P) (powMain k) (fun _ _ => True)
    (fun i o _ => powersSpec k i.x o) := by
  intro i₀ env i_var i h_input _ h_holds
  simp only [powMain, MulAssert, circuit_norm] at h_holds ⊢
  have hx : i.x = ProvableStruct.eval env i_var.x := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  rw [hx]
  exact spec_of_checks env i_var.x i_var.m h_holds

/-- Hints that are the powers make every check hold (value level). -/
theorem checks_of_hints {k : ℕ} (env : Environment (F P)) (xv : Var Ext (F P))
    (mv : Vector (Var Ext (F P)) k)
    (h : ∀ b (hb : b < k), toE (ProvableStruct.eval env mv[b]) = toE (ProvableStruct.eval env xv) ^ (b + 2)) :
    ∀ i : Fin k, toE (ProvableStruct.eval env (checksV xv mv)[i.val]).c =
      toE (ProvableStruct.eval env (checksV xv mv)[i.val]).a *
        toE (ProvableStruct.eval env (checksV xv mv)[i.val]).b := by
  intro ⟨b, hb⟩
  have e : (ProvableStruct.eval env (checksV xv mv)[b] : MulIn (F P)) =
      ⟨ProvableStruct.eval env (if h : b = 0 then xv else mv[b - 1]'(by omega)),
        ProvableStruct.eval env xv, ProvableStruct.eval env mv[b]⟩ := by
    rw [eval_mulIn]
    simp only [checksV, Vector.getElem_ofFn, Fin.getElem_fin]
  show toE (ProvableStruct.eval env (checksV xv mv)[b]).c = _
  rw [e]
  show toE (ProvableStruct.eval env mv[b]) = _ * _
  rw [h b hb]
  by_cases h0 : b = 0
  · subst h0; simp only [dif_pos]; ring
  · rw [dif_neg h0, h (b - 1) (by omega), show b - 1 + 2 = b + 1 by omega]; ring

theorem pow_completeness (k : ℕ) : GeneralFormalCircuit.Completeness (Input := PowIn k)
    (Output := ProvableVector Ext (k + 2)) (F P) (powMain k) (fun i _ _ => hintsOk k i)
    (fun i o _ => powersSpec k i.x o) := by
  intro i₀ env i_var _ i h_input h_ass
  have hx : i.x = ProvableStruct.eval env.toEnvironment i_var.x := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hmv : i.m = (eval env.toEnvironment i_var.m : Vector (Ext (F P)) k) := by
    rw [← h_input]; simp only [circuit_norm, explicit_provable_type]
  have hm : ∀ b (hb : b < k), i.m[b] = ProvableStruct.eval env.toEnvironment i_var.m[b] := by
    intro b hb
    rw [hmv, ← getElem_eval_vector, ProvableStruct.eval_eq_eval]
  have hc := checks_of_hints env.toEnvironment i_var.x i_var.m (fun b hb => by
    rw [← hm b hb, ← hx]; exact h_ass b hb)
  simp only [powMain, MulAssert, circuit_norm]
  refine ⟨hc, ?_⟩
  rw [hx]
  exact spec_of_checks env.toEnvironment i_var.x i_var.m hc

/-- **G6 `Powers k`**: the `k + 2` batch members `1, x, x², …` of a drawn element, from `k` hint
cells checked by `k` products (`3 k` degree-2 constraints, no witness cell). -/
def Powers (k : ℕ) : GeneralFormalCircuit (F P) (PowIn k) (ProvableVector Ext (k + 2)) where
  main := powMain k
  elaborated := powElaborated k
  Spec i o _ := powersSpec k i.x o
  ProverAssumptions i _ _ := hintsOk k i
  ProverSpec i o _ := powersSpec k i.x o
  soundness := pow_soundness k
  completeness := pow_completeness k

/-! ## Spec side -/


/-- **`Powers` means upstream's batch**: cells meaning `x` give members meaning, entry by entry,
`powersFrom x (k + 2) 1` (K5's `batch`, `K5Sum.batch_iff`). -/
theorem powers_tie {k : ℕ} {xc : Ext (F P)} {o : Vector (Ext (F P)) (k + 2)} (h : powersSpec k xc o)
    (x : E) (hx : toE xc = tw x) :
    ∀ b (hb : b < k + 2), toE o[b] = tw ((VerifiableInference.Desc.Part.MaskedSum.powersFrom x (k + 2) oneE).getD b zeroE) := by
  intro b hb
  rw [h b hb, tw_powersFrom x (k + 2) b oneE hb, tw_one, one_mul, hx]

/-- **K5's `batch rows` is `Powers (rows - 2)`**: where `batch` returns `a`, the round has one drawn
element `x`, and cells meaning `x` give `Powers` members meaning `a`'s entries. -/
theorem batch_tie (k : ℕ) (G : OnBytes.Model.Fork) (r : Fmt.RoundView) (rest : List Fmt.RoundView)
    (lead : ℕ) (a : Array E) (s : OnBytes.Model.Fork × List Fmt.RoundView × ℕ)
    (hb : VerifiableInference.Desc.First.Att.P.batch (k + 2) (G, r :: rest, lead) = some (a, s))
    {xc : Ext (F P)} {o : Vector (Ext (F P)) (k + 2)} (h : powersSpec k xc o)
    (hx : ∀ x, r.drawn.elems.map E.ofTriple = [x] → toE xc = tw x) :
    a.size = k + 2 ∧ ∀ b (hb : b < k + 2), toE o[b] = tw (a.getD b zeroE) := by
  obtain ⟨-, x, hxr, rfl, -⟩ := (FlashVerify.Lane.Layers.K5.batch_iff (k + 2) G r rest lead a s).mp hb
  refine ⟨by simp [FlashVerify.Lane.Layers.K5.powersFrom_length], fun b hb => ?_⟩
  rw [powers_tie h x (hx x hxr) b hb]
  simp only [Array.getD, List.getD_eq_getElem?_getD, List.size_toArray]
  split_ifs with hh
  · rw [List.getElem?_eq_getElem hh]; rfl
  · simp [FlashVerify.Lane.Layers.K5.powersFrom_length] at hh; omega

end FlashVerify.Lane.Layers.HA
