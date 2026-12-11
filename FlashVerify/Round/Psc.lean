import FlashVerify.Field.Horner
import FlashVerify.Field.DotConst
import FlashVerify.Contract.State
import OnBytes.Iop.Psc
import OnBytes.Field.ExtEq
import OnBytes.Slice.Field

/-!
# Step 4.3: the shared sumcheck round gadget (masked sumcheck, `pscRound`)

**What upstream does in one round** (`OnBytes/Model/Psc.lean` `pscRound`, `OnBytes/K/Kc/Flat.lean`
`pscRound`; the same in both copies): the prover sends the round polynomial's coefficients but one;
the weight `w` (`OnBytes.Psc.Weight`: `plain d` = g(0) + g(1), `equality z d` = (1 − z) g(0) + z g(1))
fixes the missing one, number `w.fixed`, from the running claim (`Weight.complete`); a challenge `r`
is drawn; the new claim is the completed polynomial at `r` (`Psc.polyAt`). **No test is made**: the
round only carries the claim on. K3 (43,730 + 18,801 rounds), K4, K5, K10, K12 all run their
sumcheck rounds through this one function (`roundIn` → `pscRound`).

This file gives:

* `tw`: an upstream element read in `Cb.Gl.E` (`Slice.toE` of its words): a ring map with no
  premise (`tw_add`, `tw_sub`, `tw_mul`, `tw_zero`, `tw_one`).
* `roundM`: the round in `Cb.Gl.E` on lists; **`round_tie`**: for every weight with
  `fixedInv = 1` (both upstream makers: `plain_fixedInv`, `equality_fixedInv`),
  `tw (polyAt (w.complete sent claim) r) = roundM w.fixed (w.moment.map tw) (sent.map tw) …`.
* **`PscRound n f`**: the gadget for rounds with `n` sent coefficients (degree `n`, `d = n + 1`
  coefficients) and the fixed coefficient at `f ≤ n`. Inputs: the claim, the `n` sent coefficients,
  the `d` moments (constants for `plain`, the cell `z` for `equality`) and the challenge. **Cells:
  `3 + 3 (n + 1)`** (`round_localLength`): one degree-2 constraint triple for the missing
  coefficient, then `Horner (n + 1)`. Portability: only `E3` gadget specs are used (`Horner`'s spec
  and the product's coordinates), never their constraints.
* **`round_spec_tie`**: cells that mean the upstream values (`toE = tw ∘ …`) give an output that
  means upstream's next claim.
* `pscSeq`: the rounds of one sumcheck as a carried sequence (`Contract.SeqSpec`) over **any fixed
  list of weights** (a function of the position), the challenges stored at their positions; and
  `pscSeq_step_of_spec`: the gadget's spec is the sequence's step (the row rule's premise). So the
  48k rounds are rows of one table shape, instantiated by position, never elaborated one by one.
-/

namespace FlashVerify.Round

open FlashVerify.E3
open OnBytes (E)

/-! ## 1. Upstream's elements, read in `Cb.Gl.E` -/

/-- An upstream element of E read in the field (`OnBytes.Slice.toE` of its three words). -/
def tw (a : E) : Cb.Gl.E := OnBytes.Slice.toE a.triple

theorem tw_add (a b : E) : tw (OnBytes.addE a b) = tw a + tw b := by
  unfold tw; rw [OnBytes.addE_triple, OnBytes.Slice.toE_addE]

theorem tw_sub (a b : E) : tw (OnBytes.subE a b) = tw a - tw b := by
  unfold tw; rw [OnBytes.subE_triple, OnBytes.Slice.toE_subE]

theorem tw_mul (a b : E) : tw (OnBytes.mulE a b) = tw a * tw b := by
  unfold tw; rw [OnBytes.mulE_triple, OnBytes.Slice.toE_mulE]

theorem tw_zero : tw OnBytes.zeroE = 0 := by
  unfold tw; rw [OnBytes.zeroE_triple, OnBytes.Slice.toE_zeroE]

theorem tw_one : tw OnBytes.oneE = 1 := by
  unfold tw; rw [OnBytes.oneE_triple, OnBytes.Slice.toE_oneE]

/-! ## 2. The round in the field -/

/-- A polynomial's value, the constant first, as `Psc.polyAt` folds it. -/
def polyM (g : List Cb.Gl.E) (x : Cb.Gl.E) : Cb.Gl.E := g.foldr (fun c r => r * x + c) 0

/-- `Psc.dot` in the field. -/
def dotM (a b : List Cb.Gl.E) : Cb.Gl.E := ((a.zip b).map fun p => p.1 * p.2).sum

/-- `x` put at place `f` of `l`. -/
def ins {α : Type} (f : ℕ) (x : α) (l : List α) : List α := l.take f ++ x :: l.drop f

/-- **One round in the field**: the missing coefficient is the claim less the weighted sum of the
others (the fixed coefficient's own moment is not read: its slot holds 0), and the new claim is the
completed polynomial at the challenge. -/
def roundM (f : ℕ) (mom sent : List Cb.Gl.E) (claim r : Cb.Gl.E) : Cb.Gl.E :=
  polyM (ins f (claim - dotM mom (ins f 0 sent)) sent) r

theorem tw_polyAt (x : E) : ∀ g : List E, tw (OnBytes.Psc.polyAt g x) = polyM (g.map tw) (tw x)
  | [] => tw_zero
  | c :: g => by
    show tw (OnBytes.addE (OnBytes.mulE (OnBytes.Psc.polyAt g x) x) c) = _
    rw [tw_add, tw_mul, tw_polyAt x g]
    rfl

theorem tw_dot_acc : ∀ (l : List (E × E)) (acc : E),
    tw (l.foldl (fun r p => OnBytes.addE r (OnBytes.mulE p.1 p.2)) acc) =
      tw acc + (l.map fun p => tw p.1 * tw p.2).sum
  | [], acc => by simp
  | p :: l, acc => by
    rw [List.foldl_cons, tw_dot_acc l, tw_add, tw_mul, List.map_cons, List.sum_cons, add_assoc]

theorem tw_dot (a b : List E) : tw (OnBytes.Psc.dot a b) = dotM (a.map tw) (b.map tw) := by
  unfold OnBytes.Psc.dot dotM
  rw [tw_dot_acc, tw_zero, zero_add, List.zip_map, List.map_map]
  rfl

theorem map_ins {α β : Type} (g : α → β) (f : ℕ) (x : α) (l : List α) :
    (ins f x l).map g = ins f (g x) (l.map g) := by
  simp [ins, List.map_take, List.map_drop]

/-- **The tie to upstream's round**: for a weight whose fixed coefficient's moment inverse is 1
(both upstream makers), upstream's next claim, read in the field, is `roundM` of the values read in
the field. No premise on lengths or on canonical words. -/
theorem round_tie (w : OnBytes.Psc.Weight) (hInv : w.fixedInv = OnBytes.oneE) (sent : List E)
    (claim r : E) :
    tw (OnBytes.Psc.polyAt (w.complete sent claim) r) =
      roundM w.fixed (w.moment.map tw) (sent.map tw) (tw claim) (tw r) := by
  rw [tw_polyAt]
  unfold OnBytes.Psc.Weight.complete roundM
  simp only [List.map_append, List.map_cons, List.map_take, List.map_drop, tw_mul, tw_sub, hInv,
    tw_one, mul_one, tw_dot]
  congr 2

theorem plain_fixedInv (d : ℕ) : (OnBytes.Psc.Weight.plain d).fixedInv = OnBytes.oneE := rfl
theorem equality_fixedInv (z : E) (d : ℕ) :
    (OnBytes.Psc.Weight.equality z d).fixedInv = OnBytes.oneE := rfl
theorem plain_fixed (d : ℕ) : (OnBytes.Psc.Weight.plain d).fixed = 1 := rfl
theorem equality_fixed (z : E) (d : ℕ) : (OnBytes.Psc.Weight.equality z d).fixed = 0 := rfl

/-! ### Closed forms -/

theorem polyM_eq (x : Cb.Gl.E) : ∀ g : List Cb.Gl.E,
    polyM g x = ∑ k ∈ Finset.range g.length, g.getD k 0 * x ^ k
  | [] => by simp [polyM]
  | c :: g => by
    show polyM g x * x + c = _
    rw [polyM_eq x g, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem dotM_eq : ∀ (a b : List Cb.Gl.E), a.length = b.length →
    dotM a b = ∑ k ∈ Finset.range a.length, a.getD k 0 * b.getD k 0
  | [], [], _ => by simp [dotM]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    have h' : a.length = b.length := by simpa using h
    show ((x * y) :: ((a.zip b).map fun p => p.1 * p.2)).sum = _
    rw [List.sum_cons, show ((a.zip b).map fun p => p.1 * p.2).sum = dotM a b from rfl,
      dotM_eq a b h', List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem length_ins {α : Type} (f : ℕ) (x : α) (l : List α) (hf : f ≤ l.length) :
    (ins f x l).length = l.length + 1 := by
  simp [ins]; omega

theorem getD_ins {α : Type} (f : ℕ) (x d : α) (l : List α) (hf : f ≤ l.length) (k : ℕ) :
    (ins f x l).getD k d = if k < f then l.getD k d else if k = f then x else l.getD (k - 1) d := by
  unfold ins
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : k < f
  · rw [if_pos h1, List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos h1]
  · rw [if_neg h1, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left hf]
    by_cases h2 : k = f
    · subst h2; simp
    · rw [if_neg h2]
      obtain ⟨j, rfl⟩ : ∃ j, k = f + 1 + j := ⟨k - f - 1, by omega⟩
      rw [show f + 1 + j - f = j + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
      congr 2
      omega

/-! ## 3. The circuit -/

/-- The gadget's input: the running claim, the `n` sent coefficients (in upstream's order), the
`n + 1` moments of the weight, the challenge. -/
structure RoundIn (n d : ℕ) (F : Type) where
  claim : Ext F
  sent : Vector (Ext F) n
  mom : Vector (Ext F) d
  r : Ext F
deriving ProvableStruct

/-- Coefficient `k` of the polynomial with `x` at place `f` and the sent ones around it. -/
def insAt {α : Type} (n f : ℕ) (hf : f ≤ n) (x : α) (v : Vector α n) (k : Fin (n + 1)) : α :=
  if h : k.val < f then v[k.val]'(by omega)
  else if h2 : k.val = f then x else v[k.val - 1]'(by omega)

/-- The sum of a list of elements of E, as expressions. -/
def sumV (l : List (Var Ext (F P))) : Var Ext (F P) :=
  ⟨exprSum (l.map (·.c0)), exprSum (l.map (·.c1)), exprSum (l.map (·.c2))⟩

def roundMain (n f : ℕ) (hf : f ≤ n) (i : Var (RoundIn n (n + 1)) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  -- the missing coefficient: the claim less Σ_k mom_k · c_k (c_f := 0); one degree-2 triple
  let m ← witnessEq (subV i.claim (sumV ((List.finRange (n + 1)).map fun k =>
    mulExpr i.mom[k] (insAt n f hf zeroV i.sent k))))
  -- the completed polynomial at the challenge
  Horner (n + 1) ⟨Vector.ofFn (insAt n f hf m i.sent), i.r⟩

instance roundElaborated (n f : ℕ) (hf : f ≤ n) :
    ElaboratedCircuit (F P) (RoundIn n (n + 1)) Ext (roundMain n f hf) := by
  elaborate_circuit

/-- **The gadget's spec**: the output means `roundM` of what the inputs mean. -/
def roundSpec (n f : ℕ) (i : RoundIn n (n + 1) (F P)) (o : Ext (F P)) : Prop :=
  toE o = roundM f (i.mom.toList.map toE) (i.sent.toList.map toE) (toE i.claim) (toE i.r)

/-! ### Soundness -/

theorem toE_zero_ext : toE (⟨0, 0, 0⟩ : Ext (F P)) = 0 := by
  apply Code.Cubic.ext <;> rfl

theorem toE_eval_subV (env : Environment (F P)) (a b : Var Ext (F P)) :
    toE (ProvableStruct.eval env (subV a b)) =
      toE (ProvableStruct.eval env a) - toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;>
    simp [toE, subV, circuit_norm, explicit_provable_type, Code.Cubic.sub_c0, Code.Cubic.sub_c1,
      Code.Cubic.sub_c2]

theorem toE_eval_mulExpr (env : Environment (F P)) (a b : Var Ext (F P)) :
    toE (ProvableStruct.eval env (mulExpr a b)) =
      toE (ProvableStruct.eval env a) * toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;>
    simp [toE, mulExpr, circuit_norm, explicit_provable_type, Code.Cubic.mul_c0, Code.Cubic.mul_c1,
      Code.Cubic.mul_c2]

theorem toE_eval_sumV (env : Environment (F P)) (l : List (Var Ext (F P))) :
    toE (ProvableStruct.eval env (sumV l)) = (l.map fun x => toE (ProvableStruct.eval env x)).sum := by
  apply Code.Cubic.ext
  · rw [sum_c0]
    simp only [toE, sumV, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [circuit_norm, explicit_provable_type]
  · rw [sum_c1]
    simp only [toE, sumV, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [circuit_norm, explicit_provable_type]
  · rw [sum_c2]
    simp only [toE, sumV, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [circuit_norm, explicit_provable_type]

theorem eval_insAt (env : Environment (F P)) (n f : ℕ) (hf : f ≤ n) (x : Var Ext (F P))
    (v : Var (ProvableVector Ext n) (F P)) (k : Fin (n + 1)) :
    ProvableStruct.eval env (insAt n f hf x v k) =
      insAt n f hf (ProvableStruct.eval env x) (eval env v) k := by
  unfold insAt
  split_ifs <;> first
    | rfl
    | simp only [ProvableStruct.eval_eq_eval]
    | rw [← ProvableStruct.eval_eq_eval, eval_vector, Vector.getElem_map]

theorem toE_insAt (n f : ℕ) (hf : f ≤ n) (x : Ext (F P)) (v : Vector (Ext (F P)) n)
    (k : Fin (n + 1)) :
    toE (insAt n f hf x v k) = (ins f (toE x) (v.toList.map toE)).getD k.val 0 := by
  rw [getD_ins f _ _ _ (by simpa using hf)]
  unfold insAt
  by_cases h1 : k.val < f
  · rw [dif_pos h1, if_pos h1]
    simp [List.getD_eq_getElem?_getD, show k.val < n by omega]
  · rw [dif_neg h1, if_neg h1]
    by_cases h2 : k.val = f
    · rw [dif_pos h2, if_pos h2]
    · rw [dif_neg h2, if_neg h2]
      simp [List.getD_eq_getElem?_getD, show k.val - 1 < n by omega]

theorem sum_finRange (m : ℕ) (g : ℕ → Cb.Gl.E) :
    ((List.finRange m).map fun k : Fin m => g k.val).sum = ∑ k ∈ Finset.range m, g k := by
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_def]

theorem round_soundness (n f : ℕ) (hf : f ≤ n) :
    Soundness (F P) (roundMain n f hf) (fun _ => True) (roundSpec n f) := by
  circuit_proof_start [roundMain, witnessEq, Horner, hornerSpec]
  obtain ⟨hcl, hs, hm, hr⟩ := h_input
  obtain ⟨h0, h1, h2, hH⟩ := h_holds
  set mV : Var Ext (F P) := ⟨var ⟨i₀⟩, var ⟨i₀ + 1⟩, var ⟨i₀ + 1 + 1⟩⟩ with hmV
  set claimV : Var Ext (F P) := ⟨input_var_claim_c0, input_var_claim_c1, input_var_claim_c2⟩
  set claim : Ext (F P) := ⟨input_claim_c0, input_claim_c1, input_claim_c2⟩
  set R : Ext (F P) := ⟨input_r_c0, input_r_c1, input_r_c2⟩
  have hclaim : ProvableStruct.eval env claimV = claim := by
    simp [claimV, claim, circuit_norm, explicit_provable_type, hcl.1, hcl.2.1, hcl.2.2]
  -- the missing coefficient
  have hM : toE (ProvableStruct.eval env mV) = toE claim -
      ∑ k ∈ Finset.range (n + 1), (input_mom.toList.map toE).getD k 0 *
        (ins f 0 (input_sent.toList.map toE)).getD k 0 := by
    have e : ProvableStruct.eval env mV = ProvableStruct.eval env (subV claimV (sumV
        ((List.finRange (n + 1)).map fun k => mulExpr input_var_mom[↑k]
          (insAt n f hf zeroV input_var_sent k)))) := by
      simp only [mV, circuit_norm, explicit_provable_type]
      rw [h0, h1, h2]
    rw [e, toE_eval_subV, hclaim, toE_eval_sumV, List.map_map]
    congr 1
    rw [← sum_finRange]
    congr 1
    apply List.map_congr_left
    intro k _
    show toE (ProvableStruct.eval env (mulExpr input_var_mom[k.val]
      (insAt n f hf zeroV input_var_sent k))) = _
    rw [toE_eval_mulExpr, eval_insAt, hs]
    have hmk : toE (ProvableStruct.eval env input_var_mom[k.val]) =
        (input_mom.toList.map toE).getD k.val 0 := by
      rw [← hm, eval_vector]
      simp only [List.getD_eq_getElem?_getD, Vector.toList_map, List.map_map, List.getElem?_map,
        Vector.getElem?_toList]
      rw [show input_var_mom[k.val]? = some input_var_mom[k.val] by simp [k.isLt]]
      simp only [Option.map_some, Option.getD_some, Function.comp, ProvableStruct.eval_eq_eval]
    rw [hmk, show ProvableStruct.eval env (zeroV : Var Ext (F P)) = ⟨0, 0, 0⟩ by
      simp [zeroV, circuit_norm, explicit_provable_type], toE_insAt, toE_zero_ext]
  -- the completed polynomial
  have hv : eval env (Vector.ofFn (insAt n f hf mV input_var_sent)) =
      Vector.ofFn (insAt n f hf (ProvableStruct.eval env mV) input_sent) := by
    rw [eval_vector]
    ext k hk
    rw [Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, ProvableStruct.eval_eq_eval,
      ← hs]
    exact eval_insAt env n f hf mV input_var_sent ⟨k, hk⟩
  rw [hv] at hH
  unfold roundSpec roundM
  rw [hH, polyM_eq, length_ins _ _ _ (by simpa using hf)]
  simp only [List.length_map, Vector.length_toList]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n + 1 := Finset.mem_range.1 hk
  congr 1
  rw [List.getD_eq_getElem?_getD, Vector.toList_ofFn, List.getElem?_ofFn]
  simp only [List.ofFnNthVal, hk', ↓reduceDIte, Option.getD_some]
  rw [toE_insAt, hM, dotM_eq _ _ (by
    rw [length_ins _ _ _ (by simpa using hf)]; simp)]
  simp only [List.length_map, Vector.length_toList]

theorem round_completeness (n f : ℕ) (hf : f ≤ n) :
    Completeness (F P) (roundMain n f hf) (fun _ => True) := by
  circuit_proof_start [roundMain, witnessEq, Horner]
  simp_all

/-- **The shared sumcheck round gadget**: `n` sent coefficients, the fixed one at `f`. -/
def PscRound (n f : ℕ) (hf : f ≤ n) : FormalCircuit (F P) (RoundIn n (n + 1)) Ext where
  main := roundMain n f hf
  Spec := roundSpec n f
  soundness := round_soundness n f hf
  completeness := round_completeness n f hf

/-- **Cells per round: `3 + 3 (n + 1)`** (the missing coefficient, then Horner over `n + 1`
coefficients). Degree-2 rounds (`n = 2`): 12 cells; degree 3: 15. Kernel-checked for every `n`. -/
theorem round_localLength (n f : ℕ) (hf : f ≤ n) (i : Var (RoundIn n (n + 1)) (F P)) :
    (PscRound n f hf).localLength i = 3 + 3 * (n + 1) := by
  simp only [PscRound, circuit_norm, roundMain, witnessEq, Horner, hornerMain, MAdd]
  ring

/-- **Cells that mean upstream's values give upstream's next claim.** For a weight with
`fixedInv = 1` and `w.fixed ≤ n` (both makers), if the claim, the sent coefficients, the moments
and the challenge cells mean upstream's values (`toE = tw`), the output means
`polyAt (w.complete sent claim) r`, upstream's next running claim (`pscRound`). -/
theorem round_spec_tie {n : ℕ} (w : OnBytes.Psc.Weight) (hInv : w.fixedInv = OnBytes.oneE)
    (i : RoundIn n (n + 1) (F P)) (o : Ext (F P)) (sentW : List E) (claimW rW : E)
    (hspec : roundSpec n w.fixed i o) (hc : toE i.claim = tw claimW) (hr : toE i.r = tw rW)
    (hs : i.sent.toList.map toE = sentW.map tw) (hm : i.mom.toList.map toE = w.moment.map tw) :
    toE o = tw (OnBytes.Psc.polyAt (w.complete sentW claimW) rW) := by
  rw [round_tie w hInv, hspec, hc, hr, hs, hm]

/-! ## 4. The rounds of one sumcheck as a carried sequence

Positions `0 … len − 1` are the sumcheck's rounds, each with its own weight from a fixed public
list (`wts k`; the `z` of an equality weight is a coordinate of an earlier point, so it is part of
`wts`' data). The carried value is upstream's running claim and the challenges so far, at their
positions in a vector of `len` (unused places stay `zeroE`); the witness of round `k` is its sent
coefficients and its challenge. The step is upstream's `pscRound` update of the claim. One table
of `Round` rows with the position as a cell serves all rounds of one shape: nothing is elaborated
per round. -/

/-- The rounds of one sumcheck: claim and challenges. -/
def pscSeq (wts : ℕ → OnBytes.Psc.Weight) (len : ℕ) : Contract.SeqSpec where
  σ := E × Vector E len
  ω := fun _ => List E × E
  step := fun k x w =>
    if h : k < len ∧ w.1.length + 1 = (wts k).d then
      some (OnBytes.Psc.polyAt ((wts k).complete w.1 x.1) w.2, x.2.set k w.2 h.1)
    else none
  len := len
  inh := fun _ => ⟨([], OnBytes.zeroE)⟩

/-- **The row rule's premise for a round row**: the gadget's spec at cells that mean round `k`'s
claim, sent coefficients, moments and challenge gives upstream's step, with the output claim
meaning the next claim. (The challenges' vector is wiring: `x.2.set k r`.) -/
theorem pscSeq_step_of_spec {n : ℕ} (wts : ℕ → OnBytes.Psc.Weight) (len k : ℕ) (hk : k < len)
    (hInv : (wts k).fixedInv = OnBytes.oneE) (hd : n + 1 = (wts k).d)
    (i : RoundIn n (n + 1) (F P)) (o : Ext (F P)) (x : E × Vector E len) (sentW : List E) (rW : E)
    (hlen : sentW.length = n) (hspec : roundSpec n (wts k).fixed i o) (hc : toE i.claim = tw x.1)
    (hr : toE i.r = tw rW) (hs : i.sent.toList.map toE = sentW.map tw)
    (hm : i.mom.toList.map toE = (wts k).moment.map tw) :
    ∃ y, (pscSeq wts len).step k x (sentW, rW) = some y ∧ tw y.1 = toE o ∧
      y.2 = x.2.set k rW hk := by
  refine ⟨(OnBytes.Psc.polyAt ((wts k).complete sentW x.1) rW, x.2.set k rW hk), ?_, ?_, rfl⟩
  · show (if h : k < len ∧ sentW.length + 1 = (wts k).d then _ else none) = _
    rw [dif_pos ⟨hk, by omega⟩]
    rfl
  · exact (round_spec_tie (wts k) hInv i o sentW x.1 rW hspec hc hr hs hm).symm

end FlashVerify.Round
