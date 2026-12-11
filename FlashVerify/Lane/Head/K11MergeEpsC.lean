import FlashVerify.Field.EqEval

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K11-D: the remainder `wsEpsT` in cells (`EpsT`)

The flat product of `K11MergeEps.tw_wsEpsT` as one gadget: the taken 'A' groups' product `a`
(one cell triple, from the premise `ADot`), then one `EqEval` over `1 + nE + nT` pairs — a dummy
`eq1(1, 1) = 1` (so no count is 0), the `nE` pairs `(pt_k, X(bs k))` and the `nT` pairs
`(0, X(ts j))` — and one `Mul`. The coordinate of column bit `b` is the cell `rm[lk − 1 − b]`
(wiring, no cells). Cells: `6 (1 + nE + nT) + 3`.
-/

namespace FlashVerify.Lane.Head.K11Merge

open FlashVerify.E3

/-- The gadget's input: the 'A' product, the 'E' pairs' pt cells, the merge's challenges. -/
structure EpsIn (nE lk : ℕ) (F : Type) where
  a : Ext F
  pt : Vector (Ext F) nE
  rm : Vector (Ext F) lk
deriving ProvableStruct

/-- The cell of column bit `b`. -/
def sel (lk : ℕ) [NeZero lk] (b : ℕ) : Fin lk := ⟨lk - 1 - b, by have := NeZero.pos lk; omega⟩

instance neZeroK (nE nT : ℕ) : NeZero (1 + nE + nT) := ⟨by omega⟩

/-- The left points: 1, the pt cells, zeros. -/
def avec {nE lk : ℕ} (nT : ℕ) (i : Var (EpsIn nE lk) (F P)) : Vector (Var Ext (F P)) (1 + nE + nT) :=
  (#v[oneV] ++ i.pt) ++ Vector.replicate nT zeroV

/-- The right points: 1, the columns of the 'E' pairs, the free columns. -/
def bvec {nE lk nT : ℕ} [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) (i : Var (EpsIn nE lk) (F P)) :
    Vector (Var Ext (F P)) (1 + nE + nT) :=
  (#v[oneV] ++ Vector.ofFn fun k => i.rm[sel lk (bs k)]) ++ ts.map fun b => i.rm[sel lk b]

def epsMain (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT)
    (i : Var (EpsIn nE lk) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let e ← EqEval (1 + nE + nT) ⟨avec nT i, bvec bs ts i⟩
  Mul ⟨i.a, e⟩

instance epsElaborated (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) :
    ElaboratedCircuit (F P) (EpsIn nE lk) Ext (epsMain nE lk nT bs ts) := by
  elaborate_circuit

/-- **The gadget's spec**: `a · ∏_k eq1(pt_k, X(bs k)) · ∏_j eq1(0, X(ts j))`. -/
def epsSpec (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) (i : EpsIn nE lk (F P))
    (o : Ext (F P)) : Prop :=
  toE o = toE i.a *
    (((List.finRange nE).map fun k => Alg.eq1 (toE i.pt[k]) (toE i.rm[sel lk (bs k)])).prod *
      (ts.toList.map fun b => Alg.eq1 0 (toE i.rm[sel lk b])).prod)

theorem prod_range_zip {α : Type} (f : α → α → Cb.Gl.E) (d : α) (K : ℕ) (l1 l2 : List α)
    (h1 : l1.length = K) (h2 : l2.length = K) :
    ∏ t ∈ Finset.range K, f (l1.getD t d) (l2.getD t d) = ((l1.zip l2).map fun p => f p.1 p.2).prod := by
  subst h1
  induction l1 generalizing l2 with
  | nil => simp
  | cons x l1 ih =>
    match l2, h2 with
    | y :: l2, h2 =>
      rw [List.length_cons, Finset.prod_range_succ', List.zip_cons_cons, List.map_cons,
        List.prod_cons, mul_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih l2 (by simpa using h2)]

theorem eval_one (env : Environment (F P)) : ProvableStruct.eval env oneV = (⟨1, 0, 0⟩ : Ext (F P)) := by
  simp [oneV, circuit_norm, explicit_provable_type]

theorem eval_zero (env : Environment (F P)) : ProvableStruct.eval env zeroV = (⟨0, 0, 0⟩ : Ext (F P)) := by
  simp [zeroV, circuit_norm, explicit_provable_type]

theorem eval_avec (env : Environment (F P)) {nE lk : ℕ} (nT : ℕ) (i : Var (EpsIn nE lk) (F P)) :
    (eval env (avec nT i)).toList = ⟨1, 0, 0⟩ :: ((eval env i.pt).toList ++ List.replicate nT ⟨0, 0, 0⟩) := by
  rw [eval_vector, eval_vector]
  unfold avec
  rw [Vector.toList_map, Vector.toList_map, Vector.toList_append, Vector.toList_append,
    Vector.toList_replicate, List.map_append, List.map_append, List.map_replicate]
  simp [ProvableStruct.eval_eq_eval, eval_one, eval_zero]

theorem eval_bvec (env : Environment (F P)) {nE lk nT : ℕ} [NeZero lk] (bs : Fin nE → ℕ)
    (ts : Vector ℕ nT) (i : Var (EpsIn nE lk) (F P)) :
    (eval env (bvec bs ts i)).toList = ⟨1, 0, 0⟩ ::
      (((List.finRange nE).map fun k => (eval env i.rm)[sel lk (bs k)]) ++
        ts.toList.map fun b => (eval env i.rm)[sel lk b]) := by
  rw [eval_vector, eval_vector]
  unfold bvec
  rw [Vector.toList_map, Vector.toList_append, Vector.toList_append, Vector.toList_ofFn,
    Vector.toList_map]
  simp [ProvableStruct.eval_eq_eval, eval_one, List.ofFn_eq_map, Function.comp_def]

theorem zip_fin {α β : Type} {n : ℕ} (v : Vector α n) (f : Fin n → β) :
    v.toList.zip ((List.finRange n).map f) = (List.finRange n).map fun k => (v[k], f k) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem zip_rep {α β : Type} (z : α) : ∀ (l : List β), (List.replicate l.length z).zip l = l.map fun y => (z, y)
  | [] => rfl
  | y :: l => by rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, zip_rep z l, List.map_cons]

theorem toE_one : toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 := by
  apply Code.Cubic.ext <;> rfl

theorem toE_zero : toE (⟨0, 0, 0⟩ : Ext (F P)) = 0 := by
  apply Code.Cubic.ext <;> rfl

theorem eps_soundness (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) :
    Soundness (F P) (epsMain nE lk nT bs ts) (fun _ => True) (epsSpec nE lk nT bs ts) := by
  circuit_proof_start [epsMain, EqEval, eqSpec, FlashVerify.E3.Mul, FlashVerify.E3.mulSpec]
  obtain ⟨hE, hM⟩ := h_holds
  obtain ⟨ha, hpt, hrm⟩ := h_input
  unfold epsSpec
  refine hM.trans ?_
  rw [hE, prod_range_zip (fun a b => Alg.eq1 (toE a) (toE b)) _ _ _ _ (by simp) (by simp),
    eval_avec, eval_bvec]
  simp only [hpt, hrm]
  have hl : input_pt.toList.length = ((List.finRange nE).map fun k => input_rm[sel lk (bs k)]).length := by
    simp
  have hz : (List.replicate nT (⟨0, 0, 0⟩ : Ext (F P))).zip (ts.toList.map fun b => input_rm[sel lk b]) =
      (ts.toList.map fun b => input_rm[sel lk b]).map fun y => ((⟨0, 0, 0⟩ : Ext (F P)), y) := by
    have := zip_rep (⟨0, 0, 0⟩ : Ext (F P)) (ts.toList.map fun b => input_rm[sel lk b])
    simpa using this
  rw [List.zip_cons_cons, List.zip_append hl, List.map_cons, List.map_append, List.prod_cons,
    List.prod_append, zip_fin, hz]
  simp only [List.map_map, Function.comp_def, toE_one, toE_zero]
  have h11 : Alg.eq1 (1 : Cb.Gl.E) 1 = 1 := by simp [Alg.eq1]
  rw [h11, one_mul]

theorem eps_completeness (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) :
    Completeness (F P) (epsMain nE lk nT bs ts) (fun _ => True) := by
  circuit_proof_start [epsMain, EqEval, FlashVerify.E3.Mul]

/-- **The remainder gadget.** -/
def EpsT (nE lk nT : ℕ) [NeZero lk] (bs : Fin nE → ℕ) (ts : Vector ℕ nT) :
    FormalCircuit (F P) (EpsIn nE lk) Ext where
  main := epsMain nE lk nT bs ts
  Spec := epsSpec nE lk nT bs ts
  soundness := eps_soundness nE lk nT bs ts
  completeness := eps_completeness nE lk nT bs ts

end FlashVerify.Lane.Head.K11Merge
