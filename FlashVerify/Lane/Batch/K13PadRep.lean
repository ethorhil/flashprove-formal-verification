import FlashVerify.Lane.Batch.K13EvalShape
import FlashVerify.Serial.Erase

/-!
# K13 `PadRep` as a circuit check (value-law view)

**What upstream K13 needs.** The eighth clause of `rowL` on K13's addLaid evaluation row
(`K13EvalShape.row`) is `padClause S g row`: every pad place `(o, part, i)` of every member `o`
of the row's group has field coefficient 0. `K13RowClauses.pad_checked` gets it from
`PadRep x places S G row` plus `PadsSpec x`; `K13EvalShape.pad_bind` gives `PadRep` for the exact
coefficient view `padValues`. Missing so far: constraints on the circuit's own `Input` cells
(point, masks, target) that imply `PadsSpec (padValues …)`. This file supplies them.

**The coefficient at a pad place, read** (`coef_pad`): the row is
`addLaid ({target}.addMasks maskForm) w lay [Tensor.eq point]`, so its coefficient at
`(o, part, i)` is the sum of the masks whose slot sits at `(o, .mask, i)` (plan data: `pick`) plus,
only when `o = w`, `part = .main` and the laid entry number `lay.entryAt (i mod 2^bits)` is below
`2^n` (plan data: `hit`), the weight `eqW(point, ·)`. The plan fixes `slots`, `w`, `lay`, the
statement's groups and pad lists, so each pad cell is a **fixed linear form in the mask cells**
whenever `hit` is false.

**The circuit** (`padCircuit`): per pad place, three linear `assertZero`s on the selected mask sum;
at a `hit` place the cell is the constant 1, so the circuit is unsatisfiable there (a completeness
loss for a plan that puts a pad inside W's laid vector, never a soundness loss; an honest row
has coefficient eqW(point, e) ≠ 0 there for a generic point, so such a plan never passes anyway).
No witness cells: `padMain_length`. Constraints: 3 per pad place.

**Value law** (`padClause_stErase`, `padClause_erasedEq`, `pads_stErase`): the clause and the plan
read only group members and oracle pad lists, which `stErase` keeps. So the check and its plan
depend on the state only up to E = `ErasedEq`; nothing reads a form path.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13PadRep

open FlashVerify.E3
open VerifiableInference.Desc
open VerifiableInference.Desc.K2.Honest (padClause)
open OnBytes (Statement Group Row Slot Part Tensor VectorLay)
open OnBytes.Slice (readE coefAt)
open K13EvalShape (Input row pads padValues word)

/-- A pad place: oracle, part, index. -/
abbrev Place := Nat × Part × Nat

/-! ## Plan data -/

/-- The laid eq tensor reaches this place (W's main table, inside the vector). -/
def hit (lay : VectorLay) (w n : Nat) (p : Place) : Bool :=
  (w == p.1 && Part.main == p.2.1) && decide (lay.entryAt (p.2.2 % 2 ^ lay.bits) < 2 ^ n)

/-- The mask slot sits at this place. -/
def pick (s : Slot) (p : Place) : Bool :=
  decide (s.oracle = p.1 ∧ Part.mask = p.2.1 ∧ s.index = p.2.2)

/-- The value of the selected mask sum at a place. -/
def maskSum {n m : Nat} (slots : Vector Slot m) (x : Input n m (F P)) (p : Place) : Cb.Gl.E :=
  ((List.finRange m).map fun k => if pick slots[k] p then toE x.masks[k] else 0).sum

/-- **The PadRep spec the circuit enforces**: no pad place is hit, and each pad place's selected
mask sum is 0. -/
def PadCk {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m) (ps : List Place)
    (x : Input n m (F P)) : Prop :=
  ∀ p ∈ ps, hit lay w n p = false ∧ maskSum slots x p = 0

/-! ## The coefficient at a place, read -/

theorem zip_sum {α β γ : Type} [AddCommMonoid γ] {m : Nat} (v : Vector α m) (u : Vector β m)
    (f : α × β → γ) :
    ((v.zip u).toList.map f).sum = ((List.finRange m).map fun k => f (v[k], u[k])).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem coef_masks {n m : Nat} (slots : Vector Slot m) (x : Input n m (F P)) (p : Place) :
    coefAt (({ target := word x.target } : Row).addMasks (K13EvalShape.maskForm slots x))
      p.1 p.2.1 p.2.2 = maskSum slots x p := by
  have h := congrArg (fun r : OnBytes.Slice.RowF => r.coef p.1 p.2.1 p.2.2)
    (OnBytes.Slice.readRow_addMasks (K13EvalShape.maskForm slots x) (word x.target))
  simp only [OnBytes.Slice.readRow, OnBytes.Slice.RowF.ofMasks] at h
  change readE _ = _
  rw [h, maskSum, OnBytes.Slice.readForm, K13EvalShape.maskForm, List.map_map, List.map_map,
    zip_sum]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, K13EvalShape.word_read, pick]
  by_cases h1 : slots[k.val].oracle = p.1 <;> by_cases h2 : Part.mask = p.2.1 <;>
    by_cases h3 : slots[k.val].index = p.2.2 <;> simp [h1, h2, h3]

/-- **The pad coefficient of K13's evaluation row, off W's laid vector.** -/
theorem coef_pad {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (x : Input n m (F P)) (hn : n ≤ lay.bits) (p : Place) (hp : hit lay w n p = false) :
    coefAt (row lay w slots x) p.1 p.2.1 p.2.2 = maskSum slots x p := by
  rw [row, OnBytes.Slice.coefAt_addLaid, coef_masks]
  have hv : (Tensor.eq (x.point.toList.map word)).denseVars = [] := rfl
  have hl : (Tensor.eq (x.point.toList.map word)).vars = n := by
    simp [Tensor.vars, Tensor.eq]
  unfold hit at hp
  by_cases hw : (w == p.1 && Part.main == p.2.1) = true
  · rw [if_pos hw]
    rw [hw, Bool.true_and, decide_eq_false_iff_not] at hp
    rw [List.map_singleton, List.sum_singleton,
      OnBytes.Slice.readE_onTable lay _ hv (by rw [hl]; exact hn), hl, if_neg hp, add_zero]
  · rw [if_neg hw, add_zero]

/-! ## The circuit -/

/-- The cell checked at a place: the selected mask sum, or 1 at a hit place. -/
def cellOf {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m) (p : Place)
    (x : Var (Input n m) (F P)) : Var Ext (F P) :=
  if hit lay w n p then ⟨1, 0, 0⟩ else
    ⟨exprSum ((List.finRange m).map fun k => if pick slots[k] p then x.masks[k].c0 else 0),
     exprSum ((List.finRange m).map fun k => if pick slots[k] p then x.masks[k].c1 else 0),
     exprSum ((List.finRange m).map fun k => if pick slots[k] p then x.masks[k].c2 else 0)⟩

def padMain {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m) (ps : List Place)
    (x : Var (Input n m) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (Vector.ofFn fun j : Fin ps.length => cellOf lay w slots ps[j] x) fun v => do
    assertZero v.c0
    assertZero v.c1
    assertZero v.c2

instance padElaborated {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (ps : List Place) :
    ElaboratedCircuit (F P) (Input n m) unit (padMain lay w slots ps) := by
  elaborate_circuit

theorem eval_masks {n m : Nat} (env : Environment (F P)) (x : Var (Input n m) (F P))
    (k : Fin m) :
    Expression.eval env x.masks[k].c0 = (eval env x).masks[k].c0 ∧
    Expression.eval env x.masks[k].c1 = (eval env x).masks[k].c1 ∧
    Expression.eval env x.masks[k].c2 = (eval env x).masks[k].c2 := by
  rcases x with ⟨xp, xm, xt⟩
  simp [circuit_norm, explicit_provable_type, eval_vector]

theorem cell_eval {n m : Nat} (env : Environment (F P)) (lay : VectorLay) (w : Nat)
    (slots : Vector Slot m) (p : Place) (x : Var (Input n m) (F P)) (hp : hit lay w n p = false) :
    Expression.eval env (cellOf lay w slots p x).c0 = (maskSum slots (eval env x) p).c0 ∧
    Expression.eval env (cellOf lay w slots p x).c1 = (maskSum slots (eval env x) p).c1 ∧
    Expression.eval env (cellOf lay w slots p x).c2 = (maskSum slots (eval env x) p).c2 := by
  simp only [cellOf, hp, Bool.false_eq_true, if_false, maskSum, sum_c0, sum_c1, sum_c2,
    eval_exprSum, List.map_map]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 1; apply List.map_congr_left; intro k _) <;>
    (simp only [Function.comp_apply]; by_cases hk : pick slots[k] p = true)
  all_goals first
    | (simp only [hk, if_true]; first
        | exact (eval_masks env x k).1
        | exact (eval_masks env x k).2.1
        | exact (eval_masks env x k).2.2)
    | (simp only [hk, if_false, Bool.false_eq_true]; simp [circuit_norm])

theorem cell_hit {n m : Nat} (env : Environment (F P)) (lay : VectorLay) (w : Nat)
    (slots : Vector Slot m) (p : Place) (x : Var (Input n m) (F P)) (hp : hit lay w n p = true) :
    Expression.eval env (cellOf lay w slots p x).c0 = 1 := by
  simp [cellOf, hp, circuit_norm]

theorem one_ne : (1 : F P) ≠ 0 := one_ne_zero

theorem ext_eval (env : Environment (F P)) (v : Var Ext (F P)) :
    (ProvableStruct.eval env v).c0 = Expression.eval env v.c0 ∧
    (ProvableStruct.eval env v).c1 = Expression.eval env v.c1 ∧
    (ProvableStruct.eval env v).c2 = Expression.eval env v.c2 := by
  rcases v with ⟨a, b, c⟩
  simp [circuit_norm, explicit_provable_type]

theorem eval_input_masks {n m : Nat} (env : Environment (F P))
    (xp : Vector (Ext (Expression (F P))) n) (xm : Vector (Ext (Expression (F P))) m)
    (t0 t1 t2 : Expression (F P)) :
    (eval env (⟨xp, xm, ⟨t0, t1, t2⟩⟩ : Var (Input n m) (F P))).masks = eval env xm := by
  simp [circuit_norm, explicit_provable_type]

theorem maskSum_masks {n m : Nat} (slots : Vector Slot m) {x y : Input n m (F P)}
    (h : x.masks = y.masks) (p : Place) : maskSum slots x p = maskSum slots y p := by
  simp only [maskSum, h]

theorem pad_soundness {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (ps : List Place) :
    GeneralFormalCircuit.Soundness (Input := Input n m) (Output := unit) (F P)
      (padMain lay w slots ps) (fun _ _ => True) (fun x _ _ => PadCk lay w slots ps x) := by
  circuit_proof_start [padMain]
  obtain ⟨_, hm, _, _, _⟩ := h_input
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have h := h_holds ⟨j, hj⟩
  simp only [(ext_eval env _).1, (ext_eval env _).2.1, (ext_eval env _).2.2] at h
  have hX := eval_input_masks env input_var_point input_var_masks input_var_target_c0
    input_var_target_c1 input_var_target_c2
  rw [hm] at hX
  cases hh : hit lay w n ps[j]
  · refine ⟨rfl, ?_⟩
    obtain ⟨e0, e1, e2⟩ := cell_eval env lay w slots ps[j] _ hh
    rw [maskSum_masks slots (y := ⟨input_point, input_masks, ⟨input_target_c0, input_target_c1, input_target_c2⟩⟩) hX] at e0 e1 e2
    obtain ⟨h0, h1, h2⟩ := h
    apply Code.Cubic.ext
    · rw [← e0]; exact h0
    · rw [← e1]; exact h1
    · rw [← e2]; exact h2
  · exact absurd (h.1.symm.trans (cell_hit env lay w slots ps[j] _ hh)).symm one_ne

theorem pad_completeness {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (ps : List Place) :
    GeneralFormalCircuit.Completeness (Input := Input n m) (Output := unit) (F P)
      (padMain lay w slots ps) (fun x _ _ => PadCk lay w slots ps x)
      (fun x _ _ => PadCk lay w slots ps x) := by
  circuit_proof_start [padMain]
  refine ⟨?_, h_assumptions⟩
  intro j
  obtain ⟨_, hm, _, _, _⟩ := h_input
  obtain ⟨hh, hz⟩ := h_assumptions ps[j.val] (List.getElem_mem _)
  have hX := eval_input_masks env.toEnvironment input_var_point input_var_masks
    input_var_target_c0 input_var_target_c1 input_var_target_c2
  rw [hm] at hX
  obtain ⟨e0, e1, e2⟩ := cell_eval env.toEnvironment lay w slots ps[j.val] _ hh
  rw [maskSum_masks slots (y := ⟨input_point, input_masks, ⟨input_target_c0, input_target_c1, input_target_c2⟩⟩) hX, hz] at e0 e1 e2
  simp only [(ext_eval env.toEnvironment _).1, (ext_eval env.toEnvironment _).2.1,
    (ext_eval env.toEnvironment _).2.2]
  exact ⟨e0, e1, e2⟩

/-- **K13's pad check on the evaluation row's own Input cells.** -/
def padCircuit {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (ps : List Place) : GeneralFormalCircuit (F P) (Input n m) unit where
  main := padMain lay w slots ps
  elaborated := padElaborated lay w slots ps
  Spec x _ _ := PadCk lay w slots ps x
  ProverAssumptions x _ _ := PadCk lay w slots ps x
  ProverSpec x _ _ := PadCk lay w slots ps x
  soundness := pad_soundness lay w slots ps
  completeness := pad_completeness lay w slots ps

/-- No witness cells: the check is linear in the Input cells. -/
theorem padMain_length {n m : Nat} (lay : VectorLay) (w : Nat) (slots : Vector Slot m)
    (ps : List Place) (x : Var (Input n m) (F P)) (i : Nat) :
    (padMain lay w slots ps x).localLength i = 0 := by
  simp [padMain, circuit_norm]

/-! ## The premise K13 needs -/

/-- **Circuit output to K13's premise**: the check implies `PadsSpec` of the exact coefficient
view, hence (with `pad_bind`) the eighth clause. -/
theorem padsSpec_of {n m : Nat} (S : Statement) (G : Group) (lay : VectorLay) (w : Nat)
    (slots : Vector Slot m) (x : Input n m (F P)) (hn : n ≤ lay.bits)
    (hc : PadCk lay w slots (pads S G) x) :
    K13RowClauses.PadsSpec (padValues S G lay w slots x) := by
  intro j
  obtain ⟨hh, hz⟩ := hc (pads S G)[j.val] (List.getElem_mem _)
  have h := coef_pad lay w slots x hn _ hh
  rw [hz] at h
  simp only [padValues, Fin.getElem_fin, Vector.getElem_ofFn, K13EvalShape.fieldExt, h]
  exact ⟨rfl, rfl, rfl⟩

theorem padClause_of {n m : Nat} (S : Statement) (g : Nat) (G : Group) (lay : VectorLay)
    (w : Nat) (slots : Vector Slot m) (x : Input n m (F P)) (hg : S.groups[g]? = some G)
    (hn : n ≤ lay.bits) (hc : PadCk lay w slots (pads S G) x) :
    padClause S g (row lay w slots x) = true :=
  K13RowClauses.pad_checked hg (K13EvalShape.pad_bind S G lay w slots x)
    (padsSpec_of S G lay w slots x hn hc)

/-- **K13's evaluation row passes rowL** from the seven shape cells and this pad check:
no free TestsRep, PadRep or PadsSpec premise. -/
theorem rowL_of {n m : Nat} (S : Statement) (g w : Nat) (G : Group) (lay : VectorLay)
    (slots : Vector Slot m) (x : Input n m (F P)) (hg : S.groups[g]? = some G)
    (hn : n ≤ lay.bits) (h7 : K13Effects.TestsSpec (K13EvalShape.sevenCells S g w lay slots))
    (hc : PadCk lay w slots (pads S G) x) :
    Ground.ok (Ground.rowL S g (row lay w slots x)) = true :=
  K13EvalShape.checked S g w G lay slots x hg hn h7 (padsSpec_of S G lay w slots x hn hc)

/-! ## Value law: only erased-invariant data is read -/

theorem pads_stErase (S : Statement) (G : Group) :
    pads (Serial.stErase S) (Serial.groupErase G) = pads S G := by
  simp [pads, Serial.stErase, Serial.groupErase, Serial.oracleErase, Array.getElem?_map,
    Option.map_map, Function.comp_def]

theorem groups_stErase (S : Statement) (g : Nat) :
    (Serial.stErase S).groups[g]? = (S.groups[g]?).map Serial.groupErase := by
  simp [Serial.stErase, Array.getElem?_map]

theorem padClause_stErase (S : Statement) (g : Nat) (r : Row) :
    padClause (Serial.stErase S) g r = padClause S g r := by
  unfold padClause Ground.has
  rw [groups_stErase]
  cases S.groups[g]? with
  | none => rfl
  | some G =>
    simp [Serial.groupErase, Serial.stErase, Serial.oracleErase, Array.getElem?_map,
      Option.map_map, Function.comp_def]

/-- **E-invariance**: two first-chain states equal after erasing forms give the same pad clause. -/
theorem padClause_erasedEq {s s' : First.S} (h : Serial.ErasedEq s s') (g : Nat) (r : Row) :
    padClause s.st g r = padClause s'.st g r := by
  have hs : Serial.stErase s.st = Serial.stErase s'.st := congrArg (·.st) h
  rw [← padClause_stErase s.st, hs, padClause_stErase]

end FlashVerify.Lane.Batch.K13PadRep
