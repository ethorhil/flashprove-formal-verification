import FlashVerify.Lane.Prox.RecordRowLGeneral
import FlashVerify.Lane.Prox.RecordFrontCompose
import FlashVerify.Lane.Enc.K2RowCheck
import Johnson.Desc.Own.SwitchRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-CT5: `rowL` evaluated on every made row (the close's tie `hRowL`)

`K2RowCheck.RowL.circuit n` only constrains `n` Bool cells to 1; `RowLTie` says those cells are the
bits of upstream's `ok (rowL S g r)` on the made rows. Here the rows are checked in the circuit with
Prox's shared row gadget (`Record.rowLGeneral`, PX-R, `Lane/Prox/RecordRowLGeneral.lean`; the
template-free family of `rowLCircuit`), once per made row, over one shared context block:

* `rowsEval q hg hp n`: input `EvalInput w r n` = the context cells (`RowContextCells w`, with the
  group index) and `n` row-cell blocks (`RowCells r`). Row `k` is checked by `rowLGeneral` on
  `(ctx, rows[k])`. No cells of its own; per row exactly the cells of Prox's `rowLGeneral`
  (`localLength_rowsEval`).
* `rows_of_spec`: its spec gives `ok (rowL (rowStatementAbs ctx) ctx.group (rowAbs rows[k]))` for
  every `k`.
* `rowLTie_of_eval`: with the Bool cells' spec (`RowLSpec`, from `RowL.circuit` in the close row)
  and the structural view `RowsView` (the cells are the made rows, target framed out; the context
  frames `S`; the group index is `g`), `RowLTie c S g rows` holds. `RowsView` is a pure read-back
  equation (Prox's `rowL_of_read_view`), no row predicate.
* `rowsEval_honest`: the prover assumptions are Prox's per-row `rowLGeneralHonest`.
-/

namespace FlashVerify.Lane.Enc.K2RowLEval
open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open FlashVerify.Lane.Prox.Record
open FlashVerify.Lane.Prox.RecordFront
open VerifiableInference.Desc

variable {w : RowContextSize} {r : RowSize} {n : ℕ}

/-- The context block (shared by all rows) and one row-cell block per made row. -/
abbrev EvalInput (w : RowContextSize) (r : RowSize) (n : ℕ) :=
  ProvablePair (RowContextCells w) (ProvableVector (RowCells r) n)

/-- Row `k`'s input to Prox's gadget: the shared context and the `k`-th row block. -/
def rowInputAt {K : Type} (k : Fin n) (x : EvalInput w r n K) : RowInput w r K :=
  (x.1, x.2[k.val])

theorem rowInputAt_eval (k : Fin n) (env : Environment (F P)) (x : Var (EvalInput w r n) (F P)) :
    eval env (rowInputAt k x) = rowInputAt k (eval env x) := by
  rw [CircuitType.eval_var_provablePair (M := RowContextCells w) (N := RowCells r) env
    (rowInputAt k x)]
  simp only [rowInputAt]
  rw [left_eval env x, getElem_eval_vector env x.2 k.val k.isLt, right_eval env x]

/-- Prox's `rowLGeneral` on row `k`. -/
def rowCheck (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P) (k : Fin n) :
    Checked (EvalInput w r n) :=
  project (rowInputAt k) (rowInputAt k) (rowInputAt_eval k)
    ⟨rowLGeneral w r q hg hp, fun _ _ => trivial⟩

/-- **The gadget**: `rowL` on every made row. -/
def rowsEval (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P) (n : ℕ) :
    Checked (EvalInput w r n) :=
  sequence ((List.finRange n).map (rowCheck q hg hp))

/-- **Soundness**: every row block passes `rowL` at the context's statement and group. -/
theorem rows_of_spec (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    (x : EvalInput w r n (F P)) (d : ProverData (F P))
    (h : (rowsEval q hg hp n).circuit.Spec x () d) (k : Fin n) :
    Ground.ok (Ground.rowL (rowStatementAbs x.1) x.1.group.val (rowAbs x.2[k.val])) = true :=
  (sequence_spec _ x d).mp h (rowCheck q hg hp k) (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)

/-- **The read-back view** (structural only): the context frames `S`, its group index is `g`, and
the row blocks are the made rows in order, target framed out (`rowL` never reads it). -/
structure RowsView (x : EvalInput w r n (F P)) (S : OnBytes.Statement) (g : ℕ)
    (rows : List OnBytes.Row) : Prop where
  context : rowStatementFrame S = rowStatementFrame (rowStatementAbs x.1)
  group : g = x.1.group.val
  rows : rows.map (fun row => { row with target := OnBytes.zeroE }) = x.2.toList.map rowAbs

theorem length_of_view {x : EvalInput w r n (F P)} {S : OnBytes.Statement} {g : ℕ}
    {rows : List OnBytes.Row} (hv : RowsView x S g rows) : rows.length = n := by
  simpa using congrArg List.length hv.rows

/-- Every made row passes upstream's `rowL` at `S`, `g`. -/
theorem rowL_of_eval (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    {x : EvalInput w r n (F P)} {d : ProverData (F P)} {S : OnBytes.Statement} {g : ℕ}
    {rows : List OnBytes.Row} (h : (rowsEval q hg hp n).circuit.Spec x () d)
    (hv : RowsView x S g rows) : ∀ row ∈ rows, Ground.ok (Ground.rowL S g row) = true := by
  intro row hrow
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrow
  have hk' : k < n := length_of_view hv ▸ hk
  refine rowL_of_read_view (rowInputAt ⟨k, hk'⟩ x) S g rows[k] hv.context hv.group ?_
    (rows_of_spec q hg hp x d h ⟨k, hk'⟩)
  have e := congrArg (fun l => l[k]?) hv.rows
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hk', Option.map_some, Option.some.injEq] at e
  exact e

/-- **`hRowL` from the circuit**: the Bool cells (`RowL.circuit`) and the rows checked here, tied by
the read-back view, give the close's `RowLTie`. -/
theorem rowLTie_of_eval (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    {x : EvalInput w r n (F P)} {d : ProverData (F P)} {c : Vector (F P) n}
    {S : OnBytes.Statement} {g : ℕ} {rows : List OnBytes.Row}
    (hc : K2RowCheck.RowLSpec c) (h : (rowsEval q hg hp n).circuit.Spec x () d)
    (hv : RowsView x S g rows) : K2RowCheck.RowLTie c S g rows := by
  have hlen := length_of_view hv
  have hall := rowL_of_eval q hg hp h hv
  unfold K2RowCheck.RowLTie
  apply List.ext_getElem (by simp [hlen])
  intro k h1 h2
  rw [List.getElem_map, hall _ (List.getElem_mem _)]
  have hk : k < n := by simpa using h1
  rw [Vector.getElem_toList]
  exact hc ⟨k, hk⟩

/-! ## Completeness -/

theorem sequence_honest {I : TypeMap} [ProvableType I] (checks : List (Checked I)) (i : I (F P))
    (d : ProverData (F P)) (hint : ProverHint (F P)) :
    (sequence checks).circuit.ProverAssumptions i d hint ↔
      ∀ a ∈ checks, a.circuit.ProverAssumptions i d hint := by
  induction checks with
  | nil =>
    simp [FlashVerify.Lane.Prox.RecordFront.sequence, FlashVerify.Lane.Prox.RecordFront.empty]
  | cons a rest ih =>
    simp [FlashVerify.Lane.Prox.RecordFront.sequence, FlashVerify.Lane.Prox.RecordFront.both, ih]

/-- **The honest prover's side**: Prox's per-row assumptions on every row block. -/
theorem rowsEval_honest (q : RowShapeConfig w r) (hg : w.groups ≤ P) (hp : w.pads ≤ P)
    (x : EvalInput w r n (F P)) (d : ProverData (F P)) (hint : ProverHint (F P))
    (h : ∀ k : Fin n, rowLGeneralHonest w r q hg hp (rowInputAt k x) d hint) :
    (rowsEval q hg hp n).circuit.ProverAssumptions x d hint := by
  refine (sequence_honest _ x d hint).mpr ?_
  intro a ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
  exact h k

/-! ## The made rows without their targets do not read `y` (the G16 outputs)

In upstream `switchGenerators` the symbols enter a generator row only as its `target`; the carried
and sample rows keep old targets. `rowL` never reads `target`, so the rowL evaluation needs no
G16 output cell: `swRows_untarget` (any two `y` that both give rows give the same rows, targets
framed out). -/

/-- A row with its target framed out (what `rowL` reads). -/
def untarget (row : OnBytes.Row) : OnBytes.Row := { row with target := OnBytes.zeroE }

theorem foldl_rel {α β : Type} (R : α → α → Prop) (f g : α → β → α)
    (h : ∀ a a' b, R a a' → R (f a b) (g a' b)) :
    ∀ (l : List β) (a a' : α), R a a' → R (l.foldl f a) (l.foldl g a')
  | [], _, _, hr => hr
  | b :: l, a, a', hr => foldl_rel R f g h l _ _ (h a a' b hr)

theorem switchGenerators_untarget (W : OnBytes.SwitchFrame) (old : OnBytes.SingleRows) (x : ℕ)
    (s s' : ℕ → OnBytes.E) :
    (OnBytes.switchGenerators W old x s).map untarget =
      (OnBytes.switchGenerators W old x s').map untarget := by
  simp only [OnBytes.switchGenerators, List.map_cons, List.map_append, List.map_map]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.append ?_ ?_)
  · first | rfl | simp [untarget]
  · rw [List.map_reverse, List.map_reverse]
    congr 1
    refine (foldl_rel (fun a b : List OnBytes.Row × ℕ => a.1.map untarget = b.1.map untarget ∧
      a.2 = b.2) _ _ ?_ _ _ _ ⟨rfl, rfl⟩).1
    intro a a' k hr
    -- `R` must be given: left as `_`, unification reads the beta-reduced `∧` goal as `R := And`
    refine foldl_rel (fun a b : List OnBytes.Row × ℕ => a.1.map untarget = b.1.map untarget ∧
      a.2 = b.2) _ _ ?_ (List.range k.rows) a a' hr
    rintro ⟨l, i⟩ ⟨l', i'⟩ b ⟨h1, h2⟩
    dsimp only at h1 h2
    subst h2
    exact ⟨by simp only [List.map_cons, h1] <;> rfl, rfl⟩
  · first
      | rfl
      | (apply List.map_congr_left; intro j _
         first | rfl | simp [Function.comp_def, untarget])

theorem mapM_rel {α β : Type} (R : β → β → Prop) (f g : α → Option β)
    (h : ∀ a u v, f a = some u → g a = some v → R u v) :
    ∀ (l : List α) (us vs : List β), l.mapM f = some us → l.mapM g = some vs →
      List.Forall₂ R us vs
  | [], us, vs, hu, hv => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hu hv
    subst hu; subst hv; exact List.Forall₂.nil
  | a :: l, us, vs, hu, hv => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hu hv
    obtain ⟨u, hfu, us', hus, rfl⟩ := hu
    obtain ⟨v, hgv, vs', hvs, rfl⟩ := hv
    exact List.Forall₂.cons (h a u v hfu hgv) (mapM_rel R f g h l us' vs' hus hvs)

theorem flatten_untarget {us vs : List (List OnBytes.Row)}
    (h : List.Forall₂ (fun u v => u.map untarget = v.map untarget) us vs) :
    us.flatten.map untarget = vs.flatten.map untarget := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [List.flatten_cons, List.map_append, hab, ih]

/-- **The made rows, targets framed out, do not depend on the symbols `y`.** -/
theorem swRows_untarget {S old T g anew pos} {y y' : Array OnBytes.E}
    {rows rows' : List OnBytes.Row}
    (h : VerifiableInference.Desc.Own.swRows S old T g anew pos y = some rows)
    (h' : VerifiableInference.Desc.Own.swRows S old T g anew pos y' = some rows') :
    rows.map untarget = rows'.map untarget := by
  simp only [VerifiableInference.Desc.Own.swRows, bind, pure, guard, Option.bind_eq_some_iff,
    Option.some.injEq] at h h'
  split at h <;> split at h' <;> simp only [reduceCtorEq, false_and, exists_false] at h h'
  obtain ⟨_, -, W, hW, c, hc, sm, hsm, gs, hgs, rfl⟩ := h
  obtain ⟨_, -, W', hW', c', hc', sm', hsm', gs', hgs', rfl⟩ := h'
  rw [hW] at hW'; cases hW'
  rw [hc] at hc'; cases hc'
  rw [hsm] at hsm'; cases hsm'
  simp only [List.map_cons, List.map_append]
  refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) rfl (flatten_untarget ?_))
  refine mapM_rel _ _ _ ?_ _ _ _ hgs hgs'
  intro x u v hu hv
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨i', hi', rfl⟩ := hv
  rw [hi] at hi'; cases hi'
  exact switchGenerators_untarget _ _ _ _ _

end FlashVerify.Lane.Enc.K2RowLEval
