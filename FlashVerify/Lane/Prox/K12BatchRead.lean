import FlashVerify.Lane.Prox.K12StageClaim
import FlashVerify.Lane.Batch.OwnBatch

/-!
# K12-T2 item 1: what `Own.batch`'s claim form reads as (`batch_read`)

* `batch_read`: `read` of `Own.batch`'s output `c` is `Σ x^i · (row i's main sum)`, where a row's
  main sum (`Row.mainSum`, upstream `OnBytes/Iop/RowLaws.lean`) is each of its forms, terms and
  units carried by the layout insertion and scaled. This is Batch's `OwnBatch.batch_main` (upstream's
  `combine_main_sum` at `Own.batch`), restated on `K12StageClaim.read`; nothing is copied.
* `form_carry`: one form's share in a row's main sum is exactly `carrySteps` (the layout
  `insertChoice` + the scale by `oneE`) applied to that form, by value.
* `behind_read`: the behind batch of a K12 stage (`Test.csTest`: `Own.batch` at the drawn `θ`)
  whose row 0 is the carried row (one form on the group, no main terms/units/runs) reads as
  carried + `θ · Σ θ^i (generator/sample row i)`: the `hc'` of `tied_step`.
* `tied_behind`, `tied_behind_stage`: the per-stage step lemma with that `hc'` discharged; the new
  rows' reading is `newRows θ gens`.

Premises here are (a)/(c): `MainBlocksOk`/`RowFits` (plan shape, kind (c)), the run's row list
`r0 :: gens` (the switch laid them, state wiring), the carried row's shape (`swCarried`'s text) and
the guards (shape, item 4).
-/

namespace FlashVerify.Lane.Prox.K12BatchRead

open OnBytes
open FlashVerify.Lane.Prox.K12StageClaim
open FlashVerify.Lane.Prox.K12Settle (readE)

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- The reading of a list of rows batched with powers of `x`, on the group's main table. -/
def rowsRead (S : Statement) (L : GroupLayout) (x : E) (rows : List Row) : V :=
  fun J => hornerSum (readE x) (rows.map fun r => r.mainSum Model.Reading.gl S L oneE J)

/-- **`batch_read`**: `Own.batch`'s claim form reads as `Σ x^i · (row i's main sum)`. -/
theorem batch_read {S : Statement} {g : Nat} {input : RunInput} {x : E} {out : GroupRow}
    (h : VerifiableInference.Desc.Own.batch S g input x = some out)
    (hL : MainBlocksOk S input.layout) (hr : ∀ r ∈ input.rows.toList, RowFits S r) :
    read out.c = rowsRead S input.layout x input.rows.toList :=
  funext fun J => FlashVerify.Lane.Batch.OwnBatch.batch_main h hL hr J

theorem sum_map_zero {α : Type} (l : List α) (f : α → Cb.Gl.E) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 :=
  List.sum_eq_zero fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact h a ha

/-- A row whose only main-table summand is one form reads as that form's share. -/
theorem mainSum_one_form (S : Statement) (L : GroupLayout) (x : E) (J : Nat) (r : Row)
    (f : MainForm) (ht : ∀ t ∈ r.terms.toList, t.part ≠ .main)
    (hu : ∀ u ∈ r.units.toList, u.part ≠ .main) (hw : ∀ w ∈ r.runs.toList, w.part ≠ .main)
    (hf : r.forms.toList = [f]) :
    r.mainSum Model.Reading.gl S L x J =
      mainWeight (K := Cb.Gl.E) S L f.oracle J * readE (f.c.entry (mainBack S L f.oracle J)) *
        readE x := by
  unfold Row.mainSum
  rw [hf, sum_map_zero r.terms.toList, sum_map_zero r.units.toList,
    sum_map_zero r.runs.toList]
  all_goals first
    | (intro a ha; first
        | exact if_neg (ht a ha) | exact if_neg (hu a ha) | exact if_neg (hw a ha))
    | simp

/-- **One form's share is `carrySteps`**: the layout insertion and the scale, by value. -/
theorem form_carry (S : Statement) (L : GroupLayout) (o i first J : Nat) (F : Form)
    (hfind : L.find o = some i) (hk : L.kept.getD i false = false)
    (hm : L.mainFirst.getD i none = some first)
    (hv : ∀ v ∈ F.tensors, S.rowBits o .main ≤ v.vars) :
    mainWeight (K := Cb.Gl.E) S L o J * readE (F.entry (mainBack S L o J)) * readE oneE =
      read (runAll (carrySteps (S.rowBits o .main) L.k first oneE) F) J := by
  have hg : Guards (carrySteps (S.rowBits o .main) L.k first oneE) F := ⟨hv, trivial, trivial⟩
  rw [reads_all _ _ hg]
  unfold mainWeight mainBack
  rw [hfind]
  simp only [hk, hm, Bool.false_eq_true, ↓reduceIte]
  simp only [carrySteps, valAll, insertStep, scaleStep, K12StageClaim.read]

/-- What the new (non-carried) rows of a behind batch add: `θ · Σ θ^i row_i`. -/
def newRows (S : Statement) (L : GroupLayout) (theta : E) (gens : List Row) : V :=
  fun J => readE theta * rowsRead S L theta gens J

/-- The carried row: one form on a non-kept member of the layout, nothing else on main tables. -/
structure Carried (S : Statement) (L : GroupLayout) (r0 : Row) (f : MainForm) (first : Nat) :
    Prop where
  terms : ∀ t ∈ r0.terms.toList, t.part ≠ .main
  units : ∀ u ∈ r0.units.toList, u.part ≠ .main
  runs : ∀ w ∈ r0.runs.toList, w.part ≠ .main
  forms : r0.forms.toList = [f]
  member : ∃ i, L.find f.oracle = some i ∧ L.kept.getD i false = false ∧
    L.mainFirst.getD i none = some first

/-- **`behind_read`**: the behind batch's claim form reads as the carried form moved by
`carrySteps`, plus the new rows `θ · Σ θ^i row_i`. -/
theorem behind_read {S : Statement} {g : Nat} {input : RunInput} {theta : E} {out : GroupRow}
    (h : VerifiableInference.Desc.Own.batch S g input theta = some out)
    (hL : MainBlocksOk S input.layout) (hr : ∀ r ∈ input.rows.toList, RowFits S r)
    {r0 : Row} {gens : List Row} (hrows : input.rows.toList = r0 :: gens)
    {f : MainForm} {first : Nat} (hc : Carried S input.layout r0 f first)
    (hv : ∀ v ∈ f.c.tensors, S.rowBits f.oracle .main ≤ v.vars) :
    read out.c = fun J =>
      read (runAll (carrySteps (S.rowBits f.oracle .main) input.layout.k first oneE) f.c) J +
        newRows S input.layout theta gens J := by
  rw [batch_read h hL hr]
  funext J
  obtain ⟨i, hfind, hk, hm⟩ := hc.member
  simp only [rowsRead, newRows, hrows, List.map_cons, hornerSum]
  rw [mainSum_one_form S input.layout oneE J r0 f hc.terms hc.units hc.runs hc.forms,
    form_carry S input.layout f.oracle i first J f.c hfind hk hm hv]

theorem guards_left (ss tt : List Step) (f : Form) (h : Guards (ss ++ tt) f) :
    Guards ss f ∧ Guards tt (runAll ss f) := by
  induction ss generalizing f with
  | nil => exact ⟨trivial, h⟩
  | cons s ss ih =>
    obtain ⟨h1, h2⟩ := ih _ h.2
    exact ⟨⟨h.1, h1⟩, h2⟩

/-- **Per-stage step lemma with the behind batch's `hc'` discharged.** `pre` moves the old claim
to the carried form (fold + switch lift); the behind batch carries it with coefficient `oneE` and
adds the new rows; `T` gains `Ψ (newRows θ gens)`. -/
theorem tied_behind (pre rest : List Step) (T : V) (c : Form)
    {S : Statement} {g : Nat} {input : RunInput} {theta : E} {out : GroupRow}
    (h : VerifiableInference.Desc.Own.batch S g input theta = some out)
    (hL : MainBlocksOk S input.layout) (hr : ∀ r ∈ input.rows.toList, RowFits S r)
    {r0 : Row} {gens : List Row} (hrows : input.rows.toList = r0 :: gens)
    {f : MainForm} {first : Nat} (hc : Carried S input.layout r0 f first)
    (hF : f.c = runAll pre c)
    (hT : Tied ((pre ++ carrySteps (S.rowBits f.oracle .main) input.layout.k first oneE) ++ rest)
      T c)
    (hg : Guards (pre ++ carrySteps (S.rowBits f.oracle .main) input.layout.k first oneE) c) :
    Tied rest (fun J => T J + psi rest (newRows S input.layout theta gens) J) out.c := by
  have hv : ∀ v ∈ f.c.tensors, S.rowBits f.oracle .main ≤ v.vars := by
    rw [hF]; exact (guards_left _ _ c hg).2.1
  refine tied_stage _ rest T c out.c _ hT hg ?_
  rw [behind_read h hL hr hrows hc hv, runAll_append, hF]

/-- `tied_behind` at one K12 stage's moves (`stageSteps`: FOLD, switch lift, carry). -/
theorem tied_behind_stage (gam : List E) (eps : E) (vars : Nat) (cut : RowCut) (trb tb : Nat)
    (rest : List Step) (T : V) (c : Form)
    {S : Statement} {g : Nat} {input : RunInput} {theta : E} {out : GroupRow}
    (h : VerifiableInference.Desc.Own.batch S g input theta = some out)
    (hL : MainBlocksOk S input.layout) (hr : ∀ r ∈ input.rows.toList, RowFits S r)
    {r0 : Row} {gens : List Row} (hrows : input.rows.toList = r0 :: gens)
    {f : MainForm} {first : Nat} (hc : Carried S input.layout r0 f first)
    (hF : f.c = switchLift (c.fixLow gam eps) vars cut trb tb)
    (hT : Tied (stageSteps gam eps vars cut trb tb (S.rowBits f.oracle .main) input.layout.k first
      ++ rest) T c)
    (hg : Guards (stageSteps gam eps vars cut trb tb (S.rowBits f.oracle .main) input.layout.k
      first) c) :
    Tied rest (fun J => T J + psi rest (newRows S input.layout theta gens) J) out.c :=
  tied_behind ([foldStep gam eps] ++ liftSteps vars cut trb tb) rest T c h hL hr hrows hc
    (by rw [hF, switchLift_eq, runAll_append]; rfl) hT hg

end FlashVerify.Lane.Prox.K12BatchRead
