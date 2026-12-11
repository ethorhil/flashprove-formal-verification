import OnBytes.Iop.Cs
import Johnson.Desc.Own.Send
import Johnson.Desc.Ground.Calls

/-!
# Sample rows and switch rows have dense-free terms (Enc-SW, for Lookup's `TermsFree`)

`RowTermsFree r`: every term tensor of the row `r` has no dense variable (the shape of Lookup's
`TermsFree`, `Lane/Lookup/K8CutD.lean:245`). Base cases for 4.4's library:
- sample rows: `formMade_termsFree`, `rowsFor_termsFree` (generic in codes, shape, seeds);
- switch rows: `switchCarried_termsFree`, `switchOldSamples_termsFree`,
  `switchGenerators_termsFree` and the whole `switchRows_termsFree`.

Upstream puts dense-variable tensors only into forms; terms come from `Tensor.eq` (sample rows) and
`switchOnBox` of a `Tensor.product` (mask generator rows), neither with a dense variable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Enc.TermsFree

open OnBytes OnBytes.Params VerifiableInference

/-- Every term tensor of the row has no dense variable. -/
def RowTermsFree (r : Row) : Prop := ∀ t ∈ r.terms.toList, t.v.denseVars = []

/-! ## 1. Row operations -/

theorem free_of_terms {r r' : Row} (h : r'.terms = r.terms) (hr : RowTermsFree r) :
    RowTermsFree r' := by
  intro t ht
  rw [h] at ht
  exact hr t ht

theorem free_of_nil {r : Row} (h : r.terms = #[]) : RowTermsFree r := by
  intro t ht
  rw [h] at ht
  simp at ht

theorem free_empty : RowTermsFree ({} : Row) := free_of_nil rfl

theorem free_add {r : Row} (o : Nat) (p : Part) {v : Tensor} (hr : RowTermsFree r)
    (hv : v.denseVars = []) : RowTermsFree (r.add o p v) := by
  intro t ht
  simp only [Row.add, Array.toList_push, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact hr t ht
  · exact hv

theorem free_addForm {r : Row} (o : Nat) (c : Form) (hr : RowTermsFree r) :
    RowTermsFree (r.addForm o c) := free_of_terms rfl hr

theorem free_addUnit {r : Row} (o : Nat) (p : Part) (i : Nat) (x : E) (hr : RowTermsFree r) :
    RowTermsFree (r.addUnit o p i x) := free_of_terms rfl hr

theorem free_addRun {r : Row} (o : Nat) (p : Part) (first step : Nat) (c : Coeffs)
    (hr : RowTermsFree r) : RowTermsFree (r.addRun o p first step c) := free_of_terms rfl hr

/-! ## 2. Folds, `foldlM` and `mapM` keep an invariant -/

theorem foldl_inv {α β : Type _} (P : β → Prop) {f : β → α → β}
    (h : ∀ b a, P b → P (f b a)) : ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_inv P h l (f b a) (h b a hb)

theorem foldlM_inv {α β : Type _} (P : β → Prop) {f : β → α → Option β}
    (h : ∀ b a b', P b → f b a = some b' → P b') :
    ∀ (l : List α) (b b' : β), P b → l.foldlM f b = some b' → P b'
  | [], b, b', hb, he => by
    simp only [List.foldlM_nil] at he
    cases he
    exact hb
  | a :: l, b, b', hb, he => by
    rw [List.foldlM_cons] at he
    cases hf : f b a with
    | none => simp [hf] at he
    | some c =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some] at he
      exact foldlM_inv P h l c b' (h b a c hb hf) he

theorem mapM_inv {α β : Type _} (P : β → Prop) {f : α → Option β}
    (h : ∀ a b, f a = some b → P b) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → ∀ b ∈ l', P b
  | [], l', he => by
    simp only [List.mapM_nil] at he
    cases he
    simp
  | a :: l, l', he => by
    rw [List.mapM_cons] at he
    cases hf : f a with
    | none => simp [hf] at he
    | some c =>
      cases hm : l.mapM f with
      | none => simp [hf, hm] at he
      | some cs =>
        simp only [hf, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at he
        subst he
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h a b hf
        · exact mapM_inv P h l cs hm b hb

/-! ## 3. Sample rows -/

theorem eq_denseVars (z : List E) (x : E) : (Tensor.eq z x).denseVars = [] := rfl

/-- **A sample row has dense-free terms.** -/
theorem formMade_termsFree {codes : Codes} {s : OracleShape} {o : Nat} {seed : SampleSeed}
    {i : Nat} {r : Row} (h : VerifiableInference.Desc.Own.formMade codes s o seed i = some r) :
    RowTermsFree r := by
  unfold VerifiableInference.Desc.Own.formMade at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨places, -, rfl⟩ := h
  split
  · refine free_add _ _ ?_ (eq_denseVars _ _)
    split
    · refine free_add _ _ ?_ (eq_denseVars _ _)
      refine foldl_inv RowTermsFree ?_ _ _ (free_of_nil rfl)
      intro b a hb
      exact free_addUnit _ _ _ _ hb
    · refine foldl_inv RowTermsFree ?_ _ _ (free_of_nil rfl)
      intro b a hb
      exact free_addUnit _ _ _ _ hb
  · split
    · refine free_add _ _ ?_ (eq_denseVars _ _)
      refine foldl_inv RowTermsFree ?_ _ _ (free_of_nil rfl)
      intro b a hb
      exact free_addUnit _ _ _ _ hb
    · refine foldl_inv RowTermsFree ?_ _ _ (free_of_nil rfl)
      intro b a hb
      exact free_addUnit _ _ _ _ hb

/-- **The sample rows of a message have dense-free terms** (if the rows already collected do). -/
theorem rowsFor_termsFree {codes : Codes} {s : OracleShape} {o : Nat} {seeds : List SampleSeed} :
    ∀ (is : List Nat) (ys : List E) (acc : Array Row) (rows : Array Row) (ys' : List E),
      (∀ r ∈ acc.toList, RowTermsFree r) →
      Desc.Plain.rowsFor codes s o seeds is ys acc = some (rows, ys') →
      ∀ r ∈ rows.toList, RowTermsFree r
  | [], ys, acc, rows, ys', hacc, h => by
    simp only [Desc.Plain.rowsFor, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hacc
  | _ :: _, [], _, _, _, _, h => by simp [Desc.Plain.rowsFor] at h
  | i :: is, y :: ys, acc, rows, ys', hacc, h => by
    simp only [Desc.Plain.rowsFor] at h
    cases hs : seeds[i]? with
    | none => simp [hs] at h
    | some seed =>
      simp only [hs] at h
      cases hf : VerifiableInference.Desc.Own.formMade codes s o seed i with
      | none => simp [hf] at h
      | some row =>
        simp only [hf] at h
        refine rowsFor_termsFree is ys _ rows ys' ?_ h
        intro r hr
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hacc r hr
        · exact free_of_terms (r := row) rfl (formMade_termsFree hf)

/-! ## 4. Switch rows -/

theorem free_switchAddRestE {row : Row} (g : Nat) (part : Part) (pieces : List SwitchPiece)
    (coeff : Array E) (hr : RowTermsFree row) :
    RowTermsFree (switchAddRestE row g part pieces coeff) :=
  foldl_inv RowTermsFree (fun _ _ hb => free_addRun _ _ _ _ _ hb) pieces row hr

theorem free_switchAddRestF {row : Row} (g : Nat) (part : Part) (pieces : List SwitchPiece)
    (coeff : Array F) (hr : RowTermsFree row) :
    RowTermsFree (switchAddRestF row g part pieces coeff) :=
  foldl_inv RowTermsFree (fun _ _ hb => free_addRun _ _ _ _ _ hb) pieces row hr

theorem free_switchAddKept {row : Row} (pad : List PadPlace) (anew g : Nat) (restPart : Part)
    (places : SwitchPlaces) (oldPadAt : Nat) (c : Form) (hr : RowTermsFree row) :
    RowTermsFree (switchAddKept row pad anew g restPart places oldPadAt c) :=
  foldl_inv RowTermsFree (fun _ _ hb => free_addUnit _ _ _ _ (free_addUnit _ _ _ _ hb))
    pad.zipIdx _ (free_addForm _ _ hr)

theorem free_addKept (W : SwitchFrame) {row : Row} (k : KeptPlace) (c : Form)
    (hr : RowTermsFree row) : RowTermsFree (W.addKept row k c) :=
  free_switchAddKept _ _ _ _ _ _ _ hr

theorem switchOnBox_product_denseVars (b : SwitchBox) (f : List F) (x : E) (vars tb : Nat) :
    (switchOnBox b (Tensor.product f x) vars tb).denseVars = [] := rfl

/-- **The carried old claim has dense-free terms.** -/
theorem switchCarried_termsFree {W : SwitchFrame} {old : SingleRows} {r : Row}
    (h : switchCarried W old = some r) : RowTermsFree r := by
  unfold switchCarried at h
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [← Array.foldlM_toList] at hb
  have hbF : RowTermsFree b := by
    refine foldlM_inv RowTermsFree ?_ _ _ b (free_addForm _ _ free_empty) hb
    intro r f r' hr he
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at he
    obtain ⟨k, -, rfl⟩ := he
    exact free_addKept W k f.c hr
  refine free_of_terms rfl ?_
  refine foldl_inv RowTermsFree ?_ _ b hbF
  intro b' j hb'
  exact free_switchAddRestE _ _ _ _ hb'

/-- **The kept members' old sample rows, carried over, have dense-free terms.** -/
theorem switchOldSamples_termsFree {S : Statement} {W : SwitchFrame} {rows : List Row}
    (h : switchOldSamples S W = some rows) : ∀ r ∈ rows, RowTermsFree r := by
  unfold switchOldSamples at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ls, hm, rfl⟩ := h
  intro r hr
  obtain ⟨l, hl, hrl⟩ := List.mem_flatten.1 hr
  refine mapM_inv (fun l : List Row => ∀ r ∈ l, RowTermsFree r) ?_ W.kept ls hm l hl r hrl
  intro k l' hk
  refine mapM_inv RowTermsFree ?_ _ l' hk
  intro sample r' hs
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at hs
  obtain ⟨c, -, rfl⟩ := hs
  exact free_of_terms rfl (free_addKept W k c free_empty)

/-- **The generator rows of a draw have dense-free terms**: the main and kept rows have none, the
mask rows only `switchOnBox` of a `Tensor.product`. -/
theorem switchGenerators_termsFree (W : SwitchFrame) (old : SingleRows) (x : Nat)
    (symbols : Nat → E) : ∀ r ∈ switchGenerators W old x symbols, RowTermsFree r := by
  intro r hr
  unfold switchGenerators at hr
  simp only [List.mem_cons, List.mem_append] at hr
  rcases hr with (rfl | hr) | hr
  · exact free_of_terms rfl
      (free_switchAddRestF _ _ _ _ (free_addForm _ _ free_empty))
  · -- the kept rows
    rw [List.mem_reverse] at hr
    revert r
    refine foldl_inv (fun s : List Row × Nat => ∀ r ∈ s.1, RowTermsFree r) ?_ W.kept ([], 0)
      (by intro r hr; simp at hr)
    intro s k hs
    refine foldl_inv (fun s : List Row × Nat => ∀ r ∈ s.1, RowTermsFree r) ?_ _ s hs
    intro s' b hs' r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact free_of_terms rfl
        (free_switchAddRestF _ _ _ _ (free_addKept W k _ free_empty))
    · exact hs' r hr
  · -- the mask rows
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
    refine free_of_terms rfl (free_switchAddRestF _ _ _ _ ?_)
    split
    · exact free_add _ _ free_empty (switchOnBox_product_denseVars _ _ _ _ _)
    · exact free_switchAddRestF _ _ _ _ free_empty

/-- **Every row of a switch has dense-free terms**: the carried claim, the old sample rows and the
generator rows. -/
theorem switchRows_termsFree {S : Statement} {old : SingleRows} {T : SwitchTarget} {g : Nat}
    {anew : Array Nat} {pos : Positions} {y : Array E} {rows : List Row}
    (h : switchRows S old T g anew pos y = some rows) : ∀ r ∈ rows, RowTermsFree r := by
  unfold switchRows at h
  by_cases hg : (y.size == pos.all.size * old.rows) = true
  · simp only [hg, guard, if_true, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨u, -, W, -, carried, hc, samples, hs, gens, hgs, rfl⟩ := h
    intro r hr
    simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with (rfl | hr) | hr
    · exact switchCarried_termsFree hc
    · exact switchOldSamples_termsFree hs r hr
    · obtain ⟨l, hl, hrl⟩ := List.mem_flatten.1 hr
      refine mapM_inv (fun l : List Row => ∀ r ∈ l, RowTermsFree r) ?_ _ gens hgs l hl r hrl
      intro x l' hx
      simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact switchGenerators_termsFree W old x _
  · intro r _
    simp only [hg, guard, Bool.false_eq_true, if_false] at h
    exact absurd h (by simp [failure])

end FlashVerify.Lane.Enc.TermsFree
