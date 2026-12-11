import FlashVerify.Serial.ValueLaw
import Johnson.Desc.Third.Border
import Johnson.Desc.K13.FirstEnd
import Johnson.Desc.K1.Own

/-!
# `NoForms` at the c12 cut, and chains 2/3 keep it (4.4, value law r2b; Prox audit lane/prox 562f2b2)

`docs/lane-notes/prox-chain-forms-audit.md`: at every block boundary of chains 2 and 3 the
statements hold no forms. Here, with "no forms" in the sense of `Erase.lean`'s positions
(`stFormAt` on paths 1–2, `ValueLaw.StNoForms`):

* **Rows view.** `RowFree r` (every form of `r` has `c = {}`), `RowsFree st` (every sample row and
  every open row is `RowFree`); `stNoForms_iff_rowsFree : StNoForms st ↔ RowsFree st`.
* **c12.** `noForms_firstOfS`: `firstOfS s = some f → lawEnd.NoForms f` from
  (a) `untestedButOwnL s` holds (chain 1's end block asks it: `First.endAsks`),
  (b) `G.inRun → G.rows = #[]` (`RunEmpty`, a `PosInv₁` conjunct),
  (b) the own group's rows are form-free (`OwnFree`; K13 makes it holding the row (Eval) alone,
      whose make has no form: `RowsBehindWForms.eval_forms`),
  (b) sample rows are form-free (`SampleFree`; `sampleRow_forms` here: the builder makes none).
* **Steps.** `rowsFree_of_sub` (every row after is a row before, a row of a second form-free
  statement, or form-free: covers Omega's rows copied from `border.shared.st`), and the step
  shapes the audit names: `beginRun`'s group update (`rowsFree_beginRunG`, `beginRun_rowsFree` on
  the `Blk` itself), `closeLedger`, `addRow` of a form-free row, a new group / oracle, sample rows
  laid; the builders `Row.add`/`addUnit`/`addRun` keep `forms`, `sampleRow_forms`.
* **S₃.** `NoForms₃` counts `.loc.border?.shared.st` too (paths 3–4 of S₃).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.NoFormsC12

open OnBytes
open FlashVerify.Serial.ValueLaw (StNoForms NoFormsLaw)
open VerifiableInference.Desc

/-! ## 1. Rows view of `StNoForms` -/

/-- A row holds no form: every form's coefficients are empty. -/
def RowFree (r : Row) : Prop := ∀ f ∈ r.forms, f.c = {}

/-- Every sample row and every open row of the statement is form-free. -/
def RowsFree (st : Statement) : Prop :=
  (∀ x ∈ st.oracles, ∀ r ∈ x.sampleRows, RowFree r) ∧ (∀ G ∈ st.groups, ∀ r ∈ G.rows, RowFree r)

theorem rowFree_of_forms {r : Row} (h : r.forms = #[]) : RowFree r := by
  intro f hf; simp [h] at hf

theorem rowFormAt_eq_none_or {rs : Array Row} (h : ∀ r ∈ rs, RowFree r) (r m : Nat) (c : Form)
    (hc : FlashVerify.Serial.rowFormAt rs r m = some c) : c = {} := by
  unfold FlashVerify.Serial.rowFormAt at hc
  simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hc
  obtain ⟨f, ⟨x, hx, hf⟩, rfl⟩ := hc
  exact h x (Array.mem_of_getElem? hx) f (Array.mem_of_getElem? hf)

theorem stNoForms_of_rowsFree {st : Statement} (h : RowsFree st) : StNoForms st := by
  intro p c hc
  cases p with
  | sample o r m =>
    simp only [FlashVerify.Serial.stFormAt, Option.bind_eq_some_iff] at hc
    obtain ⟨x, hx, hc⟩ := hc
    exact rowFormAt_eq_none_or (h.1 x (Array.mem_of_getElem? hx)) r m c hc
  | «open» g r m =>
    simp only [FlashVerify.Serial.stFormAt, Option.bind_eq_some_iff] at hc
    obtain ⟨x, hx, hc⟩ := hc
    exact rowFormAt_eq_none_or (h.2 x (Array.mem_of_getElem? hx)) r m c hc
  | _ => simp [FlashVerify.Serial.stFormAt] at hc

theorem rowsFree_of_stNoForms {st : Statement} (h : StNoForms st) : RowsFree st := by
  constructor
  · intro x hx r hr f hf
    obtain ⟨o, ho⟩ := Array.getElem?_of_mem hx
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem hr
    obtain ⟨m, hm⟩ := Array.getElem?_of_mem hf
    exact h (.sample o i m) f.c (by
      simp [FlashVerify.Serial.stFormAt, FlashVerify.Serial.rowFormAt, ho, hi, hm])
  · intro x hx r hr f hf
    obtain ⟨o, ho⟩ := Array.getElem?_of_mem hx
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem hr
    obtain ⟨m, hm⟩ := Array.getElem?_of_mem hf
    exact h (.open o i m) f.c (by
      simp [FlashVerify.Serial.stFormAt, FlashVerify.Serial.rowFormAt, ho, hi, hm])

theorem stNoForms_iff_rowsFree (st : Statement) : StNoForms st ↔ RowsFree st :=
  ⟨rowsFree_of_stNoForms, stNoForms_of_rowsFree⟩

/-! ## 2. The c12 cut -/

/-- (b) `PosInv₁` conjunct: a group whose test has begun holds no open row. -/
def RunEmpty (st : Statement) : Prop := ∀ G ∈ st.groups, G.inRun = true → G.rows = #[]

/-- (b) Every sample row is form-free. -/
def SampleFree (st : Statement) : Prop := ∀ x ∈ st.oracles, ∀ r ∈ x.sampleRows, RowFree r

/-- (b) The own group's rows are form-free (it holds the row (Eval) alone). -/
def OwnFree (st : Statement) (own : Nat) : Prop :=
  ∀ G, st.groups[own]? = some G → ∀ r ∈ G.rows, RowFree r

/-- Chain 1's end statement holds no forms: groups but the own one are begun (clause 3 of
`untestedButOwnL`), so empty; the own group's rows and the sample rows are form-free. -/
theorem rowsFree_c12 (s : First.S) {e : _} (he : s.firstEnd? = some e)
    (hU : ∀ c ∈ First.untestedButOwnL s, c.2 = true) (hRun : RunEmpty s.st)
    (hOwn : OwnFree s.st e.lin.own) (hSample : SampleFree s.st) : RowsFree s.st := by
  refine ⟨hSample, ?_⟩
  have h3 : ((List.range s.st.groups.size).all fun g =>
      (some e.lin.own == some g) || (s.st.groups[g]?).any (·.inRun)) = true := by
    have := hU _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simpa [First.untestedButOwnL, he] using this
  intro G hG r hr
  obtain ⟨g, hg⟩ := Array.getElem?_of_mem hG
  have hlt : g < s.st.groups.size := by
    rcases Nat.lt_or_ge g s.st.groups.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hg
  rw [List.all_eq_true] at h3
  have hg3 := h3 g (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq, Option.some.injEq, hg, Option.any_some] at hg3
  rcases hg3 with h | h
  · subst h; exact hOwn G hg r hr
  · simp [hRun G hG h] at hr

/-- The law of `FirstEnd₃` (chain 3's start input): its statement. -/
def lawEnd : NoFormsLaw Third.FirstEnd₃ := ⟨(·.st)⟩

/-- **`NoForms (firstOfS s)` at c12.** -/
theorem noForms_firstOfS (s : First.S) {e : _} (he : s.firstEnd? = some e)
    (hU : ∀ c ∈ First.untestedButOwnL s, c.2 = true) (hRun : RunEmpty s.st)
    (hOwn : OwnFree s.st e.lin.own) (hSample : SampleFree s.st) :
    ∀ f, Third.firstOfS s = some f → lawEnd.NoForms f := by
  intro f hf
  simp only [Third.firstOfS, he, Option.map_some, Option.some.injEq] at hf
  subst hf
  exact stNoForms_of_rowsFree (rowsFree_c12 s he hU hRun hOwn hSample)

/-! ## 3. Steps keep `RowsFree` -/

/-- A row of the statement: a sample row or an open row. -/
def RowIn (st : Statement) (r : Row) : Prop :=
  (∃ x ∈ st.oracles, r ∈ x.sampleRows) ∨ (∃ G ∈ st.groups, r ∈ G.rows)

theorem rowsFree_iff_rowIn (st : Statement) : RowsFree st ↔ ∀ r, RowIn st r → RowFree r := by
  constructor
  · rintro ⟨h1, h2⟩ r (⟨x, hx, hr⟩ | ⟨G, hG, hr⟩)
    · exact h1 x hx r hr
    · exact h2 G hG r hr
  · intro h
    exact ⟨fun x hx r hr => h r (.inl ⟨x, hx, hr⟩), fun G hG r hr => h r (.inr ⟨G, hG, hr⟩)⟩

/-- **The general step law**: every row after is a row before, a row of a second form-free
statement (Omega's rows from `border.shared.st`), or form-free. -/
theorem rowsFree_of_sub {st st₂ st' : Statement} (h : RowsFree st) (h₂ : RowsFree st₂)
    (hsub : ∀ r, RowIn st' r → RowIn st r ∨ RowIn st₂ r ∨ RowFree r) : RowsFree st' := by
  rw [rowsFree_iff_rowIn] at h h₂ ⊢
  intro r hr
  rcases hsub r hr with h' | h' | h'
  · exact h r h'
  · exact h₂ r h'
  · exact h'

theorem mem_modify {α : Type} {xs : Array α} {i : Nat} {f : α → α} {y : α}
    (hy : y ∈ xs.modify i f) : y ∈ xs ∨ ∃ x ∈ xs, y = f x := by
  obtain ⟨j, hj⟩ := Array.getElem?_of_mem hy
  rw [Array.getElem?_modify] at hj
  by_cases hij : i = j
  · subst hij
    simp only [if_true, Option.map_eq_some_iff] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    exact .inr ⟨x, Array.mem_of_getElem? hx, rfl⟩
  · simp only [hij, if_false] at hj
    exact .inl (Array.mem_of_getElem? hj)

/-- Changing one group by a map that keeps its rows form-free. -/
theorem rowsFree_modifyGroup {st : Statement} (h : RowsFree st) (g : Nat) (f : Group → Group)
    (hf : ∀ G, (∀ r ∈ G.rows, RowFree r) → ∀ r ∈ (f G).rows, RowFree r) :
    RowsFree { st with groups := st.groups.modify g f } := by
  refine ⟨h.1, fun G hG r hr => ?_⟩
  rcases mem_modify hG with hG | ⟨G₀, hG₀, rfl⟩
  · exact h.2 G hG r hr
  · exact hf G₀ (h.2 G₀ hG₀) r hr

/-- Changing one oracle by a map that keeps its sample rows form-free. -/
theorem rowsFree_modifyOracle {st : Statement} (h : RowsFree st) (o : Nat) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (∀ r ∈ x.sampleRows, RowFree r) → ∀ r ∈ (f x).sampleRows, RowFree r) :
    RowsFree { st with oracles := st.oracles.modify o f } := by
  refine ⟨fun x hx r hr => ?_, h.2⟩
  rcases mem_modify hx with hx | ⟨x₀, hx₀, rfl⟩
  · exact h.1 x hx r hr
  · exact hf x₀ (h.1 x₀ hx₀) r hr

/-- `beginRun`'s group update (`Ground.lean:1384`): rows cleared. -/
theorem rowsFree_beginRunG {st : Statement} (h : RowsFree st) (g : Nat) :
    RowsFree { st with groups := st.groups.modify g fun G => { G with inRun := true, rows := #[] } } :=
  rowsFree_modifyGroup h g _ fun _ _ r hr => by simp at hr

/-- `beginRun`'s update keeps `RunEmpty` (the `PosInv₁` conjunct). -/
theorem runEmpty_beginRunG {st : Statement} (h : RunEmpty st) (g : Nat) :
    RunEmpty { st with groups := st.groups.modify g fun G => { G with inRun := true, rows := #[] } } := by
  intro G hG hrun
  rcases mem_modify (xs := st.groups) (i := g)
    (f := fun G => { G with inRun := true, rows := #[] }) hG with hG | ⟨G₀, _, rfl⟩
  · exact h G hG hrun
  · rfl

/-- `closeLedger`'s oracle update. -/
theorem rowsFree_closeLedgerO {st : Statement} (h : RowsFree st) (o : Nat) :
    RowsFree { st with oracles := st.oracles.modify o fun x =>
      { x with ledger := x.ledger.map fun l => { l with closed := true } } } :=
  rowsFree_modifyOracle h o _ fun _ hx => hx

/-- `addRow` (`First/Base/Ground.lean:193`) of a form-free row. -/
theorem rowsFree_addRowG {st : Statement} (h : RowsFree st) (g : Nat) {row : Row}
    (hrow : RowFree row) :
    RowsFree { st with groups := st.groups.modify g fun G => { G with rows := G.rows.push row } } :=
  rowsFree_modifyGroup h g _ fun G hG r hr => by
    rcases Array.mem_push.mp hr with hr | rfl
    · exact hG r hr
    · exact hrow

/-- `addRow` refuses on a begun group, so it keeps `RunEmpty`. -/
theorem runEmpty_addRowG {st : Statement} (h : RunEmpty st) (g : Nat) {row : Row}
    (hnot : ∀ G, st.groups[g]? = some G → G.inRun = false) :
    RunEmpty { st with groups := st.groups.modify g fun G => { G with rows := G.rows.push row } } := by
  intro G hG hrun
  obtain ⟨j, hj⟩ := Array.getElem?_of_mem hG
  rw [Array.getElem?_modify] at hj
  by_cases hgj : g = j
  · subst hgj
    simp only [if_true, Option.map_eq_some_iff] at hj
    obtain ⟨G₀, hG₀, rfl⟩ := hj
    simp [hnot G₀ hG₀] at hrun
  · simp only [hgj, if_false] at hj
    exact h G (Array.mem_of_getElem? hj) hrun

/-- A new group whose rows are form-free. -/
theorem rowsFree_pushGroup {st : Statement} (h : RowsFree st) {G : Group}
    (hG : ∀ r ∈ G.rows, RowFree r) : RowsFree { st with groups := st.groups.push G } := by
  refine ⟨h.1, fun G' hG' r hr => ?_⟩
  rcases Array.mem_push.mp hG' with hG' | rfl
  · exact h.2 G' hG' r hr
  · exact hG r hr

/-- A new oracle whose sample rows are form-free. -/
theorem rowsFree_pushOracle {st : Statement} (h : RowsFree st) {x : OnBytes.Oracle}
    (hx : ∀ r ∈ x.sampleRows, RowFree r) : RowsFree { st with oracles := st.oracles.push x } := by
  refine ⟨fun x' hx' r hr => ?_, h.2⟩
  rcases Array.mem_push.mp hx' with hx' | rfl
  · exact h.1 x' hx' r hr
  · exact hx r hr

/-- Sample rows laid on an oracle (all form-free). -/
theorem rowsFree_setSample {st : Statement} (h : RowsFree st) (o : Nat) {rs : Array Row}
    (hrs : ∀ r ∈ rs, RowFree r) :
    RowsFree { st with oracles := st.oracles.modify o fun x => { x with sampleRows := rs } } :=
  rowsFree_modifyOracle h o _ fun _ _ => hrs

/-! ## 4. `beginRun` on the `Blk` -/

/-- A `Blk` action keeps a statement property on every successful run. -/
def Keeps (P : Statement → Prop) {α : Type} (m : Blk α) : Prop :=
  ∀ (c c' : Ctx) (a : α), m c = .ok (a, c') → P c.st → P c'.st

theorem keeps_pure (P : Statement → Prop) {α : Type} (a : α) : Keeps P (pure a : Blk α) := by
  intro c c' b h hP
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]; exact hP

theorem keeps_bind (P : Statement → Prop) {α β : Type} {m : Blk α} {f : α → Blk β}
    (hm : Keeps P m) (hf : ∀ a, Keeps P (f a)) : Keeps P (m >>= f) := by
  intro c c' b h hP
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i x hx
    exact hf x.1 x.2 c' b h (hm c x.2 x.1 hx hP)

theorem keeps_seq (P : Statement → Prop) {α β : Type} {m : Blk α} {k : Blk β}
    (hm : Keeps P m) (hk : Keeps P k) : Keeps P (m >>= fun _ => k) :=
  keeps_bind P hm fun _ => hk

theorem keeps_must (P : Statement → Prop) (b : Bool) (n : String) : Keeps P (Blk.must b n) := by
  intro c c' a h hP
  unfold Blk.must at h
  split at h
  · cases h; exact hP
  · cases h

theorem keeps_get (P : Statement → Prop) {α : Type} (x : Option α) (n : String) :
    Keeps P (Blk.get x n) := by
  intro c c' a h hP
  unfold Blk.get at h
  split at h
  · cases h; exact hP
  · cases h

theorem keeps_statement (P : Statement → Prop) : Keeps P Blk.statement := by
  intro c c' a h hP
  cases h; exact hP

theorem keeps_onGroup (P : Statement → Prop) (g : Nat) (f : Group → Group)
    (hf : ∀ st : Statement, P st → P { st with groups := st.groups.modify g f }) :
    Keeps P (Blk.onGroup g f) := by
  intro c c' a h hP
  unfold Blk.onGroup at h
  split at h
  · cases h; exact hf _ hP
  · cases h

theorem keeps_onOracle (P : Statement → Prop) (o : Nat) (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ st : Statement, P st → P { st with oracles := st.oracles.modify o f }) :
    Keeps P (Blk.onOracle o f) := by
  intro c c' a h hP
  unfold Blk.onOracle at h
  split at h
  · cases h; exact hf _ hP
  · cases h

theorem keeps_foldlM_list (P : Statement → Prop) {α : Type} (l : List α) (f : α → Blk Unit)
    (hf : ∀ a, Keeps P (f a)) (u : PUnit) : Keeps P (l.foldlM (fun _ => f) u) := by
  induction l generalizing u with
  | nil => exact keeps_pure P u
  | cons a l ih =>
    rw [List.foldlM_cons]
    exact keeps_bind P (hf a) fun b => ih b

theorem keeps_forM (P : Statement → Prop) {α : Type} (xs : Array α) (f : α → Blk Unit)
    (hf : ∀ a, Keeps P (f a)) : Keeps P (xs.forM f) := by
  show Keeps P (xs.foldlM (fun _ => f) ⟨⟩)
  rw [← Array.foldlM_toList]
  exact keeps_foldlM_list P xs.toList f hf _

/-- `RowsFree ∧ RunEmpty`, the pair a chain-2/3 step keeps. -/
def RowsRun (st : Statement) : Prop := RowsFree st ∧ RunEmpty st

theorem keeps_closeLedger (o : Nat) : Keeps RowsRun (Blk.closeLedger o) :=
  keeps_onOracle _ o _ fun _ h => ⟨rowsFree_closeLedgerO h.1 o, h.2⟩

/-- **`beginRun` (`Ground.lean:1376-1386`) keeps `RowsFree` and `RunEmpty`.** -/
theorem beginRun_keeps (g : Nat) : Keeps RowsRun (Blk.beginRun g) := by
  unfold Blk.beginRun Blk.group Blk.layout
  refine keeps_bind _ (keeps_bind _ (keeps_statement _) fun _ => keeps_get _ _ _) fun G => ?_
  refine keeps_seq _ (keeps_must _ _ _) ?_
  refine keeps_bind _ (keeps_bind _ (keeps_statement _) fun _ => keeps_get _ _ _) fun _ => ?_
  refine keeps_bind _ (keeps_statement _) fun _ => ?_
  refine keeps_seq _ (keeps_forM _ _ _ fun o => keeps_closeLedger o) ?_
  refine keeps_seq _ (keeps_onGroup _ g _ fun st h => ⟨rowsFree_beginRunG h.1 g,
    runEmpty_beginRunG h.2 g⟩) ?_
  exact keeps_pure _ _

/-! ## 5. Row builders make no forms -/

theorem forms_add (r : Row) (o : Nat) (part : Part) (v : Tensor) : (r.add o part v).forms = r.forms :=
  rfl

theorem forms_addUnit (r : Row) (o : Nat) (part : Part) (i : Nat) (x : E) :
    (r.addUnit o part i x).forms = r.forms := rfl

theorem forms_addRun (r : Row) (o : Nat) (part : Part) (first step : Nat) (cs : Coeffs) :
    (r.addRun o part first step cs).forms = r.forms := rfl

theorem foldl_forms {α : Type} (l : List α) (f : Row → α → Row)
    (hf : ∀ r a, (f r a).forms = r.forms) (r : Row) : (l.foldl f r).forms = r.forms := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [ih, hf]

/-- **Sample rows make no forms** (`K1/Own.lean:84-95`). -/
theorem sampleRow_forms (m : K1.Msg) (o : Nat) (z : List E) (β : E) (i : Nat) (y : E) :
    (K1.sampleRow m o z β i y).forms = #[] := by
  unfold K1.sampleRow
  simp only
  split <;> split <;> simp [forms_add, foldl_forms _ _ (fun r a => forms_addUnit _ _ _ _ _)]

/-! ## 6. S₃: paths 1–4 -/

/-- S₃'s statement and, while the border is there, the shared chain's statement hold no forms. -/
def NoForms₃ (s : Third.S₃) : Prop :=
  StNoForms s.st ∧ ∀ b, s.loc.border = some b → StNoForms b.shared.st

/-- Once the first step has run (`border := none`), `NoForms₃` is the statement's. -/
theorem noForms₃_of_border_none {s : Third.S₃} (hb : s.loc.border = none) :
    NoForms₃ s ↔ StNoForms s.st := by
  simp [NoForms₃, hb]

end FlashVerify.Serial.NoFormsC12
