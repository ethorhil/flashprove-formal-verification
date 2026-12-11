import FlashVerify.Serial.NoFormsC12
import Johnson.Desc.K15.K15
import Johnson.Desc.Third.K14BatchLinearConstraintsSecondPart

/-!
# Chains 2/3 keep `NoForms`: the concrete block steps (4.4, value law r2b; Prox audit)

`docs/lane-notes/prox-chain-forms-audit.md` names the steps of chains 2 and 3 that lay rows: the
K14 row builders (`K14/Text.lean`), Dot/Eval (`OnBytes/Iop/Lin.lean`), the K15 row builders
(`K15/K15.lean`) and K14 part 2's copy of Omega (`Third/K14BatchLinearConstraintsSecondPart.lean`).
Those steps are written over the plain ground's `Option`/`Except` functions on `DState`
(`Ground.lean`: `newGroupP`, `joinP`, `addRowP`, `addRowsP`, `takeMaskP`, `adoptP`, `elsewhereP`),
not over `Blk`; each lemma here is at the level the upstream step is written at.

Every lemma: "the step succeeds and `RowsRun` (`RowsFree ∧ RunEmpty`, `NoFormsC12`) held before ⇒
it holds after". `RowsFree st ↔ StNoForms st` (`stNoForms_iff_rowsFree`).

* **§1 Row builders make no forms**: `recGamma`, `locX`, `fold`, `part`, the split rows; `linEvalRow`,
  `linDotRow`, `linFoldRow`; `eqPhi`.
* **§2 The ground's functions**: `newGroupP`, `joinP`, `addRowP` (of a form-free row), `addRowsFrom`,
  `addRowsP`, `takeMaskP`, `adoptP`, `elsewhereP` (premise: the other statement's sample rows are
  form-free).
* **§3 K14** (`Text.lean`): `linPoint`, `behindU`, `laysRec`, `loc`, `behindOmega`, `joins`,
  `linZeta`, `split`.
* **§4 K15** (`K15.lean`): `point`, `behind`, `laysOne`, `laysRec`, `locOne`, `link`, `phi`.
* **§5 K14 part 2**: `takeOver` (Omega's copy; premise: `SampleFree` of the shared chain's
  statement, which `NoForms₃`'s border conjunct gives), and the block's `decide` on `S₃`:
  `NoForms₃ s ∧ RunEmpty s.st ⇒ RowsRun s'.st`, with `border = none` after.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.NoFormsSteps

open OnBytes
open FlashVerify.Serial.NoFormsC12
open FlashVerify.Serial.ValueLaw (StNoForms)
open VerifiableInference.Desc
open Desc.Plain (DState)

/-! ## 0. Helpers -/

/-- Every row an `Option`-`mapM` makes is a row its function makes. -/
theorem mem_mapM_option {α β : Type} (f : α → Option β) (P : β → Prop)
    (hf : ∀ a b, f a = some b → P b) :
    ∀ (l : List α) (bs : List β), l.mapM f = some bs → ∀ b ∈ bs, P b := by
  intro l
  induction l with
  | nil =>
    intro bs h b hb
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp at hb
  | cons a l ih =>
    intro bs h b hb
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b0, h0, bs', h', rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hf a _ h0
    · exact ih bs' h' b hb

theorem rowFree_of_forms' {r : Row} (h : r.forms = #[]) : RowFree r := rowFree_of_forms h

theorem forms_addLaid (row : Row) (o : Nat) (lay : VectorLay) (l : List Tensor) :
    (addLaid row o lay l).forms = row.forms :=
  foldl_forms l _ (fun r t => forms_add r o .main (lay.onTable t)) row

theorem forms_addAll (u : FoldedRow) (row : Row) (l : List Tensor) :
    (u.addAll row l).forms = row.forms :=
  forms_addLaid row u.oracle u.lay l

/-! ## 1. Row builders make no forms -/

theorem recGamma_forms {s : Params.IndexShape} {seed : SampleSeed} {i : Nat} {w y : Array E}
    {u : FoldedRow} {r : Row} (h : Desc.K14.recGamma s seed i w y u = some r) : r.forms = #[] := by
  unfold Desc.K14.recGamma at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨l, -, sum, -, rfl⟩ := h
  simp only
  rw [foldl_forms _ _ (fun r a => forms_addUnit _ _ _ _ _), forms_addAll]

theorem locX_forms {S : Params.FoldeqShape} {x : Nat} {w : Array E} {column : Array F}
    {u : FoldedRow} {r : Row} (h : Desc.K14.locX S x w column u = some r) : r.forms = #[] := by
  unfold Desc.K14.locX at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨m, -, h⟩ := h
  split at h <;>
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t, -, sum, -, rfl⟩ := h
    simp only [forms_addAll]

theorem fold_forms {S : Params.LinShape} {l : Desc.K14.Lin} {lay : VectorLay} {r : Row}
    (h : Desc.K14.fold S l lay = some r) : r.forms = #[] := by
  unfold Desc.K14.fold at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, a, -, b, -, rfl⟩ := h
  simp only [forms_addAll, forms_addLaid]

theorem part_forms {row : Row} (h : row.forms = #[]) (members : Array Nat) (mine : Bool) :
    (Desc.K14.part row members mine).forms = #[] := by
  simp [Desc.K14.part, h]

theorem linEvalRow_forms {S : Params.LinShape} {claim : LinClaim} {w : Nat} {wLay : VectorLay}
    {r : Row} (h : linEvalRow S claim w wLay = some r) : r.forms = #[] := by
  unfold linEvalRow at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  rw [forms_addLaid]

theorem linFoldRow_forms {S : Params.LinShape} {psi zeta : List E} {u : FoldedRow} {omega : Nat}
    {lay : VectorLay} {r : Row} (h : linFoldRow S psi zeta u omega lay = some r) :
    r.forms = #[] := by
  unfold linFoldRow at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, a, -, b, -, rfl⟩ := h
  simp only [forms_addAll, forms_addLaid]

theorem linDotRow_forms {S : Params.LinShape} {weights : List Tensor} {psi : List E} {omega : Nat}
    {omegaLay : VectorLay} {w : Nat} {wLay : VectorLay} {r : Row}
    (h : linDotRow S weights psi omega omegaLay w wLay = some r) : r.forms = #[] := by
  unfold linDotRow at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, a, -, rfl⟩ := h
  simp only [forms_addLaid]

theorem eqPhi_forms {S : Params.LinkShape} {phi : List E} {o0 o1 : FoldedRow} {r : Row}
    (h : Desc.K15.eqPhi S phi o0 o1 = some r) : r.forms = #[] := by
  unfold Desc.K15.eqPhi at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, a, -, b, -, rfl⟩ := h
  simp only [forms_addAll]

/-! ## 2. The plain ground's functions (`First/Base/Ground.lean`) -/

/-- One group and one oracle changed, rows, `inRun` and sample rows kept. -/
theorem rowsRun_modify {st : Statement} (h : RowsRun st) (g o : Nat) (f : Group → Group)
    (f' : OnBytes.Oracle → OnBytes.Oracle) (hf : ∀ G, (f G).rows = G.rows)
    (hfr : ∀ G, (f G).inRun = G.inRun) (hf' : ∀ x, (f' x).sampleRows = x.sampleRows) :
    RowsRun { st with groups := st.groups.modify g f, oracles := st.oracles.modify o f' } := by
  refine ⟨⟨fun x hx r hr => ?_, fun G hG r hr => ?_⟩, fun G hG hrun => ?_⟩
  · rcases mem_modify hx with hx | ⟨x₀, hx₀, rfl⟩
    · exact h.1.1 x hx r hr
    · rw [hf'] at hr; exact h.1.1 x₀ hx₀ r hr
  · rcases mem_modify hG with hG | ⟨G₀, hG₀, rfl⟩
    · exact h.1.2 G hG r hr
    · rw [hf] at hr; exact h.1.2 G₀ hG₀ r hr
  · rcases mem_modify hG with hG | ⟨G₀, hG₀, rfl⟩
    · exact h.2 G hG hrun
    · rw [hfr] at hrun; rw [hf]; exact h.2 G₀ hG₀ hrun

theorem newGroupP_keeps {L : Type} {d d' : DState L} {code mc n : Nat}
    (h : Ground.newGroupP d code mc = some (n, d')) (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.newGroupP at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rowsFree_pushGroup hP.1 (by simp), ?_⟩
    intro G hG hrun
    rcases Array.mem_push.mp hG with hG | rfl
    · exact hP.2 G hG hrun
    · rfl
  · cases h

theorem joinP_keeps {L : Type} {d d' : DState L} {g o : Nat} {kept : Bool}
    (h : Ground.joinP d g o kept = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.joinP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨G, -, rfl⟩ := h
    exact rowsRun_modify hP g o _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · cases h

/-- `addRowP`'s yes: the group is in no test. -/
theorem addRowP_notRun {L : Type} {d : DState L} {g : Nat} {row : Row}
    (hok : Ground.ok (Ground.rowL d.st g row) = true) :
    ∀ G, d.st.groups[g]? = some G → G.inRun = false := by
  intro G hG
  unfold Ground.ok at hok
  have hm : ("addRow: no test has begun", Ground.has d.st.groups[g]? (!·.inRun)) ∈
      Ground.rowL d.st g row := by
    unfold Ground.rowL; simp
  have h2 := List.all_eq_true.mp hok _ hm
  simpa [Ground.has, hG] using h2

/-- **`addRowP` of a form-free row keeps `RowsRun`.** -/
theorem addRowP_keeps {L : Type} {d d' : DState L} {g : Nat} {row : Row}
    (h : Ground.addRowP d g row = some d') (hrow : row.forms = #[]) (hP : RowsRun d.st) :
    RowsRun d'.st := by
  unfold Ground.addRowP at h
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rowsFree_addRowG hP.1 g (rowFree_of_forms hrow),
      runEmpty_addRowG hP.2 g (addRowP_notRun hok)⟩
  · cases h

theorem addRowsFrom_keeps {L : Type} (g : Nat) : ∀ (rows : List Row) (d d' : DState L),
    Ground.addRowsFrom g rows d = some d' → (∀ r ∈ rows, r.forms = #[]) → RowsRun d.st →
      RowsRun d'.st
  | [], d, d', h, _, hP => by
    simp only [Ground.addRowsFrom, Option.some.injEq] at h; subst h; exact hP
  | row :: l, d, d', h, hr, hP => by
    simp only [Ground.addRowsFrom] at h
    cases h1 : Ground.addRowP d g row with
    | none => simp [h1] at h
    | some e =>
      simp only [h1, Option.bind_some] at h
      exact addRowsFrom_keeps g l e d' h (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
        (addRowP_keeps h1 (hr row (List.mem_cons_self ..)) hP)

/-- **`addRowsP` of form-free rows keeps `RowsRun`.** -/
theorem addRowsP_keeps {L : Type} {d d' : DState L} {g : Nat} {rows : List Row}
    (h : Ground.addRowsP d g rows = some d') (hr : ∀ r ∈ rows, r.forms = #[])
    (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.addRowsP at h
  split at h
  · exact addRowsFrom_keeps g rows d d' h hr hP
  · cases h

theorem takeMaskP_keeps {L : Type} {d d' : DState L} {o n : Nat}
    (h : Ground.takeMaskP d o = some (n, d')) (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.takeMaskP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rowsFree_modifyOracle hP.1 o _ fun _ hx => hx, hP.2⟩
  · cases h

/-- New messages come in with no sample row. -/
theorem rowsRun_stSent {st : Statement} (h : RowsRun st) (sent : Array OracleNotice) :
    RowsRun (OnBytes.Slice.stSent st sent) := by
  refine ⟨⟨fun x hx r hr => ?_, h.1.2⟩, h.2⟩
  rcases Array.mem_append.mp hx with hx | hx
  · exact h.1.1 x hx r hr
  · obtain ⟨n, -, rfl⟩ := Array.mem_map.mp hx
    simp at hr

theorem adoptP_keeps {L : Type} {d d' : DState L} {sent : Array OracleNotice}
    {given : Array (Nat × Fmt.Src)} {ids : Array Nat}
    (h : Ground.adoptP d sent given = some (ids, d')) (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.adoptP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨lay, -, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact rowsRun_stSent hP sent
  · cases h

theorem rowFree_renamed {r : Row} (h : RowFree r) (o : Nat) : RowFree (r.renamed o) := by
  intro f hf
  simp only [Row.renamed, Array.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact h f₀ hf₀

/-- **`elsewhereP` (Omega's sample rows copied) keeps `RowsRun`**, given that the other
statement's sample rows are form-free. -/
theorem elsewhereP_keeps {L : Type} {d d' : DState L} {mine : Nat} {other : Statement}
    {theirs : Nat} (h : Ground.elsewhereP d mine other theirs = some d')
    (hO : SampleFree other) (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Ground.elsewhereP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    refine ⟨rowsFree_modifyOracle hP.1 mine _ fun _ _ r hr => ?_, hP.2⟩
    simp only [Array.mem_map] at hr
    obtain ⟨r₀, hr₀, rfl⟩ := hr
    exact rowFree_renamed (hO y (Array.mem_of_getElem? hy) r₀ hr₀) mine
  · cases h

/-! ## 3. K14 (`Johnson/Desc/K14/Text.lean`) -/

section K14
open Desc.K14

/-- "LIN point": two new groups. -/
theorem k14_linPoint_keeps {p : Desc.Plain.Par} {d d' : St} {rs : List Fmt.RoundView}
    (h : linPoint p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold linPoint at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨-, -, ⟨gU, d1⟩, h1, h⟩ := h
    have hP1 := newGroupP_keeps h1 hP
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨gO, d2⟩, h2, rfl⟩ := h
      exact newGroupP_keeps (d' := d2) h2 hP1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨⟨gO, d2⟩, h2, rfl⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, rfl⟩ := h2
      exact hP1
  · cases h

/-- Behind the sending of o_u: the statement is not touched. -/
theorem k14_behindU_keeps {p : Desc.Plain.Par} {d d' : St} {ids : Array Nat}
    (h : behindU p d ids = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold behindU at h
  split at h <;>
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    exact hP

/-- No round: o_u joins G_u, the rows (rec_gamma) go there. -/
theorem k14_laysRec_keeps {p : Desc.Plain.Par} {d d' : St} {rs : List Fmt.RoundView}
    (h : laysRec p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold laysRec at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, d1, h1, rows, hrows, h2⟩ := h
  exact addRowsP_keeps h2 (mem_mapM_option _ _ (fun _ _ hb => recGamma_forms hb) _ _ hrows)
    (joinP_keeps h1 hP)

/-- "LOC": the rows (loc_x) go to G_u. -/
theorem k14_loc_keeps {p : Desc.Plain.Par} {d d' : St} {rs : List Fmt.RoundView}
    {cs : List (List (Nat × List UInt64))} (h : loc p d rs cs = some d') (hP : RowsRun d.st) :
    RowsRun d'.st := by
  unfold loc at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨rows, hrows, h2⟩ := h
    refine addRowsP_keeps h2 (mem_mapM_option _ _ (fun _ _ hb => ?_) _ _ hrows) hP
    simp only [bind, Option.bind_eq_some_iff] at hb
    obtain ⟨c, -, hb⟩ := hb
    exact locX_forms hb
  · cases h

/-- Behind the sending of o_omega: the statement is not touched. -/
theorem k14_behindOmega_keeps {p : Desc.Plain.Par} {d d' : St} {ids : Array Nat}
    (h : behindOmega p d ids = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold behindOmega at h
  split at h <;>
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    exact hP

/-- No round: o_omega (and o_sp) join. -/
theorem k14_joins_keeps {p : Desc.Plain.Par} {d d' : St} {rs : List Fmt.RoundView}
    (h : joins p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold joins at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, d1, h1, h⟩ := h
  have hP1 := joinP_keeps h1 hP
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨d2, h2, h3⟩ := h
    exact joinP_keeps h3 (joinP_keeps h2 hP1)
  · simp only [Option.some.injEq] at h; subst h; exact hP1

/-- "LIN zeta": the statement is not touched. -/
theorem k14_linZeta_keeps {d d' : St} {rs : List Fmt.RoundView}
    (h : linZeta d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold linZeta at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hP
  · cases h

/-- "SPLIT": (fold) whole on G_u, or its two parts with the mask entry kappa. -/
theorem k14_split_keeps {p : Desc.Plain.Par} {d d' : St} {rs : List Fmt.RoundView}
    (h : split p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold split at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨row, hrow, h⟩ := h
  have hf := fold_forms hrow
  split at h
  · exact addRowP_keeps h hf hP
  · split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨mu, -, G, -, -, -, ⟨kappa, d1⟩, h1, d2, h2, h3⟩ := h
      exact addRowP_keeps h3 (part_forms hf _ _) (addRowP_keeps h2 (part_forms hf _ _)
        (takeMaskP_keeps h1 hP))
    · simp at h
  · cases h

end K14

/-! ## 4. K15 (`Johnson/Desc/K15/K15.lean`) -/

section K15
open Desc.K15

/-- "LINK point": the group G is opened. -/
theorem k15_point_keeps {p : Par15} {d d' : St} {rs : List Fmt.RoundView}
    (h : point p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold point at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨g, d1⟩, h1, rfl⟩ := h
    exact newGroupP_keeps (d' := d1) h1 hP
  · cases h

/-- Behind the sending of o_0, o_1: the statement is not touched. -/
theorem k15_behind_keeps {p : Par15} {d d' : St} {ids : Array Nat}
    (h : behind p d ids = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold behind at h
  split at h <;>
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨-, -, -, -, -, -, rfl⟩ := h
    exact hP

/-- One table's share: its fold joins G, the rows (rec_gamma) go there. -/
theorem k15_laysOne_keeps {p : Par15} {d d' : St} {key : TableKey} {o : FoldedRow}
    (h : laysOne p d key o = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold laysOne at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨d1, h1, rows, hrows, h2⟩ := h
  exact addRowsP_keeps h2 (mem_mapM_option _ _ (fun _ _ hb => recGamma_forms hb) _ _ hrows)
    (joinP_keeps h1 hP)

/-- No round: both tables' shares. -/
theorem k15_laysRec_keeps {p : Par15} {d d' : St} {rs : List Fmt.RoundView}
    (h : laysRec p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold laysRec at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, d1, h1, h2⟩ := h
  exact k15_laysOne_keeps h2 (k15_laysOne_keeps h1 hP)

/-- One table's share of "LINK": the rows (loc_x) go to G. -/
theorem k15_locOne_keeps {p : Par15} {d d' : St} {further : Bool} {draws : List Nat}
    {cols : List (Nat × List UInt64)} {o : FoldedRow}
    (h : locOne p d further draws cols o = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold locOne at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨rows, hrows, h2⟩ := h
  refine addRowsP_keeps h2 (mem_mapM_option _ _ (fun _ _ hb => ?_) _ _ hrows) hP
  simp only [Option.bind_eq_some_iff] at hb
  obtain ⟨c, -, hb⟩ := hb
  exact locX_forms hb

/-- "LINK": both tables' (loc_x) rows. -/
theorem k15_link_keeps {p : Par15} {d d' : St} {rs : List Fmt.RoundView}
    {cs : List (List (Nat × List UInt64))} (h : link p d rs cs = some d') (hP : RowsRun d.st) :
    RowsRun d'.st := by
  unfold link at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨d1, h1, h2⟩ := h
    exact k15_locOne_keeps h2 (k15_locOne_keeps h1 hP)
  · cases h

/-- "LINK phi": the row (eq_phi) goes to G. -/
theorem k15_phi_keeps {p : Par15} {d d' : St} {rs : List Fmt.RoundView}
    (h : phi p d rs = some d') (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold phi at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨row, hrow, h2⟩ := h
    exact addRowP_keeps h2 (eqPhi_forms hrow) hP
  · cases h

end K15

/-! ## 5. K14, second part (`Third/K14BatchLinearConstraintsSecondPart.lean`) -/

theorem except_bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem named_ok {α : Type} {n : String} {x : Option α} {a : α} (h : named n x = .ok a) :
    x = some a := by
  cases x with
  | none => simp [named] at h
  | some y => simp only [named, Except.ok.injEq] at h; rw [h]

/-- **Omega is taken over** (`adoptP`, `elsewhereP`, `joinP`): `RowsRun` is kept, given that the
shared chain's statement has form-free sample rows (Omega's are copied from there). -/
theorem takeOver_keeps {S : Params.LinShape} {own : Nat} {o : Third.SharedOut} {d : DState Third.Loc₃}
    {mine : Nat} {d' : DState Third.Loc₃} (h : Third.takeOver S own o d = .ok (mine, d'))
    (hO : SampleFree o.st) (hP : RowsRun d.st) : RowsRun d'.st := by
  unfold Third.takeOver at h
  obtain ⟨q, -, h⟩ := except_bind_ok h
  obtain ⟨t, -, h⟩ := except_bind_ok h
  obtain ⟨-, -, h⟩ := except_bind_ok h
  obtain ⟨y, -, h⟩ := except_bind_ok h
  obtain ⟨-, -, h⟩ := except_bind_ok h
  obtain ⟨⟨ids, da⟩, ha, h⟩ := except_bind_ok h
  obtain ⟨m, -, h⟩ := except_bind_ok h
  obtain ⟨d1, h1, h⟩ := except_bind_ok h
  obtain ⟨d2, h2, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact joinP_keeps (named_ok h2) (elsewhereP_keeps (named_ok h1) hO (adoptP_keeps (named_ok ha) hP))

/-- **K14's second part keeps `RowsRun`** and drops the border: from `NoForms₃ s` (the statement
and the shared chain's statement) and `RunEmpty s.st`. -/
theorem k14Second_keeps {Cl : Type} {p : Third.P₁₄} {s s' : Third.S₃} {rs : List Fmt.RoundView}
    {gs : List (List (Nat × List UInt64))}
    (h : (Third.batchLinearConstraintsSecondPart (Cl := Cl) p).decide s rs gs = .ok s')
    (hN : NoForms₃ s) (hR : RunEmpty s.st) : RowsRun s'.st ∧ s'.loc.border = none := by
  simp only [Third.batchLinearConstraintsSecondPart] at h
  obtain ⟨x, hx, h⟩ := except_bind_ok h
  obtain ⟨-, -, h⟩ := except_bind_ok h
  obtain ⟨-, -, h⟩ := except_bind_ok h
  obtain ⟨⟨om, da⟩, ha, h⟩ := except_bind_ok h
  obtain ⟨dot, hdot, h⟩ := except_bind_ok h
  obtain ⟨b, hb, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hO : SampleFree x.shared.st := (rowsFree_of_stNoForms (hN.2 x (named_ok hx))).1
  have hA := takeOver_keeps ha hO ⟨rowsFree_of_stNoForms hN.1, hR⟩
  exact ⟨addRowP_keeps (named_ok hb) (linDotRow_forms (named_ok hdot)) hA, rfl⟩

/-- The same, read as `NoForms₃` after the block. -/
theorem k14Second_noForms₃ {Cl : Type} {p : Third.P₁₄} {s s' : Third.S₃}
    {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
    (h : (Third.batchLinearConstraintsSecondPart (Cl := Cl) p).decide s rs gs = .ok s')
    (hN : NoForms₃ s) (hR : RunEmpty s.st) : NoForms₃ s' ∧ RunEmpty s'.st := by
  obtain ⟨hK, hb⟩ := k14Second_keeps h hN hR
  exact ⟨(noForms₃_of_border_none hb).2 (stNoForms_of_rowsFree hK.1), hK.2⟩

end FlashVerify.Serial.NoFormsSteps
