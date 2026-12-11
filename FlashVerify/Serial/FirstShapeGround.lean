import FlashVerify.Serial.FirstShapeKeep
import Johnson.Top.H0.K2Hands.RowsGround

/-!
# The first chain's `ShapeOk`: kept by the ground functions (part 2, all but `addRowP`)

Front 4.4, `FirstRelW` instantiation; design in `docs/lane-notes/firstrelw-inst.md`. Part 1
(`FirstShapeKeep.lean`) has `addRowP`. Here: every other function of
`Johnson/Desc/First/Base/Ground.lean` that changes `d.st` (`elsewhereP` under a premise, below).

How: upstream's `Johnson/Top/H0/K2Hands/RowsGround.lean` already proves, per function, that the
codes and every message's shape and stored sample rows stay (`SameRows`), or stay for the old
messages with no rows on the new ones (`OldRows`, `NoNewRows`), or, for `admitP`, that only message
`o`'s rows change, to the rows handed in. What `StOk` adds is the open rows of the groups; we show
each open-row form of the new state is an open-row form of the old one (`OpenFrom`).

* `stOk_of_sameRows`, `stOk_of_oldRows`: the two transfer lemmas.
* `stOk_newGroupP`, `stOk_joinP`, `stOk_takeMaskP`, `stOk_takeMasksP`, `stOk_closeLedgerP`,
  `stOk_spendAsMaskP`, `stOk_beginRunP`, `stOk_addRowsP`: `SameRows` + `OpenFrom`.
* `stOk_recvP`, `stOk_adoptP`: `OldRows` + `NoNewRows`; groups untouched.
* `stOk_admitP`: **NOT vacuous by itself.** `admitP` stores the rows it is HANDED (its clauses say
  nothing on forms), so the lemma takes a hypothesis on those rows' forms. The caller discharges it:
  `sendP` hands in `formMade` rows, which start from `{ kind := .sample }` (no form); that is owed by
  the block that calls `sendP`, not proved here.

**`elsewhereP`, the 4th writer of stored forms** (register row, owner Front 4.4): it copies ANOTHER
statement's sample rows, forms included, renamed. `stOk_elsewhereP` keeps `StOk` only under a
PREMISE on that other statement's rows (they fit here and are `PlainForm`), on the shape of
`Serial/NoFormsSteps.lean`'s `elsewhereP_keeps` (chains 2/3); `stOk_modifyOracle` is the generic
step. Upstream's `RowsGround.lean` header says "no block of the first chain calls it, by grep";
that is a grep claim, and the per-block proofs must SHOW it (Lead 3, 15 Nov), or discharge the
premise for any block that does call it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes

/-- A message's shape and stored sample rows, if it is there (the pair `SameRows` compares). -/
def pairAt (S : Statement) (j : Nat) : Option (OracleShape × Array Row) :=
  (S.oracles[j]?).map fun x : OnBytes.Oracle => (x.shape, x.sampleRows)

/-- Every open-row main form of `B` is an open-row main form of `A`, at some position. -/
def OpenFrom (A B : Statement) : Prop :=
  ∀ g r m f, stMainAt B (.open g r m) = some f → ∃ g' r' m', stMainAt A (.open g' r' m') = some f

theorem openFrom_of_groups {A B : Statement} (h : B.groups = A.groups) : OpenFrom A B := by
  intro g r m f hf
  exact ⟨g, r, m, by simpa only [stMainAt, h] using hf⟩

theorem isSome_of_pair {A B : Statement} {j : Nat} (hj : pairAt B j = pairAt A j) :
    (B.oracles[j]?).isSome = (A.oracles[j]?).isSome := by
  unfold pairAt at hj
  cases hA : A.oracles[j]? <;> cases hB : B.oracles[j]? <;> simp_all

theorem shape_of_pair {A B : Statement} {j : Nat} (hj : pairAt B j = pairAt A j) :
    (B.oracles[j]?).map (·.shape) = (A.oracles[j]?).map (·.shape) := by
  unfold pairAt at hj
  cases hA : A.oracles[j]? <;> cases hB : B.oracles[j]? <;> simp_all

theorem sample_of_pair {A B : Statement} {j : Nat} (hj : pairAt B j = pairAt A j) (r m : Nat) :
    (B.oracles[j]?).bind (fun x => rowMainAt x.sampleRows r m) =
      (A.oracles[j]?).bind (fun x => rowMainAt x.sampleRows r m) := by
  unfold pairAt at hj
  cases hA : A.oracles[j]? <;> cases hB : B.oracles[j]? <;> simp_all

/-- `MainOk` at a sample row moves to any sample row of a statement that agrees on the form's
oracle (there or not, and its table's bits). -/
theorem mainOk_sample_of {A B : Statement} {f : MainForm}
    (hs : (B.oracles[f.oracle]?).isSome = (A.oracles[f.oracle]?).isSome)
    (ht : B.tableBits f.oracle .main = A.tableBits f.oracle .main) {o r m o' r' m' : Nat}
    (h : MainOk A (.sample o r m) f) : MainOk B (.sample o' r' m') f := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hs]; exact h1, by rw [ht]; exact h2, h3⟩

/-- The same at an open row. -/
theorem mainOk_open_of {A B : Statement} {f : MainForm}
    (hs : (B.oracles[f.oracle]?).isSome = (A.oracles[f.oracle]?).isSome)
    (ht : B.tableBits f.oracle .main = A.tableBits f.oracle .main) {g r m g' r' m' : Nat}
    (h : MainOk A (.open g r m) f) : MainOk B (.open g' r' m') f := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [hs]; exact h1, by rw [ht]; exact h2⟩

/-- **Transfer under `SameRows`**, given that the open-row forms come from the old state. -/
theorem stOk_of_sameRows {A B : Statement} (h : VerifiableInference.Desc.First.K2.SameRows A B)
    (hg : OpenFrom A B) (hA : StOk A) : StOk B := by
  have hs : ∀ j : Nat, (B.oracles[j]?).isSome = (A.oracles[j]?).isSome := fun j => isSome_of_pair (h.2 j)
  have ht : ∀ j : Nat, B.tableBits j .main = A.tableBits j .main := fun j =>
    tableBits_eq_of_shape h.1 (shape_of_pair (h.2 j)) .main
  intro p f hf
  cases p with
  | sample o r m =>
    have hfA : stMainAt A (.sample o r m) = some f := by
      simp only [stMainAt] at hf ⊢
      rw [← sample_of_pair (h.2 o)]
      exact hf
    exact mainOk_sample_of (hs _) (ht _) (hA _ f hfA)
  | «open» g r m =>
    obtain ⟨g', r', m', hf'⟩ := hg g r m f hf
    exact mainOk_open_of (hs _) (ht _) (hA _ f hf')
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

/-- **Transfer under `OldRows` + `NoNewRows`** (new messages, none with a stored row). The form's
oracle is an old one by `MainOk`'s oracle conjunct, so its table's bits stay. -/
theorem stOk_of_oldRows {A B : Statement} (h : VerifiableInference.Desc.First.K2.OldRows A B)
    (hn : VerifiableInference.Desc.First.K2.NoNewRows A.oracles.size B)
    (hg : OpenFrom A B) (hA : StOk A) : StOk B := by
  have hlt : ∀ j : Nat, (A.oracles[j]?).isSome = true → j < A.oracles.size := fun j hj => by
    simpa using hj
  have hs : ∀ j : Nat, j < A.oracles.size → (B.oracles[j]?).isSome = (A.oracles[j]?).isSome :=
    fun j hj => isSome_of_pair (h.2 j hj)
  have ht : ∀ j : Nat, j < A.oracles.size → B.tableBits j .main = A.tableBits j .main := fun j hj =>
    tableBits_eq_of_shape h.1 (shape_of_pair (h.2 j hj)) .main
  intro p f hf
  cases p with
  | sample o r m =>
    have hfA : stMainAt A (.sample o r m) = some f := by
      by_cases ho : o < A.oracles.size
      · simp only [stMainAt] at hf ⊢
        rw [← sample_of_pair (h.2 o ho)]
        exact hf
      · exfalso
        simp only [stMainAt] at hf
        cases hx : B.oracles[o]? with
        | none => rw [hx] at hf; simp at hf
        | some x =>
          rw [hx] at hf
          have h0 : x.sampleRows.size = 0 := hn o x (Nat.le_of_not_lt ho) hx
          simp only [Option.bind_some, rowMainAt] at hf
          rw [Array.getElem?_eq_none (by omega)] at hf
          simp at hf
    have hA' := hA _ f hfA
    have hfo := hlt _ hA'.1
    exact mainOk_sample_of (hs _ hfo) (ht _ hfo) hA'
  | «open» g r m =>
    obtain ⟨g', r', m', hf'⟩ := hg g r m f hf
    have hA' := hA _ f hf'
    have hfo := hlt _ hA'.1
    exact mainOk_open_of (hs _ hfo) (ht _ hfo) hA'
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

/-- Closing ledgers leaves the groups. -/
theorem closeLedgers_groups (l : List Nat) (S : Statement) :
    (OnBytes.Slice.closeLedgers S l).groups = S.groups := by
  unfold OnBytes.Slice.closeLedgers
  induction l generalizing S with
  | nil => rfl
  | cons o l ih =>
    simp only [List.foldl_cons]
    exact ih _

section Ground

open VerifiableInference.Desc.Ground
open VerifiableInference.Desc.First.K2 (newGroupP_rows joinP_rows takeMaskP_rows closeLedgerP_rows
  spendAsMaskP_rows beginRunP_rows recvP_rows adoptP_rows admitP_rows)

variable {L : Type}

theorem stOk_newGroupP {d d' : Desc.Plain.DState L} {code maskCode n : Nat} (hS : StOk d.st)
    (h : newGroupP d code maskCode = some (n, d')) : StOk d'.st := by
  refine stOk_of_sameRows (newGroupP_rows d d' code maskCode n h) ?_ hS
  unfold newGroupP at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro g r m f hf
    simp only [stMainAt, withGroup, Array.getElem?_push] at hf
    by_cases hg : g = d.st.groups.size
    · rw [if_pos hg] at hf
      simp [rowMainAt] at hf
    · rw [if_neg hg] at hf
      exact ⟨g, r, m, hf⟩
  · cases h

theorem stOk_joinP {d d' : Desc.Plain.DState L} {g o : Nat} {kept : Bool} (hS : StOk d.st)
    (h : joinP d g o kept = some d') : StOk d'.st := by
  refine stOk_of_sameRows (joinP_rows d d' g o kept h) ?_ hS
  unfold joinP at h
  split at h
  · cases hG : d.st.groups[g]? with
    | none => simp [hG] at h
    | some G =>
      simp only [hG, Option.map_some, Option.some.injEq] at h
      subst h
      intro g' r m f hf
      simp only [stMainAt, OnBytes.Slice.withMessageInGroup, Array.getElem?_modify] at hf
      refine ⟨g', r, m, ?_⟩
      simp only [stMainAt]
      by_cases hgg : g = g'
      · rw [if_pos hgg] at hf
        cases hG' : d.st.groups[g']? with
        | none => rw [hG'] at hf; simp at hf
        | some G' => rw [hG'] at hf; simpa [rowMainAt] using hf
      · rw [if_neg hgg] at hf
        exact hf
  · cases h

theorem stOk_addRowsFrom {g : Nat} (rows : List Row) :
    ∀ {d d' : Desc.Plain.DState L}, StOk d.st → addRowsFrom g rows d = some d' → StOk d'.st := by
  induction rows with
  | nil =>
    intro d d' hS h
    simp only [addRowsFrom, Option.some.injEq] at h
    subst h
    exact hS
  | cons row l ih =>
    intro d d' hS h
    simp only [addRowsFrom] at h
    cases h1 : addRowP d g row with
    | none => simp [h1] at h
    | some e =>
      simp only [h1, Option.bind_some] at h
      exact ih (stOk_addRowP hS h1) h

theorem stOk_addRowsP {d d' : Desc.Plain.DState L} {g : Nat} {rows : List Row} (hS : StOk d.st)
    (h : addRowsP d g rows = some d') : StOk d'.st := by
  unfold addRowsP at h
  split at h
  · exact stOk_addRowsFrom rows hS h
  · cases h

theorem stOk_takeMaskP {d d' : Desc.Plain.DState L} {o n : Nat} (hS : StOk d.st)
    (h : takeMaskP d o = some (n, d')) : StOk d'.st := by
  refine stOk_of_sameRows (takeMaskP_rows d d' o n h) ?_ hS
  unfold takeMaskP at h
  split at h
  · cases hl : (d.st.oracles[o]?).bind (·.ledger) with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact openFrom_of_groups rfl
  · cases h

theorem stOk_takeMasksInto {o : Nat} (count : Nat) :
    ∀ {d d' : Desc.Plain.DState L} {acc : Array Nat} {r : List Nat}, StOk d.st →
      takeMasksInto o count d acc = some (r, d') → StOk d'.st := by
  induction count with
  | zero =>
    intro d d' acc r hS h
    simp only [takeMasksInto, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hS
  | succ n ih =>
    intro d d' acc r hS h
    simp only [takeMasksInto] at h
    split at h
    · cases h
    · rename_i i e h1
      exact ih (stOk_takeMaskP hS h1) h

theorem stOk_takeMasksP {d d' : Desc.Plain.DState L} {o count : Nat} {r : List Nat}
    (hS : StOk d.st) (h : takeMasksP d o count = some (r, d')) : StOk d'.st :=
  stOk_takeMasksInto count hS h

theorem stOk_closeLedgerP {d d' : Desc.Plain.DState L} {o : Nat} (hS : StOk d.st)
    (h : closeLedgerP d o = some d') : StOk d'.st := by
  refine stOk_of_sameRows (closeLedgerP_rows d d' o h) ?_ hS
  unfold closeLedgerP at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact openFrom_of_groups (closeLedgers_groups [o] d.st)
  · cases h

theorem stOk_spendAsMaskP {d d' : Desc.Plain.DState L} {o : Nat} (hS : StOk d.st)
    (h : spendAsMaskP d o = some d') : StOk d'.st := by
  refine stOk_of_sameRows (spendAsMaskP_rows d d' o h) ?_ hS
  unfold spendAsMaskP at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact openFrom_of_groups rfl
  · cases h

/-- `beginRunP` empties group `g`'s open rows and closes ledgers. -/
theorem stOk_beginRunP {d d' : Desc.Plain.DState L} {g : Nat} {r : RunInput} (hS : StOk d.st)
    (h : beginRunP d g = some (r, d')) : StOk d'.st := by
  refine stOk_of_sameRows (beginRunP_rows d d' g r h) ?_ hS
  unfold beginRunP at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨G, -, -, rfl⟩ := h
    intro g' r' m f hf
    simp only [stMainAt, OnBytes.Slice.begun, Array.getElem?_modify, closeLedgers_groups] at hf
    refine ⟨g', r', m, ?_⟩
    simp only [stMainAt]
    by_cases hgg : g = g'
    · rw [if_pos hgg] at hf
      cases hG' : d.st.groups[g']? with
      | none => rw [hG'] at hf; simp at hf
      | some G' => rw [hG'] at hf; simp [rowMainAt] at hf
    · rw [if_neg hgg] at hf
      exact hf
  · cases h

theorem stOk_recvP {firstTree : Nat} {d d' : Desc.Plain.DState L} {sent : Array OracleNotice}
    {ids : Array Nat} (hS : StOk d.st) (h : recvP firstTree d sent = some (ids, d')) :
    StOk d'.st := by
  obtain ⟨hO, hN⟩ := recvP_rows firstTree d d' sent ids h
  refine stOk_of_oldRows hO hN ?_ hS
  unfold recvP at h
  split at h
  · obtain ⟨lay, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact openFrom_of_groups rfl
  · cases h

theorem stOk_adoptP {d d' : Desc.Plain.DState L} {sent : Array OracleNotice}
    {given : Array (Nat × Fmt.Src)} {ids : Array Nat} (hS : StOk d.st)
    (h : adoptP d sent given = some (ids, d')) : StOk d'.st := by
  obtain ⟨hO, hN⟩ := adoptP_rows d d' sent given ids h
  refine stOk_of_oldRows hO hN ?_ hS
  unfold adoptP at h
  split at h
  · obtain ⟨lay, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact openFrom_of_groups rfl
  · cases h

/-- **`admitP` keeps `StOk` IF the rows handed in owe `MainOk` (sample) at the old state.** The
hypothesis is real: `admitP`'s clauses say nothing on the rows' forms. -/
theorem stOk_admitP {d d' : Desc.Plain.DState L} {o : Nat} {rows : Array Row} (hS : StOk d.st)
    (hrows : ∀ row ∈ rows.toList, ∀ f ∈ row.forms.toList,
      (d.st.oracles[f.oracle]?).isSome = true ∧ f.c.fits (d.st.tableBits f.oracle .main) = true ∧
        OnBytes.Slice.PlainForm f.c)
    (h : admitP d o rows = some d') : StOk d'.st := by
  obtain ⟨hc, hj, x, x', hx, hx', e1, e2⟩ := admitP_rows d d' o rows h
  have hgr : d'.st.groups = d.st.groups := by
    unfold admitP at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, -, places, -, rfl⟩ := h
      rfl
    · cases h
  have hsh : ∀ j : Nat, (d'.st.oracles[j]?).map (·.shape) = (d.st.oracles[j]?).map (·.shape) := by
    intro j
    by_cases hjo : j = o
    · subst hjo
      rw [hx, hx']
      simp [e1]
    · rw [hj j hjo]
  have hs : ∀ j : Nat, (d'.st.oracles[j]?).isSome = (d.st.oracles[j]?).isSome := by
    intro j
    have h := congrArg Option.isSome (hsh j)
    simpa only [Option.isSome_map] using h
  have ht : ∀ j : Nat, d'.st.tableBits j .main = d.st.tableBits j .main := fun j =>
    tableBits_eq_of_shape hc (hsh j) .main
  intro p f hf
  cases p with
  | sample o' r m =>
    by_cases ho : o' = o
    · subst ho
      simp only [stMainAt, hx', Option.bind_some, rowMainAt, e2] at hf
      obtain ⟨row, hrow, hfm⟩ := Option.bind_eq_some_iff.1 hf
      have hr : row ∈ rows.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hrow)
      have hm : f ∈ row.forms.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfm)
      obtain ⟨h1, h2, h3⟩ := hrows row hr f hm
      exact ⟨by rw [hs]; exact h1, by rw [ht]; exact h2, h3⟩
    · have hfA : stMainAt d.st (.sample o' r m) = some f := by
        simp only [stMainAt] at hf ⊢
        rw [hj o' ho] at hf
        exact hf
      exact mainOk_sample_of (hs _) (ht _) (hS _ f hfA)
  | «open» g r m =>
    have hfA : stMainAt d.st (.open g r m) = some f := by
      simpa only [stMainAt, hgr] using hf
    exact mainOk_open_of (hs _) (ht _) (hS _ f hfA)
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

/-- **Changing one message by a shape-keeping `F` keeps `StOk`**, given that the new sample rows'
forms name that message and fit its table (and are `PlainForm`). -/
theorem stOk_modifyOracle {S : Statement} {o : Nat} {F : OnBytes.Oracle → OnBytes.Oracle}
    (hF : ∀ x, (F x).shape = x.shape) (hS : StOk S)
    (hnew : ∀ x, S.oracles[o]? = some x → ∀ r m f, rowMainAt (F x).sampleRows r m = some f →
      f.oracle = o ∧ f.c.fits (S.tableBits o .main) = true ∧ OnBytes.Slice.PlainForm f.c) :
    StOk { S with oracles := S.oracles.modify o F } := by
  have hsh : ∀ j : Nat, ((S.oracles.modify o F)[j]?).map (·.shape) = (S.oracles[j]?).map (·.shape) := by
    intro j
    rw [Array.getElem?_modify]
    split
    · cases S.oracles[j]? with
      | none => rfl
      | some x => simp [hF x]
    · rfl
  have hs : ∀ j : Nat, ((S.oracles.modify o F)[j]?).isSome = (S.oracles[j]?).isSome := by
    intro j
    have h := congrArg Option.isSome (hsh j)
    simpa only [Option.isSome_map] using h
  have ht : ∀ j : Nat, Statement.tableBits { S with oracles := S.oracles.modify o F } j .main =
      S.tableBits j .main := fun j =>
      tableBits_eq_of_shape (S := S) (S' := { S with oracles := S.oracles.modify o F }) rfl (hsh j) .main
  intro p f hf
  cases p with
  | sample o' r m =>
    by_cases ho : o' = o
    · subst ho
      simp only [stMainAt] at hf
      rw [Array.getElem?_modify, if_pos rfl] at hf
      cases hx : S.oracles[o']? with
      | none => rw [hx] at hf; simp at hf
      | some x =>
        rw [hx] at hf
        simp only [Option.map_some, Option.bind_some] at hf
        obtain ⟨hfo, h2, h3⟩ := hnew x hx r m f hf
        refine ⟨?_, ?_, h3⟩
        · show ((S.oracles.modify o' F)[f.oracle]?).isSome = true
          rw [hs, hfo, hx]; rfl
        · rw [ht, hfo]; exact h2
    · have hfA : stMainAt S (.sample o' r m) = some f := by
        simp only [stMainAt] at hf ⊢
        rw [Array.getElem?_modify, if_neg (fun e => ho e.symm)] at hf
        exact hf
      exact mainOk_sample_of (hs _) (ht _) (hS _ f hfA)
  | «open» g r m => exact mainOk_open_of (hs _) (ht _) (hS (.open g r m) f hf)
  | rowsC _ => trivial
  | rowsKept _ _ => trivial
  | finRowC => trivial
  | finRowKept _ => trivial

/-- **`elsewhereP` keeps `StOk` IF the other statement's sample-row forms fit HERE** (at
`d.st.tableBits mine .main`) and are `PlainForm`. Shape of `NoFormsSteps.elsewhereP_keeps` (chains
2/3). The premise is the caller's: a first-chain block that calls `elsewhereP` must discharge it;
whether any does is settled by the per-block proofs (Lead 3, 15 Nov). -/
theorem stOk_elsewhereP {d d' : Desc.Plain.DState L} {mine theirs : Nat} {other : Statement}
    (hS : StOk d.st)
    (hO : ∀ y, other.oracles[theirs]? = some y → ∀ row ∈ y.sampleRows.toList,
      ∀ f ∈ row.forms.toList,
        f.c.fits (d.st.tableBits mine .main) = true ∧ OnBytes.Slice.PlainForm f.c)
    (h : elsewhereP d mine other theirs = some d') : StOk d'.st := by
  unfold elsewhereP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    refine stOk_modifyOracle (S := d.st) (o := mine) (fun _ => rfl) hS fun x _ r m f hf => ?_
    simp only [rowMainAt, Array.getElem?_map] at hf
    obtain ⟨row, hrow, hfm⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨row0, hrow0, rfl⟩ := Option.map_eq_some_iff.1 hrow
    simp only [Row.renamed, Array.getElem?_map] at hfm
    obtain ⟨f0, hf0, rfl⟩ := Option.map_eq_some_iff.1 hfm
    have hr : row0 ∈ y.sampleRows.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hrow0)
    have hm : f0 ∈ row0.forms.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf0)
    obtain ⟨h2, h3⟩ := hO y hy row0 hr f0 hm
    exact ⟨rfl, h2, h3⟩
  · cases h

end Ground

end FlashVerify.Serial.FirstShapeOk
