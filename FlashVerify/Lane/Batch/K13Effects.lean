import FlashVerify.Lane.Batch.K13Recipes

/-!
# K13 statement effects: checked clauses and exact update recipes

The circuit checks every clause of a Ground operation, rather than one flag for
the whole operation. `TestsRep` is the reader duty: the cells must be the clauses
of the same decoded statement. It is deliberately explicit; this file does not
provide the statement reader table. Updates below are upstream's constructors,
not independent output witnesses. Mask allocation is chained for any count,
including its padded-row search `Blk.nextRealRow`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13Effects

open FlashVerify.E3 (P)
open VerifiableInference.Desc
open FlashVerify.Lane.Batch.K13Front (flag flag_one)

abbrev Tests (n : Nat) := fun F => Vector F n

theorem tests_size (n : Nat) : ProvableType.size (Tests n) = n := rfl

def testsMain (n : Nat) (x : Var (Tests n) (F P)) : Circuit (F P) Unit := do
  .forEach x fun b => assertZero (b - 1)

instance testsElaborated (n : Nat) :
    ElaboratedCircuit (F P) (Tests n) unit (testsMain n) := by
  elaborate_circuit

def TestsSpec {n : Nat} (x : Tests n (F P)) : Prop := ∀ j : Fin n, x[j] = 1

theorem tests_soundness (n : Nat) :
    GeneralFormalCircuit.Soundness (Input := Tests n) (Output := unit) (F P)
      (testsMain n) (fun _ _ => True) (fun x _ _ => TestsSpec x) := by
  circuit_proof_start [testsMain]
  intro j
  have h := sub_eq_zero.mp (h_holds j)
  rw [← h_input]
  simpa only [Fin.getElem_fin, Vector.getElem_map] using h

theorem tests_completeness (n : Nat) :
    GeneralFormalCircuit.Completeness (Input := Tests n) (Output := unit) (F P)
      (testsMain n) (fun x _ _ => TestsSpec x) (fun x _ _ => TestsSpec x) := by
  circuit_proof_start [testsMain]
  refine ⟨?_, h_assumptions⟩
  intro j
  have h := h_assumptions j
  rw [← h_input] at h
  simpa only [Fin.getElem_fin, Vector.getElem_map] using sub_eq_zero.mpr h

def testsCircuit (n : Nat) : GeneralFormalCircuit (F P) (Tests n) unit where
  main := testsMain n
  elaborated := testsElaborated n
  Spec x _ _ := TestsSpec x
  ProverAssumptions x _ _ := TestsSpec x
  ProverSpec x _ _ := TestsSpec x
  soundness := tests_soundness n
  completeness := tests_completeness n

/-- All clause cells are bound individually to the decoded statement. -/
def TestsRep {n : Nat} (x : Tests n (F P)) (cs : Ground.Clauses) : Prop :=
  x.toList = cs.map (fun c => flag c.2)

def testsCells (cs : Ground.Clauses) : Tests cs.length (F P) :=
  Vector.ofFn fun j => flag cs[j].2

theorem testsCells_rep (cs : Ground.Clauses) : TestsRep (testsCells cs) cs := by
  apply List.ext_getElem
  · simp only [testsCells, Vector.length_toList, List.length_map]
  · intro i hi hi'
    simp only [testsCells, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map,
      Fin.getElem_fin]

theorem tests_ok {n : Nat} {x : Tests n (F P)} {cs : Ground.Clauses}
    (h : TestsSpec x) (hr : TestsRep x cs) : Ground.ok cs = true := by
  unfold Ground.ok
  apply List.all_eq_true.2
  intro c hc
  have hm : flag c.2 ∈ x.toList := by
    rw [hr]
    exact List.mem_map.2 ⟨c, hc, rfl⟩
  obtain ⟨j, hj, he⟩ := Vector.mem_iff_getElem.1 (Vector.mem_toList_iff.1 hm)
  apply flag_one
  exact he.symm.trans (h ⟨j, hj⟩)

theorem testsCells_spec {cs : Ground.Clauses} (h : Ground.ok cs = true) :
    TestsSpec (testsCells cs) := by
  intro j
  have hc := List.all_eq_true.1 h cs[j] (List.getElem_mem j.isLt)
  simp only [Fin.getElem_fin] at hc
  simp only [testsCells, Fin.getElem_fin, Vector.getElem_ofFn, hc, flag, ite_true]

section Effects

variable {L : Type} {n : Nat}

/-- The new group is upstream's empty group at the old group count. -/
theorem newGroup_of_tests (d : Desc.Plain.DState L) (code maskCode : Nat)
    (x : Tests n (F P)) (hx : TestsSpec x)
    (hr : TestsRep x (Ground.newGroupL d.st code maskCode)) :
    Ground.newGroupP d code maskCode = some
      (d.st.groups.size, { d with st := Ground.withGroup d.st code maskCode }) := by
  rw [Ground.newGroupP, tests_ok hx hr]
  rfl

/-- Joining preserves the library's sorted insertion and both membership views. -/
theorem join_of_tests (d : Desc.Plain.DState L) (g o : Nat) (kept : Bool)
    (G : OnBytes.Group) (hG : d.st.groups[g]? = some G)
    (x : Tests n (F P)) (hx : TestsSpec x)
    (hr : TestsRep x (Ground.joinL d.st g o kept)) :
    Ground.joinP d g o kept = some
      { d with st := OnBytes.Slice.withMessageInGroup d.st g o kept G } := by
  rw [Ground.joinP, tests_ok hx hr, hG]
  rfl

/-- A checked row is appended by `withRow`, with every Ground clause checked. -/
theorem addRow_of_tests (d : Desc.Plain.DState L) (g : Nat) (r : OnBytes.Row)
    (x : Tests n (F P)) (hx : TestsSpec x)
    (hr : TestsRep x (Ground.rowL d.st g r)) :
    Ground.addRowP d g r = some { d with st := OnBytes.Slice.withRow d.st g r } := by
  rw [Ground.addRowP, tests_ok hx hr]
  rfl

/-- K13 adds exactly its evaluation row; both outer and per-row tests are needed. -/
theorem addRows_one_of_tests (d : Desc.Plain.DState L) (g : Nat) (r : OnBytes.Row)
    {m : Nat} (a : Tests n (F P)) (b : Tests m (F P))
    (ha : TestsSpec a) (hra : TestsRep a (Ground.rowsL d.st g))
    (hb : TestsSpec b) (hrb : TestsRep b (Ground.rowL d.st g r)) :
    Ground.addRowsP d g [r] = some { d with st := OnBytes.Slice.withRow d.st g r } := by
  rw [Ground.addRowsP, tests_ok ha hra]
  simp only [↓reduceIte, Ground.addRowsFrom, addRow_of_tests d g r b hb hrb,
    Option.bind_some]

/-- The allocation update is a recipe over the authenticated ledger. -/
def maskIndex (l : OnBytes.Ledger) : Nat :=
  OnBytes.Blk.nextRealRow l.rows l.logRows (2 ^ l.logRows) l.next

def maskAfter (d : Desc.Plain.DState L) (o : Nat) (l : OnBytes.Ledger) : Desc.Plain.DState L :=
  { d with st := { d.st with oracles := d.st.oracles.modify o fun x =>
      { x with ledger := some { l with next := maskIndex l + 1, left := l.left - 1 } } } }

theorem takeMask_of_tests (d : Desc.Plain.DState L) (o : Nat) (q : OnBytes.Oracle)
    (l : OnBytes.Ledger) (hq : d.st.oracles[o]? = some q) (hl : q.ledger = some l)
    (x : Tests n (F P)) (hx : TestsSpec x)
    (hr : TestsRep x (Ground.takeMaskL d.st o)) :
    Ground.takeMaskP d o = some (maskIndex l, maskAfter d o l) := by
  rw [Ground.takeMaskP, tests_ok hx hr, hq]
  simp only [↓reduceIte, Option.bind_some, hl, Option.map_some]
  rfl

/-- Input cells and lookups for one allocation, to be supplied by the reader. -/
structure MaskCheck (o : Nat) (d : Desc.Plain.DState L) where
  oracle : OnBytes.Oracle
  ledger : OnBytes.Ledger
  oracle_at : d.st.oracles[o]? = some oracle
  ledger_at : oracle.ledger = some ledger
  cells : Tests 4 (F P)
  checked : TestsSpec cells
  rep : TestsRep cells (Ground.takeMaskL d.st o)

theorem MaskCheck.step {o : Nat} {d : Desc.Plain.DState L} (c : MaskCheck o d) :
    Ground.takeMaskP d o = some (maskIndex c.ledger, maskAfter d o c.ledger) :=
  takeMask_of_tests d o c.oracle c.ledger c.oracle_at c.ledger_at c.cells c.checked c.rep

/-- Every successful library allocation has the same checked-clause witness. -/
theorem maskCheck_of_step {o i : Nat} {d d' : Desc.Plain.DState L}
    (h : Ground.takeMaskP d o = some (i, d')) :
    ∃ c : MaskCheck o d, i = maskIndex c.ledger ∧ d' = maskAfter d o c.ledger := by
  unfold Ground.takeMaskP at h
  split at h
  next ht =>
    cases hq : d.st.oracles[o]? with
    | none => simp [hq] at h
    | some q =>
      cases hl : q.ledger with
      | none => simp [hq, hl] at h
      | some l =>
        simp only [hq, Option.bind_some, hl, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at h
        refine ⟨⟨q, l, hq, hl, testsCells (Ground.takeMaskL d.st o),
          testsCells_spec ht, testsCells_rep _⟩, ?_, ?_⟩
        · exact h.1.symm
        · exact h.2.symm
  next ht => cases h

/-- One checked allocation per step. The recursion is generic in the count. -/
inductive MaskRun (o : Nat) : Nat → Desc.Plain.DState L → List Nat → Desc.Plain.DState L → Prop
  | nil (d) : MaskRun o 0 d [] d
  | cons {n d ids d'} (c : MaskCheck o d)
      (tail : MaskRun o n (maskAfter d o c.ledger) ids d') :
      MaskRun o (n + 1) d (maskIndex c.ledger :: ids) d'

theorem MaskRun.into {o count : Nat} {d d' : Desc.Plain.DState L} {ids : List Nat}
    (h : MaskRun o count d ids d') (acc : Array Nat) :
    Ground.takeMasksInto o count d acc = some (acc.toList ++ ids, d') := by
  induction h generalizing acc with
  | nil d => simp [Ground.takeMasksInto]
  | cons c tail ih =>
    rw [Ground.takeMasksInto, c.step]
    simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using
      ih (acc.push (maskIndex c.ledger))

theorem takeMasks_of_trace {o count : Nat} {d d' : Desc.Plain.DState L} {ids : List Nat}
    (h : MaskRun o count d ids d') : Ground.takeMasksP d o count = some (ids, d') := by
  simpa only [Ground.takeMasksP, Array.toList_empty, List.nil_append] using h.into #[]

theorem MaskRun.length {o count : Nat} {d d' : Desc.Plain.DState L} {ids : List Nat}
    (h : MaskRun o count d ids d') : ids.length = count := by
  induction h with
  | nil => rfl
  | cons c tail ih => simp only [List.length_cons, ih]

theorem maskRun_of_into (o : Nat) : ∀ (count : Nat) (d d' : Desc.Plain.DState L)
    (acc : Array Nat) (ids : List Nat),
    Ground.takeMasksInto o count d acc = some (ids, d') →
    ∃ es, ids = acc.toList ++ es ∧ MaskRun o count d es d'
  | 0, d, d', acc, ids, h => by
    cases h
    exact ⟨[], by simp, .nil d⟩
  | count + 1, d, d', acc, ids, h => by
    cases hs : Ground.takeMaskP d o with
    | none => simp only [Ground.takeMasksInto, hs] at h; cases h
    | some p =>
      obtain ⟨i, d₁⟩ := p
      obtain ⟨c, hi, hd⟩ := maskCheck_of_step hs
      rw [Ground.takeMasksInto, hs] at h
      obtain ⟨es, he, ht⟩ := maskRun_of_into o count d₁ d' (acc.push i) ids h
      refine ⟨i :: es, ?_, ?_⟩
      · simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using he
      · rw [hd] at ht
        rw [hi]
        exact .cons c ht

/-- The checked allocation trace is equivalent to the executable operation. -/
theorem takeMasks_iff_trace {o count : Nat} {d d' : Desc.Plain.DState L} {ids : List Nat} :
    Ground.takeMasksP d o count = some (ids, d') ↔ MaskRun o count d ids d' := by
  constructor
  · intro h
    obtain ⟨es, he, ht⟩ := maskRun_of_into o count d d' #[] ids h
    simpa only [Array.toList_empty, List.nil_append] using he ▸ ht
  · exact takeMasks_of_trace

end Effects

end FlashVerify.Lane.Batch.K13Effects

