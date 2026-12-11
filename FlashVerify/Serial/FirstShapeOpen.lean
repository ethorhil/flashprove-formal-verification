import FlashVerify.Serial.FirstShapeGround
import Johnson.Desc.K13.Law.StatementCalls
import Johnson.Top.H0.Walk.FrameLaw

/-!
# The first chain's `ShapeOk`, open rows: a `GroundKeeps` and an `StKeeps` relation

Front 4.4, per-block preservation; plan in `docs/lane-notes/firstrelw-inst.md` ("Per-block
preservation: PLAN"). `StOk st` (`FirstShapeOk.lean`) is split into its open-row clause
(`StOkOpen`) and its sample-row clause (`StOkSample`), `stOk_iff`.

**Why split.** Upstream's per-block machinery (`Johnson/Desc/AtSeats/Fit/TidySeat.lean`,
`descPure_fits`) is general in a relation `R` on statements, and asks `GroundKeeps R`, whose
`admit` field is at ANY rows. `StOk`'s sample clause asks `PlainForm` of the admitted rows' forms,
which nothing at that field supplies; the open clause does not read sample rows at all.

* **`RO A B := StOkOpen A → StOkOpen B`.**
* **`groundKeeps_RO : GroundKeeps RO`**: all ten functions, `admit` and `elsewhere` at any rows
  (they change sample rows, marks and pads, never groups, and keep every message's shape and the
  codes).
* **`stKeeps_RO : StKeeps RO`**: plus `Slice.begun` (empties one group's open rows, closes ledgers)
  and `pendingRowO` (one message's ledger).

The transfer: `stOkOpen_of_old` (codes equal, every OLD message's shape kept, the new state's
open-row forms are open-row forms of the old one, `OpenFrom`). The oracle conjunct of `MainOk`
makes every stored form's message an old one, so its table's bits stay.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Serial.FirstShapeOk

open OnBytes

/-- The open-row clause of `StOk`. -/
def StOkOpen (st : Statement) : Prop :=
  ∀ g r m : Nat, ∀ f : MainForm, stMainAt st (.open g r m) = some f → MainOk st (.open g r m) f

/-- The sample-row clause of `StOk`. -/
def StOkSample (st : Statement) : Prop :=
  ∀ o r m : Nat, ∀ f : MainForm, stMainAt st (.sample o r m) = some f →
    MainOk st (.sample o r m) f

/-- `StOk` is its two clauses (the frame positions hold no main form). -/
theorem stOk_iff (st : Statement) : StOk st ↔ StOkOpen st ∧ StOkSample st := by
  constructor
  · intro h
    exact ⟨fun g r m f hf => h (.open g r m) f hf, fun o r m f hf => h (.sample o r m) f hf⟩
  · rintro ⟨ho, hs⟩ p f hf
    cases p with
    | sample o r m => exact hs o r m f hf
    | «open» g r m => exact ho g r m f hf
    | rowsC _ => trivial
    | rowsKept _ _ => trivial
    | finRowC => trivial
    | finRowKept _ => trivial

/-- **The relation**: the open-row clause is kept. -/
def RO (A B : Statement) : Prop := StOkOpen A → StOkOpen B

/-- **Open-row transfer**: codes equal, every old message keeps its shape, and the new open-row
forms come from the old state. -/
theorem stOkOpen_of_old {A B : Statement} (hc : B.codes = A.codes)
    (hsh : ∀ j : Nat, j < A.oracles.size →
      (B.oracles[j]?).map (·.shape) = (A.oracles[j]?).map (·.shape))
    (hg : OpenFrom A B) (hA : StOkOpen A) : StOkOpen B := by
  have hlt : ∀ j : Nat, (A.oracles[j]?).isSome = true → j < A.oracles.size := fun j hj => by
    simpa using hj
  intro g r m f hf
  obtain ⟨g', r', m', hf'⟩ := hg g r m f hf
  have hA' := hA g' r' m' f hf'
  have hfo := hlt _ hA'.1
  have hs : (B.oracles[f.oracle]?).isSome = (A.oracles[f.oracle]?).isSome := by
    have h := congrArg Option.isSome (hsh _ hfo)
    simpa only [Option.isSome_map] using h
  exact mainOk_open_of hs (tableBits_eq_of_shape hc (hsh _ hfo) .main) hA'

theorem stOkOpen_of_sameRows {A B : Statement} (h : VerifiableInference.Desc.First.K2.SameRows A B)
    (hg : OpenFrom A B) (hA : StOkOpen A) : StOkOpen B :=
  stOkOpen_of_old h.1 (fun j _ => shape_of_pair (h.2 j)) hg hA

theorem stOkOpen_of_oldRows {A B : Statement} (h : VerifiableInference.Desc.First.K2.OldRows A B)
    (hg : OpenFrom A B) (hA : StOkOpen A) : StOkOpen B :=
  stOkOpen_of_old h.1 (fun j hj => shape_of_pair (h.2 j hj)) hg hA

/-- A shape-keeping change of one message keeps every message's shape. -/
theorem shape_modify {S : Statement} {o : Nat} {F : OnBytes.Oracle → OnBytes.Oracle}
    (hF : ∀ x, (F x).shape = x.shape) (j : Nat) :
    ((S.oracles.modify o F)[j]?).map (·.shape) = (S.oracles[j]?).map (·.shape) := by
  rw [Array.getElem?_modify]
  split
  · cases S.oracles[j]? with
    | none => rfl
    | some x => simp [hF x]
  · rfl

/-- **A shape-keeping change of one message keeps `StOkOpen`** (whatever it does to sample rows). -/
theorem stOkOpen_modifyOracle {S : Statement} {o : Nat} {F : OnBytes.Oracle → OnBytes.Oracle}
    (hF : ∀ x, (F x).shape = x.shape) (hS : StOkOpen S) :
    StOkOpen { S with oracles := S.oracles.modify o F } :=
  stOkOpen_of_old (A := S) (B := { S with oracles := S.oracles.modify o F }) rfl
    (fun j _ => shape_modify (S := S) (o := o) hF j) (openFrom_of_groups rfl) hS

/-- **A further open row keeps `StOkOpen`**, given `addRow`'s clauses (open branch of
`stOk_withRow`). -/
theorem stOkOpen_withRow {S : Statement} {g : Nat} {row : Row} (hS : StOkOpen S)
    (h : VerifiableInference.Desc.Ground.ok (VerifiableInference.Desc.Ground.rowL S g row) = true) :
    StOkOpen (OnBytes.Slice.withRow S g row) := by
  intro g' r m f hf
  simp only [stMainAt, OnBytes.Slice.withRow, Array.getElem?_modify] at hf
  by_cases hgg : g = g'
  · subst hgg
    rw [if_pos rfl] at hf
    cases hG : S.groups[g]? with
    | none => rw [hG] at hf; simp at hf
    | some G =>
      rw [hG] at hf
      simp only [Option.map_some, Option.bind_some, rowMainAt, Array.getElem?_push] at hf
      by_cases hr : r = G.rows.size
      · rw [if_pos hr] at hf
        simp only [Option.bind_some] at hf
        have hmem : f ∈ row.forms.toList := by
          obtain ⟨i, hi⟩ : ∃ i, row.forms[m]? = some f := ⟨m, hf⟩
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
        exact forms_of_rowL h f hmem
      · rw [if_neg hr] at hf
        exact hS g r m f (by simp only [stMainAt, rowMainAt, hG, Option.bind_some]; exact hf)
  · rw [if_neg hgg] at hf
    exact hS g' r m f hf

section Ground

open VerifiableInference.Desc.Ground
open VerifiableInference.Desc.First.K2 (newGroupP_rows joinP_rows takeMaskP_rows closeLedgerP_rows
  spendAsMaskP_rows recvP_rows adoptP_rows admitP_rows sameRows_closeLedgers sameRows_groups)

variable {L : Type}

theorem ro_newGroupP {d d' : Desc.Plain.DState L} {code maskCode n : Nat}
    (h : newGroupP d code maskCode = some (n, d')) : RO d.st d'.st := by
  intro hS
  refine stOkOpen_of_sameRows (newGroupP_rows d d' code maskCode n h) ?_ hS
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

theorem ro_joinP {d d' : Desc.Plain.DState L} {g o : Nat} {kept : Bool}
    (h : joinP d g o kept = some d') : RO d.st d'.st := by
  intro hS
  refine stOkOpen_of_sameRows (joinP_rows d d' g o kept h) ?_ hS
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

theorem ro_addRowP {d d' : Desc.Plain.DState L} {g : Nat} {row : Row}
    (h : addRowP d g row = some d') : RO d.st d'.st := by
  intro hS
  unfold addRowP at h
  split at h
  · rename_i hok
    cases h
    exact stOkOpen_withRow hS hok
  · cases h

theorem ro_takeMaskP {d d' : Desc.Plain.DState L} {o n : Nat}
    (h : takeMaskP d o = some (n, d')) : RO d.st d'.st := by
  intro hS
  refine stOkOpen_of_sameRows (takeMaskP_rows d d' o n h) ?_ hS
  unfold takeMaskP at h
  split at h
  · cases hl : (d.st.oracles[o]?).bind (·.ledger) with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact openFrom_of_groups rfl
  · cases h

theorem ro_closeLedgerP {d d' : Desc.Plain.DState L} {o : Nat}
    (h : closeLedgerP d o = some d') : RO d.st d'.st := by
  intro hS
  refine stOkOpen_of_sameRows (closeLedgerP_rows d d' o h) ?_ hS
  unfold closeLedgerP at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact openFrom_of_groups (closeLedgers_groups [o] d.st)
  · cases h

theorem ro_spendAsMaskP {d d' : Desc.Plain.DState L} {o : Nat}
    (h : spendAsMaskP d o = some d') : RO d.st d'.st := by
  intro hS
  refine stOkOpen_of_sameRows (spendAsMaskP_rows d d' o h) ?_ hS
  unfold spendAsMaskP at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact openFrom_of_groups rfl
  · cases h

theorem ro_recvP {firstTree : Nat} {d d' : Desc.Plain.DState L} {sent : Array OracleNotice}
    {ids : Array Nat} (h : recvP firstTree d sent = some (ids, d')) : RO d.st d'.st := by
  intro hS
  obtain ⟨hO, -⟩ := recvP_rows firstTree d d' sent ids h
  refine stOkOpen_of_oldRows hO ?_ hS
  unfold recvP at h
  split at h
  · obtain ⟨lay, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact openFrom_of_groups rfl
  · cases h

theorem ro_adoptP {d d' : Desc.Plain.DState L} {sent : Array OracleNotice}
    {given : Array (Nat × Fmt.Src)} {ids : Array Nat}
    (h : adoptP d sent given = some (ids, d')) : RO d.st d'.st := by
  intro hS
  obtain ⟨hO, -⟩ := adoptP_rows d d' sent given ids h
  refine stOkOpen_of_oldRows hO ?_ hS
  unfold adoptP at h
  split at h
  · obtain ⟨lay, -, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact openFrom_of_groups rfl
  · cases h

/-- **`admitP` keeps `StOkOpen` at ANY rows**: it changes only message `o`'s sample rows (and
marks), keeps its shape, the codes and the groups. -/
theorem ro_admitP {d d' : Desc.Plain.DState L} {o : Nat} {rows : Array Row}
    (h : admitP d o rows = some d') : RO d.st d'.st := by
  intro hS
  obtain ⟨hc, hj, x, x', hx, hx', e1, -⟩ := admitP_rows d d' o rows h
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
  exact stOkOpen_of_old hc (fun j _ => hsh j) (openFrom_of_groups hgr) hS

/-- **`elsewhereP` keeps `StOkOpen` at ANY other statement**: it rewrites message `mine`'s sample
rows, mark and pad, never its shape, the codes or the groups. -/
theorem ro_elsewhereP {d d' : Desc.Plain.DState L} {mine theirs : Nat} {other : Statement}
    (h : elsewhereP d mine other theirs = some d') : RO d.st d'.st := by
  intro hS
  unfold elsewhereP at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨y, -, rfl⟩ := h
    exact stOkOpen_modifyOracle (S := d.st) (o := mine) (fun _ => rfl) hS
  · cases h

/-- **`RO` is kept by the ground's ten functions.** -/
theorem groundKeeps_RO : GroundKeeps RO where
  refl := fun _ h => h
  trans := fun hab hbc h => hbc (hab h)
  newGroup := fun _ _ _ _ _ h => ro_newGroupP h
  recv := fun _ _ _ _ _ h => ro_recvP h
  admit := fun _ _ _ _ h => ro_admitP h
  join := fun _ _ _ _ _ h => ro_joinP h
  addRow := fun _ _ _ _ h => ro_addRowP h
  takeMask := fun _ _ _ _ h => ro_takeMaskP h
  closeLedger := fun _ _ _ h => ro_closeLedgerP h
  spendAsMask := fun _ _ _ h => ro_spendAsMaskP h
  adopt := fun _ _ _ _ _ h => ro_adoptP h
  elsewhere := fun _ _ _ _ _ h => ro_elsewhereP h

end Ground

/-- **The beginning of a proximity test keeps `StOkOpen`**, at any `G`: it closes ledgers (shapes
and codes stay) and empties group `g`'s open rows. -/
theorem ro_begun (T : Statement) (g : Nat) (G : Group) : RO T (OnBytes.Slice.begun T g G) := by
  intro hS
  have hR : VerifiableInference.Desc.First.K2.SameRows T (OnBytes.Slice.begun T g G) := by
    unfold OnBytes.Slice.begun
    exact (VerifiableInference.Desc.First.K2.sameRows_closeLedgers G.members.toList T).trans
      (VerifiableInference.Desc.First.K2.sameRows_groups _ _)
  refine stOkOpen_of_sameRows hR ?_ hS
  intro g' r' m f hf
  simp only [stMainAt, OnBytes.Slice.begun, Array.getElem?_modify, closeLedgers_groups] at hf
  refine ⟨g', r', m, ?_⟩
  simp only [stMainAt]
  by_cases hgg : g = g'
  · rw [if_pos hgg] at hf
    cases hG' : T.groups[g']? with
    | none => rw [hG'] at hf; simp at hf
    | some G' => rw [hG'] at hf; simp [rowMainAt] at hf
  · rw [if_neg hgg] at hf
    exact hf

/-- **The pending row keeps `StOkOpen`**: it changes one message's ledger. -/
theorem ro_pendingRowO {lay : OnBytes.Model.WsLay} {im : Nat} {o : OnBytes.Model.WsForkOut} {n : Nat}
    {lin : OnBytes.Params.LinShape} {T : Statement} {r : OnBytes.TensorRow}
    {os' : Array OnBytes.Oracle}
    (h : VerifiableInference.Desc.First.Pend.pendingRowO lay im o n lin T.oracles = .ok (r, os')) :
    RO T { T with oracles := os' } := by
  intro hS
  obtain ⟨l, c, l', -, -, -, rfl⟩ := Johnson.Desc.First.Walk.Law.pendingRowO_spec h
  exact stOkOpen_modifyOracle (S := T) (o := im) (fun _ => rfl) hS

/-- **`RO` is an `StKeeps` relation.** -/
theorem stKeeps_RO : VerifiableInference.Desc.K13.Law.StKeeps RO where
  ground := groundKeeps_RO
  begun := ro_begun
  row := fun _ _ _ _ _ _ _ _ h => ro_pendingRowO h

end FlashVerify.Serial.FirstShapeOk
