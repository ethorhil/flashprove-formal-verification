import FlashVerify.Lane.Enc.Send

/-!
# K1-1b: the sample loop (`Spec.loop`)

`sampleLoop` makes, message by message, the sample rows (`rowsFor`: one row per answer, its left
side `formMade`, its target the next answer) and admits them (`G.admit`). Here it is cut in two:

* `loopRows`: the rows alone (no state); `admitAll`: the admits alone.
* `rowsFor_iff`: `rowsFor` at a fixed index list = the left sides `formsOf` with the next answers as
  targets (`targeted`), the answers taken off the front.
* `sampleLoop_iff`: `sampleLoop = some (d', z) ↔ ∃ ms, loopRows = some (ms, z) ∧ admitAll = some d'`.
* `loopRows_targets`: the rows' targets, message after message, are exactly the first `needL`
  answers in order, and the answers left are the rest. So at plan-fixed sizes each sample row's
  target cell is a fixed answer cell: `Target.circuit` (six limb equalities) is that row,
  sound and complete.
* `loop_iff`: the `Spec` field in these terms (no answer left: `an.length = needL`).
* `admitP_eq_some_iff`: at `groundG`, an admit is its five clauses and the `admitted` update.

Not here: the left sides `formMade` (`Tensor.eq` over E at the seed's point) as rows; they stay the
`formsOf` part of the interface.
-/

namespace FlashVerify.Lane.Enc.Send
open OnBytes Desc.Plain
open FlashVerify.Narrow
open FlashVerify.Draw (P P_eq)

variable {L : Type}

/-- The left sides of the sample rows at the answer numbers `is`. -/
def formsOf (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed) (is : List Nat) :
    Option (List Row) :=
  is.mapM fun i => seeds[i]?.bind fun seed => VerifiableInference.Desc.Own.formMade codes s o seed i

/-- Rows with the answers as targets, in order. -/
def targeted (forms : List Row) (ys : List E) : List Row :=
  List.zipWith (fun r y => { r with target := y }) forms ys

theorem formsOf_length {codes : Codes} {s : OracleShape} {o : Nat} {seeds : List SampleSeed} :
    ∀ {is : List Nat} {forms : List Row}, formsOf codes s o seeds is = some forms →
      forms.length = is.length
  | [], forms, h => by simp [formsOf] at h; subst h; rfl
  | i :: is, forms, h => by
    simp only [formsOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨r, -, rs, hrs, rfl⟩ := h
    simp [formsOf_length (is := is) hrs]

theorem targets_targeted : ∀ (forms : List Row) (ys : List E), forms.length ≤ ys.length →
    (targeted forms ys).map (·.target) = ys.take forms.length
  | [], _, _ => by simp [targeted]
  | _ :: _, [], h => by simp at h
  | r :: rs, y :: ys, h => by
    simp only [targeted, List.zipWith_cons_cons, List.map_cons, List.length_cons,
      List.take_succ_cons, List.cons.injEq, true_and]
    exact targets_targeted rs ys (by simp at h; omega)

/-- **`rowsFor`, cut:** at index list `is` it succeeds exactly when there are enough answers and
every left side is made; the rows are then the left sides with the next answers as targets. -/
theorem rowsFor_iff (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed) :
    ∀ (is : List Nat) (ys : List E) (acc : Array Row) (rows : Array Row) (ys' : List E),
      rowsFor codes s o seeds is ys acc = some (rows, ys') ↔
        is.length ≤ ys.length ∧ ∃ forms, formsOf codes s o seeds is = some forms ∧
          rows.toList = acc.toList ++ targeted forms ys ∧ ys' = ys.drop is.length
  | [], ys, acc, rows, ys' => by
    simp only [rowsFor, Option.some.injEq, Prod.mk.injEq, List.length_nil, Nat.zero_le, formsOf,
      List.mapM_nil, Option.pure_def, List.drop_zero, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, by simp [targeted], rfl⟩
    · rintro ⟨_, rfl, h, rfl⟩
      simp only [targeted, List.zipWith_nil_left, List.append_nil] at h
      exact ⟨(Array.toList_inj.1 h).symm, rfl⟩
  | i :: is, [], acc, rows, ys' => by simp [rowsFor]
  | i :: is, y :: ys, acc, rows, ys' => by
    have ih := rowsFor_iff codes s o seeds is ys
    simp only [rowsFor]
    cases hs : seeds[i]? with
    | none => simp [formsOf, hs]
    | some seed =>
      cases hf : VerifiableInference.Desc.Own.formMade codes s o seed i with
      | none => simp [formsOf, hs, hf]
      | some row =>
        simp only [ih, Array.toList_push, List.append_assoc, List.length_cons, formsOf,
          List.mapM_cons, hs, hf, Option.bind_some, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq, List.drop_succ_cons]
        constructor
        · rintro ⟨hl, forms, hfo, hr, rfl⟩
          refine ⟨by omega, row :: forms, ⟨forms, hfo, rfl⟩, ?_, rfl⟩
          simp [hr, targeted]
        · rintro ⟨hl, _, ⟨forms, hfo, rfl⟩, hr, rfl⟩
          refine ⟨by omega, forms, hfo, ?_, rfl⟩
          simpa [targeted] using hr

/-- The sample rows of every message, with the answers left (no state). -/
def loopRows (codes : Codes) (seeds : List SampleSeed) :
    List (Nat × OracleShape) → List E → Option (List (Nat × Array Row) × List E)
  | [], ys => some ([], ys)
  | (o, s) :: l, ys =>
    (rowsFor codes s o seeds (List.range s.answers) ys #[]).bind fun (rows, ys') =>
      (loopRows codes seeds l ys').map fun (ms, z) => ((o, rows) :: ms, z)

/-- The admits, message after message. -/
def admitAll (G : Ground L) (p : GPar) : DState L → List (Nat × Array Row) → Option (DState L)
  | d, [] => some d
  | d, (o, rows) :: ms => (G.admit p d o rows).bind fun d' => admitAll G p d' ms

/-- The answers the messages take. -/
def needL (l : List (Nat × OracleShape)) : Nat := (l.map (·.2.answers)).sum

/-- **The sample loop = its rows, then its admits.** -/
theorem sampleLoop_iff (G : Ground L) (p : GPar) (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) (d d' : DState L) (z : List E),
      sampleLoop G p codes seeds l ys d = some (d', z) ↔
        ∃ ms, loopRows codes seeds l ys = some (ms, z) ∧ admitAll G p d ms = some d'
  | [], ys, d, d', z => by
    simp only [sampleLoop, loopRows, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨ms, ⟨rfl, rfl⟩, h⟩; simp [admitAll] at h; exact ⟨h, rfl⟩
  | (o, s) :: l, ys, d, d', z => by
    simp only [sampleLoop, loopRows]
    cases hr : rowsFor codes s o seeds (List.range s.answers) ys #[] with
    | none => simp
    | some rz =>
      obtain ⟨rows, ys'⟩ := rz
      simp only [Option.bind_some]
      cases ha : G.admit p d o rows with
      | none =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and, Option.map_eq_some_iff]
        rintro ms ⟨⟨ms', z'⟩, -, he⟩ hA
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp [admitAll, ha] at hA
      | some d₁ =>
        simp only [sampleLoop_iff G p codes seeds l ys' d₁ d' z, Option.map_eq_some_iff]
        constructor
        · rintro ⟨ms, h1, h2⟩
          exact ⟨_, ⟨(ms, z), h1, rfl⟩, by simp [admitAll, ha, h2]⟩
        · rintro ⟨_, ⟨⟨ms, z'⟩, h1, he⟩, h2⟩
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [admitAll, ha, Option.bind_some] at h2
          exact ⟨ms, h1, h2⟩

/-- **The rows' targets are the answers in order:** after `loopRows`, the targets of all rows,
message after message, are the first `needL l` answers, and the rest are left. -/
theorem loopRows_targets (codes : Codes) (seeds : List SampleSeed) :
    ∀ (l : List (Nat × OracleShape)) (ys : List E) (ms : List (Nat × Array Row)) (z : List E),
      loopRows codes seeds l ys = some (ms, z) →
        needL l ≤ ys.length ∧ ms.map (·.1) = l.map (·.1) ∧
        (ms.flatMap fun m => m.2.toList.map (·.target)) = ys.take (needL l) ∧
        z = ys.drop (needL l)
  | [], ys, ms, z, h => by
    simp only [loopRows, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [needL]
  | (o, s) :: l, ys, ms, z, h => by
    simp only [loopRows, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨rows, ys'⟩, hr, ⟨ms', z'⟩, hl, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hlen, forms, hfo, hrows, rfl⟩ := (rowsFor_iff codes s o seeds _ _ _ _ _).1 hr
    obtain ⟨h1, h2, h3, h4⟩ := loopRows_targets codes seeds l _ ms' _ hl
    have hfl := formsOf_length hfo
    simp only [List.length_range] at hlen hfl
    simp only [List.length_drop, List.length_range] at h1
    have hn : needL ((o, s) :: l) = s.answers + needL l := by simp [needL]
    refine ⟨by omega, by simp [h2], ?_, ?_⟩
    · simp only [List.flatMap_cons, hrows, List.nil_append, h3, hn,
        targets_targeted forms ys (by omega), hfl, List.length_range]
      rw [List.take_add]
    · simp only [h4, hn, List.drop_drop, List.length_range, Nat.add_comm]

/-- **`Spec.loop` in these terms:** the loop runs with no answer left exactly when the rows are made
with every answer taken and the admits pass; the rows' targets are then all the answers in order. -/
theorem loop_iff (G : Ground L) (p : GPar) (codes : Codes) (seeds : List SampleSeed)
    (l : List (Nat × OracleShape)) (an : List E) (d d₂ : DState L) :
    sampleLoop G p codes seeds l an d = some (d₂, []) ↔
      ∃ ms, loopRows codes seeds l an = some (ms, []) ∧ admitAll G p d ms = some d₂ :=
  sampleLoop_iff G p codes seeds l an d d₂ []

theorem loop_targets {codes : Codes} {seeds : List SampleSeed} {l : List (Nat × OracleShape)}
    {an : List E} {ms : List (Nat × Array Row)} (h : loopRows codes seeds l an = some (ms, [])) :
    an.length = needL l ∧ (ms.flatMap fun m => m.2.toList.map (·.target)) = an := by
  obtain ⟨h1, -, h3, h4⟩ := loopRows_targets codes seeds l an ms [] h
  have : an.length ≤ needL l := by
    have := congrArg List.length h4; simp at this; omega
  refine ⟨by omega, ?_⟩
  rw [h3, List.take_of_length_le this]

/-- **An admit at `groundG`:** the message is there, its pad has places, it is not sampled, there
are as many rows as answers, and at least one answer; the state is then `admitted`. -/
theorem admitP_eq_some_iff (d d' : DState L) (o : Nat) (rows : Array Row) :
    VerifiableInference.Desc.Ground.admitP d o rows = some d' ↔
      ∃ x places, d.st.oracles[o]? = some x ∧
        VerifiableInference.Desc.Own.padMade d.st.codes x.shape = some places ∧
        x.sampled = false ∧ rows.size = x.shape.answers ∧ 1 ≤ x.shape.answers ∧
        d' = { d with st := OnBytes.Slice.admitted d.st o x.shape places rows } := by
  simp only [VerifiableInference.Desc.Ground.admitP]
  split
  · rename_i hok
    simp only [VerifiableInference.Desc.Ground.admitL] at hok
    constructor
    · intro h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, places, hp, rfl⟩ := h
      simp_all [VerifiableInference.Desc.Ground.ok, VerifiableInference.Desc.Ground.has]
    · rintro ⟨x, places, hx, hp, -, -, -, rfl⟩
      simp [hx, hp]
  · rename_i hok
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro x places hx hp hs hr ha _
    apply hok
    simp [VerifiableInference.Desc.Ground.admitL, VerifiableInference.Desc.Ground.ok,
      VerifiableInference.Desc.Ground.has, hx, hp, hs, hr, ha]

/-! ## Rows: a sample row's target is its answer -/

/-- A target and the answer it must be, as limb words. -/
structure TargetC (F : Type) where
  t : BetaC F
  y : BetaC F
deriving ProvableStruct

def targetMain (x : Var TargetC (F P)) : Circuit (F P) Unit := do
  assertZero (x.t.c0.lo - x.y.c0.lo)
  assertZero (x.t.c0.hi - x.y.c0.hi)
  assertZero (x.t.c1.lo - x.y.c1.lo)
  assertZero (x.t.c1.hi - x.y.c1.hi)
  assertZero (x.t.c2.lo - x.y.c2.lo)
  assertZero (x.t.c2.hi - x.y.c2.hi)

instance targetElaborated : ElaboratedCircuit (F P) TargetC unit targetMain := by
  elaborate_circuit

theorem word_eq_of_toU {a b : Word (F P)} (ha : a.Ok) (hb : b.Ok) (h : a.toU = b.toU) :
    a.lo = b.lo ∧ a.hi = b.hi := by
  have := congrArg UInt64.toNat h
  rw [FlashVerify.Transcript.Query.toU_toNat_word ha,
    FlashVerify.Transcript.Query.toU_toNat_word hb] at this
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  exact ⟨ZMod.val_injective _ (by omega), ZMod.val_injective _ (by omega)⟩

/-- **A sample row's target is its answer, as rows** (six constraints, no witness). Spec: the two
elements are equal, for limbs below `2^32`. -/
def Target.circuit : FormalAssertion (F P) TargetC where
  main := targetMain
  Assumptions x := x.t.Ok ∧ x.y.Ok
  Spec x := x.t.toE = x.y.toE
  soundness := by
    circuit_proof_start [targetMain]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h_holds
    rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3, sub_eq_zero.mp h4,
      sub_eq_zero.mp h5, sub_eq_zero.mp h6]
  completeness := by
    circuit_proof_start [targetMain]
    obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := h_assumptions
    obtain ⟨e0, e1, e2⟩ := E.mk.inj (show E.mk _ _ _ = E.mk _ _ _ from h_spec)
    obtain ⟨l0, h0⟩ := word_eq_of_toU a0 b0 e0
    obtain ⟨l1, h1⟩ := word_eq_of_toU a1 b1 e1
    obtain ⟨l2, h2⟩ := word_eq_of_toU a2 b2 e2
    exact ⟨sub_eq_zero.mpr l0, sub_eq_zero.mpr h0, sub_eq_zero.mpr l1, sub_eq_zero.mpr h1,
      sub_eq_zero.mpr l2, sub_eq_zero.mpr h2⟩

end FlashVerify.Lane.Enc.Send
