import FlashVerify.Lane.Prox.K12ReplayFull
import Johnson.Top.H0.Tw.K2.RowsMadeAgree

/-!
Producer references attached to actual statement stores. These lemmas discharge store
equalities from successful primitive mutations; they do not assert that a whole guarded
block has already been decomposed into those mutations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayStore

open OnBytes VerifiableInference.Desc
open K12ReplayFull

abbrev Env := K12Replay.RowRef → Option Row
abbrev Store := Nat → History

def groupRows (S : Statement) (g : Nat) : List Row :=
  (((S.groups[g]?).map (·.rows)).getD #[]).toList

def oracleRows (S : Statement) (o : Nat) : List Row :=
  (((S.oracles[o]?).map (·.sampleRows)).getD #[]).toList

/-- A reference is a store address plus its producer history. No carried-form equality is
part of this relation. Enc-SW can implement addresses with serialized indices and sharing. -/
structure StoreBindings (env : Env) (S : Statement) (groups samples : Store) : Prop where
  group : ∀ g, replayRows env (groups g) = some (groupRows S g)
  sample : ∀ o, replayRows env (samples o) = some (oracleRows S o)

def empty : History := .base []

theorem empty_replay (env : Env) : replayRows env empty = some [] := rfl

def put (store : Store) (i : Nat) (h : History) : Store :=
  fun j => if j = i then h else store j

theorem bindings_empty (env : Env) (S : Statement)
    (hg : S.groups = #[]) (ho : S.oracles = #[]) :
    StoreBindings env S (fun _ => empty) (fun _ => empty) := by
  constructor
  · intro g; simp [groupRows, hg, empty, replayRows]
  · intro o; simp [oracleRows, ho, empty, replayRows]

/-- Transport reads only the stores used by the resolver, not the rest of the record. -/
theorem StoreBindings.transport {env : Env} {A B : Statement} {gs ss : Store}
    (h : StoreBindings env A gs ss)
    (hg : ∀ g, groupRows B g = groupRows A g)
    (ho : ∀ o, oracleRows B o = oracleRows A o) : StoreBindings env B gs ss :=
  ⟨fun g => (h.group g).trans (congrArg some (hg g).symm),
   fun o => (h.sample o).trans (congrArg some (ho o).symm)⟩

/-- SEND/admit is the only sample-store writer in the first-chain ground calls. -/
theorem admitP_effect {L : Type} (d d' : _root_.Desc.Plain.DState L) (o : Nat)
    (rows : Array Row) (ha : Ground.admitP d o rows = some d') :
    d'.st.groups = d.st.groups ∧
      (d'.st.oracles[o]?).map (·.sampleRows) = some rows ∧
      ∀ j, j ≠ o → d'.st.oracles[j]? = d.st.oracles[j]? := by
  unfold Ground.admitP at ha
  split at ha
  · obtain ⟨x, hx, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨places, hp, he⟩ := Option.bind_eq_some_iff.mp ha
    cases he
    refine ⟨rfl, ?_, ?_⟩
    · simp only [OnBytes.Slice.admitted, Array.getElem?_modify, ↓reduceIte, hx,
        Option.map_some]
    · intro j hj
      simp only [OnBytes.Slice.admitted, Array.getElem?_modify, if_neg (Ne.symm hj)]
  · cases ha

theorem bindings_admit {env : Env} {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {gs ss : Store} (h : StoreBindings env d.st gs ss) (o : Nat) (rows : Array Row)
    (ha : Ground.admitP d o rows = some d') (recipe : History)
    (hr : replayRows env recipe = some rows.toList) :
    StoreBindings env d'.st gs (put ss o recipe) := by
  obtain ⟨hg, ho, hj⟩ := admitP_effect d d' o rows ha
  constructor
  · intro g; simpa only [groupRows, hg] using h.group g
  · intro j
    by_cases he : j = o
    · subst j
      simpa only [put, if_pos rfl, oracleRows, ho, Option.getD_some] using hr
    · simpa only [put, if_neg he, oracleRows, hj j he] using h.sample j

/-- Re-run exactly the consumed prefix of answers; no unconsumed tail is stored in a recipe. -/
theorem rowsFor_take (codes : Codes) (shape : OracleShape) (o : Nat) (seeds : List SampleSeed)
    (indices : List Nat) (ys : List E) (acc rows : Array Row) (left : List E)
    (hr : _root_.Desc.Plain.rowsFor codes shape o seeds indices ys acc = some (rows, left)) :
    _root_.Desc.Plain.rowsFor codes shape o seeds indices (ys.take indices.length) acc =
      some (rows, []) := by
  induction indices generalizing ys acc with
  | nil =>
    simp only [_root_.Desc.Plain.rowsFor, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rfl
  | cons i indices ih =>
    cases ys with
    | nil => simp only [_root_.Desc.Plain.rowsFor] at hr; cases hr
    | cons y ys =>
      cases hs : seeds[i]? with
      | none => simp only [_root_.Desc.Plain.rowsFor, hs] at hr; cases hr
      | some seed =>
        cases hf : Own.formMade codes shape o seed i with
        | none => simp only [_root_.Desc.Plain.rowsFor, hs, hf] at hr; cases hr
        | some row =>
          simp only [_root_.Desc.Plain.rowsFor, hs, hf] at hr
          simpa only [List.length_cons, List.take_succ_cons, _root_.Desc.Plain.rowsFor,
            hs, hf] using ih ys _ hr

/-- Extract and attach every SEND recipe through the actual successful admit loop.
The recursive calls also handle repeated oracle addresses by their actual overwrite order. -/
theorem sampleLoop_bindings {env : Env} {L : Type} (p : _root_.Desc.Plain.GPar)
    (codes : Codes) (draw : SeedDraw) (seeds : List SampleSeed)
    (hd : Own.seedsMade draw.bits draw.count draw.elems = some seeds)
    (todo : List (Nat × OracleShape)) (ys : List E)
    (d d' : _root_.Desc.Plain.DState L) (left : List E)
    (hl : _root_.Desc.Plain.sampleLoop _root_.Desc.Plain.groundG p codes seeds todo ys d =
      some (d', left)) {gs ss : Store} (hb : StoreBindings env d.st gs ss) :
    ∃ ss', StoreBindings env d'.st gs ss' ∧
      (∀ o, (∀ x ∈ todo, x.1 ≠ o) → ss' o = ss o) ∧
      (∀ o, ss' o = ss o ∨ ∃ recipe : SampleBatch, ss' o = .send recipe) := by
  induction todo generalizing ys d ss with
  | nil =>
    cases hl
    exact ⟨ss, hb, (fun _ _ => rfl), fun _ => Or.inl rfl⟩
  | cons x todo ih =>
    rcases x with ⟨o, shape⟩
    simp only [_root_.Desc.Plain.sampleLoop] at hl
    cases hr : _root_.Desc.Plain.rowsFor codes shape o seeds (List.range shape.answers) ys #[] with
    | none => simp only [hr] at hl; cases hl
    | some pair =>
      rcases pair with ⟨rows, rest⟩
      simp only [hr] at hl
      cases ha : Ground.admitP d o rows with
      | none => simp only [_root_.Desc.Plain.groundG, ha] at hl; cases hl
      | some d1 =>
        change (match Ground.admitP d o rows with
          | none => none
          | some d1 => _root_.Desc.Plain.sampleLoop _root_.Desc.Plain.groundG p codes seeds
              todo rest d1) = some (d', left) at hl
        rw [ha] at hl
        let recipe : SampleBatch := ⟨codes, shape, o, draw, ys.take shape.answers⟩
        have hr' := rowsFor_take codes shape o seeds _ ys #[] rows rest hr
        have hreplay : replayRows env (.send recipe) = some rows.toList :=
          replay_send env recipe seeds rows hd (by simpa only [List.length_range] using hr')
        obtain ⟨ss', hb', hout, hsource⟩ := ih rest d1 hl (bindings_admit hb o rows ha _ hreplay)
        refine ⟨ss', hb', ?_, ?_⟩
        · intro j hj
          rw [hout j (fun x hx => hj x (List.mem_cons_of_mem _ hx))]
          exact if_neg (Ne.symm (hj (o, shape) (List.mem_cons_self)))
        · intro j
          rcases hsource j with he | he
          · by_cases hj : j = o
            · right; exact ⟨recipe, by simpa only [put, if_pos hj] using he⟩
            · left; simpa only [put, if_neg hj] using he
          · exact Or.inr he

/-- The exact order is inherited plain rows, ordered member samples, inherited generators. -/
def membersHistory (ss : Store) (members : List Nat) : History :=
  members.foldl (fun h o => .append h (ss o)) empty

theorem membersHistory_replay (env : Env) (S : Statement) (ss : Store)
    (hb : ∀ o, replayRows env (ss o) = some (oracleRows S o)) (members : List Nat) :
    replayRows env (membersHistory ss members) = some (members.flatMap (oracleRows S)) := by
  have aux : ∀ (members : List Nat) (acc : History) (rows : List Row),
      replayRows env acc = some rows →
      replayRows env (members.foldl (fun h o => .append h (ss o)) acc) =
        some (rows ++ members.flatMap (oracleRows S)) := by
    intro members
    induction members with
    | nil => intro acc rows hr; simpa only [List.foldl_nil, List.flatMap_nil, List.append_nil] using hr
    | cons o members ih =>
      intro acc rows hr
      simpa only [List.foldl_cons, List.flatMap_cons, List.append_assoc] using
        ih (.append acc (ss o)) (rows ++ oracleRows S o) (replay_append hr (hb o))
  simpa only [membersHistory, List.nil_append] using aux members empty [] (empty_replay env)

theorem members_flatMap (S : Statement) (members : List Nat) (acc : Array Row) :
    (members.foldl (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) acc).toList =
      acc.toList ++ members.flatMap (oracleRows S) := by
  induction members generalizing acc with
  | nil => simp
  | cons o members ih =>
    simpa only [List.foldl_cons, List.flatMap_cons, Array.toList_append, oracleRows,
      List.append_assoc] using ih (acc ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[])

def inputHistory (gs ss : Store) (g : Nat) (G : Group) : History :=
  .ordered (gs g) (membersHistory ss G.members.toList)

/-- The next-input tie is now derived from one global store relation. -/
theorem inputHistory_replay {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (G : Group) (hg : S.groups[g]? = some G) :
    replayRows env (inputHistory gs ss g G) = some (OnBytes.Slice.runRows S G).toList := by
  have hi : replayRows env (gs g) = some G.rows.toList := by
    simpa only [groupRows, hg, Option.map_some, Option.getD_some] using hb.group g
  apply next_input hi (membersHistory_replay env S ss hb.sample G.members.toList) S G
  · simp
  · apply Array.toList_inj.mp
    rw [List.toList_toArray, ← Array.foldl_toList]
    simpa only [Array.toList_empty, List.nil_append] using members_flatMap S G.members.toList #[]

/-- Extract closing challenges from a successful fold without per-closing ExactRows premises. -/
theorem close_from_store {env : Env} {L : Type} (d d' : _root_.Desc.Plain.DState L)
    {gs ss : Store} (bindings : StoreBindings env d.st gs ss)
    (g : Nat) (i : RunInput) (beg : Ground.beginRunP d g = some (i, d'))
    (b : BatchFrame) (layout : b.layout = i.layout) (row : GroupRow)
    (bat : Own.batch b.st b.group i b.chi = some row)
    (firstTree : Nat) (df df' : _root_.Desc.Plain.DState L) (F : FoldShape)
    (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (fold : First.Close.foldD firstTree df F row mask es rs = .ok (out, df')) :
    ∃ (G : Group) (f : ClosingFrame), d.st.groups[g]? = some G ∧
      ReplayAt env (inputHistory gs ss g G) b f out := by
  obtain ⟨G, hg, _, hi⟩ := beginRun_result d d' g i beg
  have hb : replayBatch env (inputHistory gs ss g G) b = some row := by
    unfold replayBatch
    rw [inputHistory_replay bindings g G hg, ← hi]
    simpa only [batchRows, Array.toArray_toList, layout] using bat
  obtain ⟨f, hf⟩ := close_of_foldD hb firstTree df df' F mask es rs out fold
  exact ⟨G, f, hg, hf⟩

/-- Joins change membership and ledgers, while retaining all resolver coefficients. -/
theorem bindings_joinS {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g o : Nat) (kept : Bool)
    (hj : Tw.L9.joinS S g o kept = .ok S') : StoreBindings env S' gs ss := by
  unfold Tw.L9.joinS at hj
  cases hg : S.groups[g]? with
  | none => simp only [hg] at hj; cases hj
  | some G =>
    cases ho : S.oracles[o]? with
    | none => simp only [hg, ho] at hj; cases hj
    | some O =>
      simp only [hg, ho] at hj
      repeat' first | split at hj | contradiction
      all_goals
        cases hj
        apply hb.transport
        · intro j
          simp only [groupRows, Array.getElem?_modify]
          split <;> cases S.groups[j]? <;> rfl
        · intro j
          simp only [oracleRows, Array.getElem?_modify]
          split <;> cases S.oracles[j]? <;> rfl

theorem bindings_joins {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (ps : List (Nat × Bool))
    (hj : ps.foldlM (fun S p => Tw.L9.joinS S g p.1 p.2) S = .ok S') :
    StoreBindings env S' gs ss := by
  induction ps generalizing S with
  | nil => cases hj; exact hb
  | cons p ps ih =>
    change (Tw.L9.joinS S g p.1 p.2 >>= _) = .ok S' at hj
    cases he : Tw.L9.joinS S g p.1 p.2 with
    | error e => rw [he] at hj; cases hj
    | ok S1 =>
      rw [he] at hj
      exact ih (bindings_joinS hb g p.1 p.2 he) hj

theorem withRows_other (S : Statement) (g j : Nat) (rows : List Row) (hne : j ≠ g) :
    (OnBytes.Slice.withRows S g rows).groups[j]? = S.groups[j]? := by
  induction rows generalizing S with
  | nil => rfl
  | cons r rows ih =>
    rw [show OnBytes.Slice.withRows S g (r :: rows) =
      OnBytes.Slice.withRows (OnBytes.Slice.withRow S g r) g rows from rfl, ih]
    simp only [OnBytes.Slice.withRow, Array.getElem?_modify, if_neg (Ne.symm hne)]

/-- Inherited rows are extended by the actual upstream insertion order. -/
theorem bindings_withRows {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (G : Group)
    (hg : S.groups[g]? = some G) (h : History) (rows : List Row)
    (hr : replayRows env h = some rows) :
    StoreBindings env (OnBytes.Slice.withRows S g rows) (put gs g (.append (gs g) h)) ss := by
  constructor
  · intro j
    by_cases he : j = g
    · subst j
      have old : replayRows env (gs g) = some G.rows.toList := by
        simpa only [groupRows, hg, Option.map_some, Option.getD_some] using hb.group g
      simpa only [put, if_pos rfl, groupRows, OnBytes.Slice.withRows_group g rows S G hg,
        Option.map_some, Option.getD_some, Array.toList_append, List.toList_toArray] using
        replay_append old hr
    · simpa only [put, if_neg he, groupRows, withRows_other S g j rows he] using hb.group j
  · intro o
    simpa only [oracleRows, (OnBytes.Slice.withRows_oracles g rows S).1] using hb.sample o

theorem addRowsS_effect (g : Nat) (rows : List Row) (S S' : Statement)
    (ha : rows.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok S') :
    S' = OnBytes.Slice.withRows S g rows := by
  induction rows generalizing S with
  | nil => cases ha; rfl
  | cons r rows ih =>
    change (Tw.L9.addRowS S g r >>= _) = .ok S' at ha
    cases he : Tw.L9.addRowS S g r with
    | error e => rw [he] at ha; cases ha
    | ok S1 =>
      rw [he] at ha
      obtain ⟨_, _, heffect⟩ := addRowS_effect S g r S1 he
      rw [ih S1 ha, heffect]
      rfl

theorem bindings_addRowsS {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (G : Group)
    (hg : S.groups[g]? = some G) (h : History) (rows : List Row)
    (hr : replayRows env h = some rows)
    (ha : rows.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok S') :
    StoreBindings env S' (put gs g (.append (gs g) h)) ss := by
  rw [addRowsS_effect g rows S S' ha]
  exact bindings_withRows hb g G hg h rows hr

/-- Actual entry and door makers can be appended directly; no external row premise. -/
theorem bindings_entry {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (G : Group)
    (hg : S.groups[g]? = some G) (layout : Params.ReqLayout) (frame : ReqFrame)
    (terms : List ReqTerm) (row : Row)
    (producer : K9.termsRow layout frame S terms {} = .ok row)
    (insert : Tw.L9.addRowS S g row = .ok S') :
    StoreBindings env S' (put gs g (.append (gs g) (.base [.entry layout frame S terms]))) ss := by
  apply bindings_addRowsS hb g G hg _ [row] (replay_entry env layout frame S terms row producer)
  simpa only [List.foldlM_cons, List.foldlM_nil, insert, bind, Except.bind, pure, Except.pure]

theorem bindings_door {env : Env} {d d' : _root_.Desc.Plain.DState Unit}
    {S' : Statement} {gs ss : Store} (hb : StoreBindings env d'.st gs ss)
    (g : Nat) (G : Group) (hg : d'.st.groups[g]? = some G)
    (R : ReqRows) (frame : ReqFrame) (q : K9.Equation) (row : Row)
    (producer : K9.asRow R frame q d = .ok (row, d'))
    (insert : Tw.L9.addRowS d'.st g row = .ok S') :
    StoreBindings env S' (put gs g (.append (gs g) (.base [.door R frame q d]))) ss := by
  apply bindings_addRowsS hb g G hg _ [row] (replay_door env R frame q d d' row producer)
  simpa only [List.foldlM_cons, List.foldlM_nil, insert, bind, Except.bind, pure, Except.pure]

/-- Full replay includes the shell and kept array. A carried-c-only predicate is weaker.
Enc-SW must identify its evaluator with replayC and separately pay success/shell/kept. -/
def LiteralAt (env : Env) (h : History) (b : BatchFrame) (f : ClosingFrame)
    (old : SingleRows) : Prop := replayC env h b f = old.c

def ReplayRest (env : Env) (h : History) (b : BatchFrame) (f : ClosingFrame)
    (old : SingleRows) : Prop :=
  ∃ row, replayClosed env h b f = some row ∧ { row with c := old.c } = old

/-- Precise iff interface for the full-row ReplayAt. In particular c equality alone cannot
imply successful replay, kept equality, or equality of the shell. -/
theorem replayAt_iff_literal_rest (env : Env) (h : History) (b : BatchFrame) (f : ClosingFrame)
    (old : SingleRows) : ReplayAt env h b f old ↔
      LiteralAt env h b f old ∧ ReplayRest env h b f old := by
  constructor
  · intro hr
    exact ⟨(replayAt_literal hr).1, old, hr, rfl⟩
  · rintro ⟨hc, row, hr, hrest⟩
    have he : row.c = old.c := (replayAt_literal hr).1.symm.trans hc
    have hrow : row = old := by
      simpa only [← he] using hrest
    simpa only [hrow] using hr

/-- Generic adapter for a legacy exact-form predicate and its evaluator.
Contract 17's relational hand-off is provided separately by K12Rel. -/
theorem literalAt_iff_interface {Encoded : Type} (predicate : Encoded → SingleRows → Prop)
    (eval : Encoded → Form) (encoded : Encoded) (env : Env) (h : History)
    (b : BatchFrame) (f : ClosingFrame) (old : SingleRows)
    (at_def : predicate encoded old ↔ eval encoded = old.c)
    (evaluator : eval encoded = replayC env h b f) :
    LiteralAt env h b f old ↔ predicate encoded old := by
  rw [at_def, evaluator]
  rfl

/-- The address space that the serialized producer-reference table must implement. -/
inductive StoreRef where
  | group (group index : Nat)
  | sample (oracle index : Nat)

def readRef (S : Statement) : StoreRef → Option Row
  | .group g i => (groupRows S g)[i]?
  | .sample o i => (oracleRows S o)[i]?

def resolveRef (env : Env) (gs ss : Store) : StoreRef → Option Row
  | .group g i => (replayRows env (gs g)).bind (fun rows => rows[i]?)
  | .sample o i => (replayRows env (ss o)).bind (fun rows => rows[i]?)

theorem resolveRef_eq {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (ref : StoreRef) :
    resolveRef env gs ss ref = readRef S ref := by
  cases ref with
  | group g i => simp only [resolveRef, hb.group g, Option.bind_some, readRef]
  | sample o i => simp only [resolveRef, hb.sample o, Option.bind_some, readRef]

/-- Reference tables may retain arbitrary order and duplicates. This is a store-address
attachment, rather than a premise that a producer environment equals a finished Form. -/
theorem exactRows_of_storeRefs {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (addresses : K12Replay.RowRef → StoreRef)
    (h : K12Replay.ReplayHist) (i : RunInput) (layout : h.layout = i.layout)
    (refs : h.sources.mapM (fun ref => readRef S (addresses ref)) = some i.rows.toList) :
    K12Replay.ExactRows (fun ref => resolveRef env gs ss (addresses ref)) h i := by
  have he : (fun ref => resolveRef env gs ss (addresses ref)) =
      (fun ref => readRef S (addresses ref)) := funext fun ref => resolveRef_eq hb (addresses ref)
  unfold K12Replay.ExactRows K12Replay.input
  rw [he, refs]
  simp only [bind, Option.bind, Array.toArray_toList, layout, pure]

/-- Receiving appends unsampled messages with empty sample arrays. Existing reference
histories also evaluate to [] outside the old oracle range, so no new row leaf is needed. -/
theorem bindings_stSent {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (sent : Array OracleNotice) :
    StoreBindings env (OnBytes.Slice.stSent S sent) gs ss := by
  apply hb.transport
  · intro g; rfl
  · intro o
    unfold oracleRows
    by_cases ho : o < S.oracles.size
    · simp only [OnBytes.Slice.stSent, Array.getElem?_append_left ho]
    · have hle : S.oracles.size ≤ o := Nat.le_of_not_lt ho
      simp only [OnBytes.Slice.stSent, Array.getElem?_append_right hle,
        Array.getElem?_map, Option.map_map, Function.comp_def,
        Array.getElem?_eq_none hle, Option.map_none, Option.getD_none]
      cases sent[o - S.oracles.size]? <;> rfl

theorem bindings_recvP {env : Env} {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {gs ss : Store} (hb : StoreBindings env d.st gs ss) (firstTree : Nat)
    (sent : Array OracleNotice) (ids : Array Nat)
    (hr : Ground.recvP firstTree d sent = some (ids, d')) : StoreBindings env d'.st gs ss := by
  unfold Ground.recvP at hr
  split at hr
  · obtain ⟨lay, _, he⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨_, he⟩ := Prod.mk.inj he
    subst d'
    exact bindings_stSent hb sent
  · cases hr

/-- Successful whole SEND: extract the draw and propagate all sample-store bindings. -/
theorem sendP_bindings {env : Env} {L : Type} (p : _root_.Desc.Plain.GPar) (own : Bool)
    (d : _root_.Desc.Plain.DState L) (sent : Array OracleNotice)
    (r1 r2 : Fmt.RoundView) (result : Array Nat × List E × List E × Nat × _root_.Desc.Plain.DState L)
    (hr : _root_.Desc.Plain.sendP _root_.Desc.Plain.groundG p own d sent r1 r2 = some result)
    {gs ss : Store} (hb : StoreBindings env d.st gs ss) :
    ∃ ss', StoreBindings env result.2.2.2.2.st gs ss' ∧
      (∀ o, ss' o = ss o ∨ ∃ recipe : SampleBatch, ss' o = .send recipe) := by
  unfold _root_.Desc.Plain.sendP at hr
  obtain ⟨pair, hrecv, hr⟩ := Option.bind_eq_some_iff.mp hr
  rcases pair with ⟨ids, d1⟩
  dsimp only at hr
  obtain ⟨shapes, hshapes, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨seeds, hseeds, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨answers, hanswers, hr⟩ := Option.bind_eq_some_iff.mp hr
  split at hr
  · obtain ⟨pair, hloop, hr⟩ := Option.bind_eq_some_iff.mp hr
    rcases pair with ⟨d2, left⟩
    dsimp only at hr
    split at hr
    · cases hr
      obtain ⟨ss', hbound, _, hsource⟩ := sampleLoop_bindings p d1.st.codes
        ⟨_, _, r1.drawn.elems.map E.ofTriple⟩ seeds hseeds _ answers d1 d2 left hloop
        (bindings_recvP hb p.firstTree sent ids hrecv)
      exact ⟨ss', hbound, hsource⟩
    · cases hr
  · cases hr

/-- This invariant is initialized by empty stores and retained by sendP_bindings; joins
and row insertions leave the sample histories unchanged. -/
def Seeded (ss : Store) : Prop :=
  ∀ o, ss o = empty ∨ ∃ recipe : SampleBatch, ss o = .send recipe

theorem seeded_sendP {env : Env} {L : Type} (p : _root_.Desc.Plain.GPar) (own : Bool)
    (d : _root_.Desc.Plain.DState L) (sent : Array OracleNotice)
    (r1 r2 : Fmt.RoundView) (result : Array Nat × List E × List E × Nat × _root_.Desc.Plain.DState L)
    (hr : _root_.Desc.Plain.sendP _root_.Desc.Plain.groundG p own d sent r1 r2 = some result)
    {gs ss : Store} (hb : StoreBindings env d.st gs ss) (hs : Seeded ss) :
    ∃ ss', StoreBindings env result.2.2.2.2.st gs ss' ∧ Seeded ss' := by
  obtain ⟨ss', hb', hp⟩ := sendP_bindings p own d sent r1 r2 result hr hb
  refine ⟨ss', hb', fun o => ?_⟩
  rcases hp o with he | he
  · rw [he]; exact hs o
  · exact Or.inr he

def sampleSource : History → Option SampleBatch
  | .send b => some b
  | _ => none

theorem sampleSource_correct {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (hs : Seeded ss) (o : Nat) :
    (match sampleSource (ss o) with
      | none => some #[]
      | some b => sampleRows b) = some (oracleRows S o).toArray := by
  have hr := hb.sample o
  rcases hs o with he | ⟨b, he⟩
  · rw [he] at hr ⊢
    have hz : oracleRows S o = [] := (Option.some.inj hr).symm
    rw [hz]
    rfl
  · rw [he] at hr ⊢
    obtain ⟨rows, hrows, hout⟩ := Option.map_eq_some_iff.mp hr
    change sampleRows b = some (oracleRows S o).toArray
    rw [← hout, Array.toArray_toList]
    exact hrows

theorem sampleTable_materialize_list {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (hs : Seeded ss) (ids : List Nat) :
    sampleTable (ids.map fun o => sampleSource (ss o)) =
      some (ids.map fun o => (oracleRows S o).toArray) := by
  unfold sampleTable
  rw [List.mapM_map]
  have hf : (fun o => match sampleSource (ss o) with
      | none => some #[]
      | some b => sampleRows b) = (fun o => some (oracleRows S o).toArray) :=
    funext (sampleSource_correct hb hs)
  change ids.mapM (fun o => match sampleSource (ss o) with
    | none => some #[]
    | some b => sampleRows b) = _
  rw [hf]
  induction ids with
  | nil => rfl
  | cons o ids ih =>
    simp only [List.mapM_cons, ih, List.map_cons, bind, Option.bind, pure]

/-- Every switch sample table is extracted from the seed store, with no SampleBindings
premise about arbitrary live coefficients. Empty arrays, including unsampled masks, survive. -/
theorem sampleTable_materialize {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (hs : Seeded ss) :
    let table := (List.range S.oracles.size).map fun o => sampleSource (ss o)
    let arrays := (List.range S.oracles.size).map fun o => (oracleRows S o).toArray
    sampleTable table = some arrays ∧ SampleBindings S arrays := by
  refine ⟨sampleTable_materialize_list hb hs _, ?_⟩
  intro o ho
  change ((List.range S.oracles.size).map fun o => (oracleRows S o).toArray).getD o #[] = _
  rw [List.getD_eq_getElem _ _ (by simpa using ho)]
  simp only [List.getElem_map, List.getElem_range, oracleRows,
    Array.getElem?_eq_getElem ho, Option.map_some, Option.getD_some, Array.toArray_toList]

/-- The switch's actual sample coefficients are now reconstructed from SEND provenance.
Only its own successful swRows and the previous closing replay are required. -/
theorem switch_from_store {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (old : SingleRows)
    (hc : ReplayAt env h b f old) (T : SwitchTarget) (g : Nat) (anew : Array Nat)
    (pos : Positions) (symbols : Array E) (rows : List Row)
    (sw : Own.swRows S old T g anew pos symbols = some rows) :
    ∃ s : SwitchRecipe, s.st = S ∧ s.positions = pos ∧
      replayRows env (.switch h b f s) = some rows := by
  let table := (List.range S.oracles.size).map fun o => sampleSource (ss o)
  let arrays := (List.range S.oracles.size).map fun o => (oracleRows S o).toArray
  have hm : sampleTable table = some arrays ∧ SampleBindings S arrays :=
    sampleTable_materialize hb hs
  unfold ReplayAt replayClosed at hc
  obtain ⟨row, hr, he⟩ := Option.map_eq_some_iff.mp hc
  let s : SwitchRecipe := ⟨S, table, T, g, anew, pos, symbols⟩
  refine ⟨s, rfl, rfl, replay_switch hr hm.1 hm.2 ?_⟩
  rw [he]
  exact sw

theorem bindings_spendAsMaskP {env : Env} {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {gs ss : Store} (hb : StoreBindings env d.st gs ss) (o : Nat)
    (hr : Ground.spendAsMaskP d o = some d') : StoreBindings env d'.st gs ss := by
  unfold Ground.spendAsMaskP at hr
  split at hr
  · cases hr
    apply hb.transport
    · intro g; rfl
    · intro j
      simp only [oracleRows, Array.getElem?_modify]
      split <;> cases d.st.oracles[j]? <;> rfl
  · cases hr

theorem got_some {A : Type} (name : String) (value : Option A) (a : A)
    (h : First.Close.got name value = .ok a) : value = some a := by
  cases value <;> simp_all only [First.Close.got, Except.ok.injEq, reduceCtorEq]

/-- The actual closing preserves producer bindings through both fresh-mask branches. -/
theorem bindings_foldD {env : Env} {L : Type} (firstTree : Nat)
    (d d' : _root_.Desc.Plain.DState L) {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (F : FoldShape) (row : GroupRow)
    (mask : Option Nat) (es : List Fmt.Entry) (rs : List Fmt.RoundView) (out : SingleRows)
    (hf : First.Close.foldD firstTree d F row mask es rs = .ok (out, d')) :
    StoreBindings env d'.st gs ss := by
  unfold First.Close.foldD at hf
  split at hf
  · repeat' first
      | ((try dsimp only [bind, Except.bind, pure, Except.pure, First.Close.need] at hf);
          split at hf)
      | contradiction
    all_goals
      cases hf
      first
      | exact bindings_spendAsMaskP hb _ (got_some _ _ _ (by assumption))
      | exact bindings_spendAsMaskP
          (bindings_recvP hb firstTree _ _ (got_some _ _ _ (by assumption))) _
          (got_some _ _ _ (by assumption))
  · cases hf

/-- Close-to-next-store induction step: the sample table and inherited append are both
derived, rather than supplied as per-link row-array equalities. The enclosing switchBehind
still has to expose its successful swRows/row-insertion calls and intervening joins. -/
theorem switch_insert_from_store {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (old : SingleRows)
    (hc : ReplayAt env h b f old) (T : SwitchTarget) (g : Nat) (G : Group)
    (hg : S.groups[g]? = some G) (anew : Array Nat) (pos : Positions)
    (symbols : Array E) (rows : List Row)
    (sw : Own.swRows S old T g anew pos symbols = some rows)
    (insert : rows.foldlM (fun S r => Tw.L9.addRowS S g r) S = .ok S') :
    ∃ s : SwitchRecipe, s.st = S ∧ s.positions = pos ∧
      StoreBindings env S' (put gs g (.append (gs g) (.switch h b f s))) ss := by
  obtain ⟨s, hst, hpos, hr⟩ := switch_from_store hb hs h b f old hc T g anew pos symbols rows sw
  exact ⟨s, hst, hpos, bindings_addRowsS hb g G hg _ rows hr insert⟩

theorem bindings_closeLedgers {env : Env} {S : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (ids : List Nat) :
    StoreBindings env (OnBytes.Slice.closeLedgers S ids) gs ss := by
  induction ids generalizing S with
  | nil => exact hb
  | cons o ids ih =>
    apply ih
    apply hb.transport
    · intro g; rfl
    · intro j
      simp only [oracleRows, Array.getElem?_modify]
      split <;> cases S.oracles[j]? <;> rfl

/-- beginRun consumes the group's open rows: its producer pointer must be reset, not kept.
The input history was read before this mutation by inputHistory_replay. -/
theorem bindings_beginRunP {env : Env} {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {gs ss : Store} (hb : StoreBindings env d.st gs ss) (g : Nat) (i : RunInput)
    (hr : Ground.beginRunP d g = some (i, d')) :
    StoreBindings env d'.st (put gs g empty) ss := by
  unfold Ground.beginRunP at hr
  split at hr
  · obtain ⟨G, hg, he⟩ := Option.bind_eq_some_iff.mp hr
    cases he
    have hl := bindings_closeLedgers hb G.members.toList
    have hgkeep : ∀ (ids : List Nat) (S : Statement),
        (OnBytes.Slice.closeLedgers S ids).groups = S.groups := by
      intro ids
      induction ids with
      | nil => intro S; rfl
      | cons o ids ih => intro S; exact ih _
    constructor
    · intro j
      by_cases hj : j = g
      · subst j
        simp only [put, ↓reduceIte, OnBytes.Slice.begun, groupRows, Array.getElem?_modify,
          hgkeep, hg, Option.map_some, Option.getD_some]
        rfl
      · simpa only [put, if_neg hj, OnBytes.Slice.begun, groupRows,
          Array.getElem?_modify, if_neg (Ne.symm hj)] using hl.group j
    · intro o
      exact hl.sample o
  · cases hr

/-- The exact switch identifiers, retaining the complete ordered Positions. -/
def switched (i : Tw.L9.SwIn) (pos : Positions) : Switched :=
  { g := i.ids.getD 0 noId, kept := i.ids.extract 1 (1 + i.T.kept.size),
    others := i.ids.extract (1 + i.T.kept.size) i.ids.size, positions := pos }

def closed (i : Tw.L9.SwIn) (pos : Positions) : Statement :=
  if 0 < i.T.shape.maskRows then
    { i.st with oracles := i.st.oracles.modify (switched i pos).g fun x =>
      { x with ledger := x.ledger.map fun l => { l with closed := true } } }
  else i.st

/-- Decompose an actual successful switchBehind, including its own rowsMade-to-swRows tie.
No circuit record-check or assumed switch-output equation is needed. -/
theorem switchBehind_steps (i : Tw.L9.SwIn) (out : Tw.L9.SwOut)
    (hr : Tw.L9.switchBehind i = .ok out) :
    ∃ (pos : Positions) (S2 S3 : Statement) (y : Array E) (rows : List Row),
      Tw.L9.joinS (closed i pos) i.grp (switched i pos).g false = .ok S2 ∧
      ((switched i pos).kept.zip i.T.kept).foldlM
        (fun S p => Tw.L9.joinS S i.grp p.1 p.2.keptAgain) S2 = .ok S3 ∧
      (∃ G, S3.groups[i.grp]? = some G) ∧
      Own.swRows S3 i.old i.T (switched i pos).g (switched i pos).kept pos y = some rows ∧
      rows.foldlM (fun S r => Tw.L9.addRowS S i.grp r) S3 = .ok out.st ∧
      out.out = switched i pos := by
  unfold Tw.L9.switchBehind at hr
  repeat' first
    | ((try dsimp only [bind, Except.bind, pure, Except.pure] at hr); split at hr)
    | contradiction
  all_goals
    cases hr
    rename_i unusedMain S2 hj unusedKept S3 hk unusedGroup G hg hn
      unusedRows rows hm unusedFinal S4 hrows
    try (split_ifs at *)
    all_goals try contradiction
  all_goals
    refine ⟨_, S2, S3, ?symbols, rows, ?mainJoin, ?keptJoin, ⟨G, hg⟩, ?ownRows, hrows, rfl⟩
    case ownRows => exact (Tw.K2.rowsMade_some hm).2
    case mainJoin => simp_all only [closed, switched, ↓reduceIte, Except.ok.injEq]
    case keptJoin => exact hk

theorem bindings_closed {env : Env} (i : Tw.L9.SwIn) (pos : Positions) {gs ss : Store}
    (hb : StoreBindings env i.st gs ss) : StoreBindings env (closed i pos) gs ss := by
  unfold closed
  split
  · apply hb.transport
    · intro g; rfl
    · intro j
      simp only [oracleRows, Array.getElem?_modify]
      split <;> cases i.st.oracles[j]? <;> rfl
  · exact hb

theorem bindings_keptJoins {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (ps : List (Nat × KeptTarget))
    (hr : ps.foldlM (fun S p => Tw.L9.joinS S g p.1 p.2.keptAgain) S = .ok S') :
    StoreBindings env S' gs ss := by
  induction ps generalizing S with
  | nil => cases hr; exact hb
  | cons p ps ih =>
    change (Tw.L9.joinS S g p.1 p.2.keptAgain >>= _) = .ok S' at hr
    cases he : Tw.L9.joinS S g p.1 p.2.keptAgain with
    | error e => rw [he] at hr; cases hr
    | ok S1 =>
      rw [he] at hr
      exact ih (bindings_joinS hb g p.1 p.2.keptAgain he) hr

/-- All prefix-store bindings for an actual switch are derived from its successful calls.
The new history appends to any existing entry/door rows in the destination group. -/
theorem switchBehind_bindings {env : Env} (i : Tw.L9.SwIn) (out : Tw.L9.SwOut)
    (hr : Tw.L9.switchBehind i = .ok out) {gs ss : Store}
    (hb : StoreBindings env i.st gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (hc : ReplayAt env h b f i.old) :
    ∃ (s : SwitchRecipe) (gs' : Store), s.positions = out.out.positions ∧
      StoreBindings env out.st gs' ss ∧
      gs' = put gs i.grp (.append (gs i.grp) (.switch h b f s)) := by
  obtain ⟨pos, S2, S3, y, rows, hj, hk, ⟨G, hg⟩, hsw, hrows, hout⟩ := switchBehind_steps i out hr
  have h2 := bindings_joinS (bindings_closed i pos hb) i.grp (switched i pos).g false hj
  rw [← Array.foldlM_toList] at hk
  have h3 := bindings_keptJoins h2 i.grp _ hk
  obtain ⟨s, _, hpos, hreplay⟩ :=
    switch_from_store h3 hs h b f i.old hc i.T (switched i pos).g (switched i pos).kept
      pos y rows hsw
  refine ⟨s, _, ?_, bindings_addRowsS h3 i.grp G hg _ rows hreplay hrows, rfl⟩
  rw [hout]
  exact hpos

end FlashVerify.Lane.Prox.K12ReplayStore
