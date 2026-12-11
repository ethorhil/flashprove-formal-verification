import FlashVerify.Lane.Prox.K12Replay
import FlashVerify.Lane.Batch.FormRecipeEq

/-!
Recursive structural replay. The leaves call actual entry/door/SEND makers; internal nodes
call Own.batch, foldOutput and Own.swRows. `ordered` is the order of Slice.runRows, including
duplicates. Refusals remain Option. `Trace` records successful primitive calls, rather than
postulating the next ExactRows or any carried Form equality.

The remaining integration obligation is to extract this trace and its row/sample bindings from
the whole guarded block/earlier-link run. This module does not claim that extraction, nor a
bounded encoding of the metadata/producer parameters.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayFull

open OnBytes VerifiableInference.Desc
open K12Replay (RowRef)

open FlashVerify.Lane.Batch.FormRecipeEq

/-- One actual seed draw, shared by all messages of that sending. -/
structure SeedDraw where
  bits : Nat
  count : Nat
  elems : List E

def SeedDraw.seeds (h : SeedDraw) : Option (List SampleSeed) :=
  Send.seedsOf h.bits h.count h.elems

/-- Targets are prover data, separate from the seed-derived sample coefficients. -/
structure SampleBatch where
  codes : Codes
  shape : OracleShape
  oracle : Nat
  draw : SeedDraw
  targets : List E

def sampleRows (h : SampleBatch) : Option (Array Row) := do
  let seeds ← h.draw.seeds
  let (rows, left) ← _root_.Desc.Plain.rowsFor h.codes h.shape h.oracle seeds
    (List.range h.shape.answers) h.targets #[]
  if left.isEmpty then some rows else none

theorem seedsMade_eq (h : SeedDraw) :
    Own.seedsMade h.bits h.count h.elems = h.seeds := by
  rcases h with ⟨bits, count, elems⟩
  change Own.seedsMade bits count elems = Send.seedsOf bits count elems
  induction count generalizing elems with
  | zero => cases elems <;> rfl
  | succ n ih =>
    simp only [Own.seedsMade, Send.seedsOf]
    cases hd : List.drop bits elems <;> simp only [ih]

theorem formMade_eq (codes : Codes) (s : OracleShape) (o : Nat) (seed : SampleSeed) (i : Nat) :
    Own.formMade codes s o seed i = Send.form codes s o seed i := rfl

/-- Exact producer tie from the description's SEND makers, including nonquiet main terms,
pad units and the actual answers as targets. No Batch recipe premise is used here. -/
theorem sampleRows_of_rowsFor (h : SampleBatch) (seeds : List SampleSeed) (rows : Array Row)
    (hs : Own.seedsMade h.draw.bits h.draw.count h.draw.elems = some seeds)
    (hr : _root_.Desc.Plain.rowsFor h.codes h.shape h.oracle seeds
      (List.range h.shape.answers) h.targets #[] = some (rows, [])) :
    sampleRows h = some rows := by
  unfold sampleRows
  rw [← seedsMade_eq, hs]
  simp only [bind, Option.bind, hr, List.isEmpty_nil, ↓reduceIte]

/-- A SEND producer records its seed and answer number, with the live answer kept as target.
FV-1b's written-out row is used only through its exact `form_eq` theorem. -/
structure SendRowRecipe where
  source : K12Replay.SendHist
  target : E

def SendRowRecipe.row (r : SendRowRecipe) : Option Row := do
  let places ← Send.pad r.source.codes r.source.shape
  return { sampleRowE r.source.codes r.source.shape r.source.oracle r.source.seed
    r.source.answer places with target := r.target }

def SendRowRecipe.FromSeeds (codes : Codes) (s : OracleShape) (o : Nat)
    (seeds : List SampleSeed) (r : SendRowRecipe) : Prop :=
  r.source.codes = codes ∧ r.source.shape = s ∧ r.source.oracle = o ∧
    seeds[r.source.answer]? = some r.source.seed

/-- Exact whole-row equality, including kind, terms, units, runs, forms and target.
This uses Batch's structural SEND lemma, not its Reads-level NonQuietRecipe. -/
theorem sendRowRecipe_eq (r : SendRowRecipe) (live : Row)
    (hr : Send.form r.source.codes r.source.shape r.source.oracle r.source.seed
      r.source.answer = some live) : r.row = some { live with target := r.target } := by
  obtain ⟨places, hp, he⟩ := FlashVerify.Lane.Batch.FormRecipeEq.form_eq hr
  simp only [SendRowRecipe.row, hp, bind, Option.bind, pure]
  rw [he]

/-- Extract the ordered seed recipes from the actual SEND row loop. Duplicates in `indices`
are retained, and targets are consumed in exactly the loop's order. -/
theorem rowsFor_recipes (codes : Codes) (s : OracleShape) (o : Nat) (seeds : List SampleSeed)
    (indices : List Nat) (ys : List E) (acc rows : Array Row) (left : List E)
    (hr : _root_.Desc.Plain.rowsFor codes s o seeds indices ys acc = some (rows, left)) :
    ∃ (recipes : List SendRowRecipe) (added : List Row),
      recipes.map (fun r => r.source.answer) = indices ∧
      recipes.map (·.target) ++ left = ys ∧
      (∀ r ∈ recipes, r.FromSeeds codes s o seeds) ∧
      recipes.mapM SendRowRecipe.row = some added ∧ rows.toList = acc.toList ++ added := by
  induction indices generalizing ys acc with
  | nil =>
    simp only [_root_.Desc.Plain.rowsFor, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨[], [], rfl, rfl, by simp, rfl, by simp⟩
  | cons i indices ih =>
    cases ys with
    | nil => simp only [_root_.Desc.Plain.rowsFor] at hr; cases hr
    | cons y ys =>
      cases hs : seeds[i]? with
      | none => simp only [_root_.Desc.Plain.rowsFor, hs] at hr; cases hr
      | some seed =>
        cases hf : Own.formMade codes s o seed i with
        | none => simp only [_root_.Desc.Plain.rowsFor, hs, hf] at hr; cases hr
        | some live =>
          simp only [_root_.Desc.Plain.rowsFor, hs, hf] at hr
          obtain ⟨recipes, added, hi, hy, hp, he, hout⟩ := ih ys _ hr
          let r : SendRowRecipe := ⟨⟨codes, s, o, seed, i⟩, y⟩
          have hrow : r.row = some { live with target := y } := sendRowRecipe_eq r live hf
          refine ⟨r :: recipes, { live with target := y } :: added, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, hi]; rfl
          · change y :: (recipes.map (·.target) ++ left) = y :: ys
            rw [hy]
          · intro q hq
            rcases List.mem_cons.mp hq with hq | hq
            · subst q; exact ⟨rfl, rfl, rfl, hs⟩
            · exact hp q hq
          · simp only [List.mapM_cons, hrow, he, bind, Option.bind, pure]
          · simpa only [Array.toList_push, List.append_assoc, List.singleton_append] using hout

/-- Full SEND arrays have exact seed recipes; there is no quietness or value-only premise. -/
theorem sampleRows_recipes (h : SampleBatch) (seeds : List SampleSeed) (rows : Array Row)
    (hs : Own.seedsMade h.draw.bits h.draw.count h.draw.elems = some seeds)
    (hr : _root_.Desc.Plain.rowsFor h.codes h.shape h.oracle seeds
      (List.range h.shape.answers) h.targets #[] = some (rows, [])) :
    sampleRows h = some rows ∧ ∃ recipes : List SendRowRecipe,
      recipes.map (fun r => r.source.answer) = List.range h.shape.answers ∧
      recipes.map (·.target) = h.targets ∧
      (∀ r ∈ recipes, r.FromSeeds h.codes h.shape h.oracle seeds) ∧
      recipes.mapM SendRowRecipe.row = some rows.toList := by
  obtain ⟨recipes, added, hi, hy, hp, he, hout⟩ :=
    rowsFor_recipes h.codes h.shape h.oracle seeds _ _ #[] rows [] hr
  simp only [List.append_nil] at hy
  simp only [List.nil_append] at hout
  exact ⟨sampleRows_of_rowsFor h seeds rows hs hr, recipes, hi, hy, hp, by rw [hout]; exact he⟩

/-- Resolving references and then their recipes agrees with resolving composed producers. -/
theorem resolve_send_recipes (env : RowRef → Option SendRowRecipe) :
    ∀ refs : List RowRef,
      refs.mapM (fun ref => (env ref).bind SendRowRecipe.row) =
        (refs.mapM env).bind (List.mapM SendRowRecipe.row)
  | [] => rfl
  | ref :: refs => by
    simp only [List.mapM_cons]
    rw [resolve_send_recipes env refs]
    cases env ref with
    | none => rfl
    | some recipe =>
      cases refs.mapM env with
      | none =>
        simp only [bind, Option.bind]
        cases recipe.row <;> rfl
      | some recipes =>
        simp only [bind, Option.bind, List.mapM_cons]

/-- Prox's exact input obligation for seed recipes, once the reference table is attached.
`sampleRows_recipes` supplies `hrows` from actual SEND producers. The reference attachment
remains a Prox store/provenance obligation, not a new Batch hypothesis. -/
theorem exactRows_send (env : RowRef → Option SendRowRecipe) (h : K12Replay.ReplayHist)
    (recipes : List SendRowRecipe) (rows : List Row)
    (hrefs : h.sources.mapM env = some recipes)
    (hrows : recipes.mapM SendRowRecipe.row = some rows) :
    K12Replay.ExactRows (fun ref => (env ref).bind SendRowRecipe.row) h
      ⟨h.layout, rows.toArray⟩ := by
  unfold K12Replay.ExactRows K12Replay.input
  rw [resolve_send_recipes, hrefs]
  simp only [bind, Option.bind, hrows, pure]

/-- Leaves contain producer references/parameters, never an arbitrary finished Row or Form.
`external` is the Prox-owned exact-row interface for producers not yet represented here. -/
inductive Producer where
  | external (ref : RowRef)
  | entry (layout : Params.ReqLayout) (frame : ReqFrame) (st : Statement) (terms : List ReqTerm)
  | door (rows : ReqRows) (frame : ReqFrame) (equation : K9.Equation)
      (state : _root_.Desc.Plain.DState Unit)

def Producer.row (batch : RowRef → Option Row) : Producer → Option Row
  | .external ref => batch ref
  | .entry layout frame st terms => (K9.termsRow layout frame st terms {}).toOption
  | .door rows frame equation state => (K9.asRow rows frame equation state).toOption.map (·.1)

/-- Prox owns this equality for external entry/door dependencies. Batch FV-1b supplies Reads,
not this structural tie. This is a hypothesis, not an axiom. -/
def ExternalRows (batch : RowRef → Option Row) (refs : List RowRef) (rows : List Row) : Prop :=
  refs.mapM batch = some rows

structure BatchFrame where
  st : Statement
  group : Nat
  layout : GroupLayout
  chi : E

structure ClosingFrame where
  st : Statement
  shape : FoldShape
  fresh : Nat
  eps : E
  gamma : List E
  claim : E

/-- Indexed by oracle id. Every sample row used by the switch is rebuilt, including empty
sample arrays. The copied statement supplies shapes/codes/places, not sample coefficients. -/
abbrev SampleTable := List (Option SampleBatch)

def sampleTable (h : SampleTable) : Option (List (Array Row)) :=
  h.mapM fun s => match s with
    | none => some #[]
    | some s => sampleRows s

def withSamples (S : Statement) (rows : List (Array Row)) : Statement :=
  { S with oracles := S.oracles.mapIdx fun i o => { o with sampleRows := rows.getD i #[] } }

/-- The attachment obligation is pointwise at stored sample rows, not at any replayed c.
SEND's rowsFor/admit steps establish it when extracting the surrounding statement. -/
def SampleBindings (S : Statement) (rows : List (Array Row)) : Prop :=
  ∀ i (hi : i < S.oracles.size), rows.getD i #[] = S.oracles[i].sampleRows

theorem withSamples_eq (S : Statement) (rows : List (Array Row)) (hs : SampleBindings S rows) :
    withSamples S rows = S := by
  have he : (withSamples S rows).oracles = S.oracles := by
    apply Array.ext
    · simp [withSamples]
    · intro i h1 h2
      simp only [withSamples, Array.getElem_mapIdx]
      rw [hs i h2]
  dsimp only [withSamples] at he
  unfold withSamples
  rw [he]

structure SwitchRecipe where
  st : Statement
  samples : SampleTable
  target : SwitchTarget
  group : Nat
  anew : Array Nat
  positions : Positions
  symbols : Array E

/-- Unbounded recursive history, including earlier links. `.ordered` preserves plain/sample/
generator order; `.append` preserves member order. Every switch retains its original draws. -/
inductive History where
  | base (sources : List Producer)
  | send (samples : SampleBatch)
  | append (a b : History)
  | ordered (inherited samples : History)
  | switch (before : History) (batch : BatchFrame) (close : ClosingFrame) (sw : SwitchRecipe)

def batchRows (b : BatchFrame) (rows : List Row) : Option GroupRow :=
  Own.batch b.st b.group ⟨b.layout, rows.toArray⟩ b.chi

def closeRow (f : ClosingFrame) (row : GroupRow) : SingleRows :=
  foldOutput f.st f.shape row f.fresh f.eps f.gamma f.claim

def switchRows (s : SwitchRecipe) (old : SingleRows) : Option (List Row) := do
  let samples ← sampleTable s.samples
  Own.swRows (withSamples s.st samples) old s.target s.group s.anew s.positions s.symbols

def orderedRows (inherited samples : List Row) : List Row :=
  inherited.filter (·.kind == .plain) ++ samples ++ inherited.filter (·.kind == .generator)

def replayRows (batch : RowRef → Option Row) : History → Option (List Row)
  | .base sources => sources.mapM (Producer.row batch)
  | .send samples => (sampleRows samples).map Array.toList
  | .append a b => do return (← replayRows batch a) ++ (← replayRows batch b)
  | .ordered a b => do return orderedRows (← replayRows batch a) (← replayRows batch b)
  | .switch before b f s => do
    let rows ← replayRows batch before
    let row ← batchRows b rows
    switchRows s (closeRow f row)

def replayBatch (batch : RowRef → Option Row) (h : History) (b : BatchFrame) : Option GroupRow := do
  batchRows b (← replayRows batch h)

def replayClosed (batch : RowRef → Option Row) (h : History) (b : BatchFrame)
    (f : ClosingFrame) : Option SingleRows := (replayBatch batch h b).map (closeRow f)

theorem replay_base_external (batch : RowRef → Option Row) (refs : List RowRef)
    (rows : List Row) (hb : ExternalRows batch refs rows) :
    replayRows batch (.base (refs.map Producer.external)) = some rows := by
  simpa only [replayRows, List.mapM_map, Function.comp_def, Producer.row] using hb

theorem replay_entry (batch : RowRef → Option Row) (layout : Params.ReqLayout) (f : ReqFrame)
    (S : Statement) (terms : List ReqTerm) (r : Row)
    (hr : K9.termsRow layout f S terms {} = .ok r) :
    replayRows batch (.base [.entry layout f S terms]) = some [r] := by
  simp [replayRows, Producer.row, hr, Except.toOption, bind, Option.bind]

theorem replay_door (batch : RowRef → Option Row) (R : ReqRows) (f : ReqFrame) (q : K9.Equation)
    (d d' : _root_.Desc.Plain.DState Unit) (r : Row) (hr : K9.asRow R f q d = .ok (r, d')) :
    replayRows batch (.base [.door R f q d]) = some [r] := by
  simp [replayRows, Producer.row, hr, Except.toOption, bind, Option.bind]

theorem replay_send (batch : RowRef → Option Row) (h : SampleBatch) (seeds : List SampleSeed)
    (rows : Array Row)
    (hs : Own.seedsMade h.draw.bits h.draw.count h.draw.elems = some seeds)
    (hr : _root_.Desc.Plain.rowsFor h.codes h.shape h.oracle seeds
      (List.range h.shape.answers) h.targets #[] = some (rows, [])) :
    replayRows batch (.send h) = some rows.toList := by
  unfold replayRows
  rw [sampleRows_of_rowsFor h seeds rows hs hr]
  rfl

theorem replay_append {batch : RowRef → Option Row} {a b : History} {ra rb : List Row}
    (ha : replayRows batch a = some ra) (hb : replayRows batch b = some rb) :
    replayRows batch (.append a b) = some (ra ++ rb) := by
  simp only [replayRows, ha, hb, bind, Option.bind, pure]

theorem replay_ordered {batch : RowRef → Option Row} {a b : History} {ra rb : List Row}
    (ha : replayRows batch a = some ra) (hb : replayRows batch b = some rb) :
    replayRows batch (.ordered a b) = some (orderedRows ra rb) := by
  simp only [replayRows, ha, hb, bind, Option.bind, pure]

/-- The actual beginRun supplies layout and rows. No next-input equality is assumed. -/
theorem beginRun_result {L : Type} (d d' : _root_.Desc.Plain.DState L) (g : Nat) (i : RunInput)
    (hr : Ground.beginRunP d g = some (i, d')) :
    ∃ G, d.st.groups[g]? = some G ∧ i.layout = Own.layoutOf d.st G ∧
      i.rows = OnBytes.Slice.runRows d.st G := by
  unfold Ground.beginRunP at hr
  split at hr
  · cases hg : d.st.groups[g]? with
    | none => simp [hg] at hr
    | some G =>
      simp only [hg, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨G, rfl, congrArg RunInput.layout hr.1.symm, congrArg RunInput.rows hr.1.symm⟩
  · cases hr

/-- Key step: the resolver for inherited rows and member SEND samples is precisely runRows.
The bindings are at producers/stores, never at the next RunInput or the next carried Form. -/
theorem next_input {batch : RowRef → Option Row} {inherited samples : History}
    {rs ss : List Row} (hi : replayRows batch inherited = some rs)
    (hs : replayRows batch samples = some ss) (S : Statement) (G : Group)
    (hg : G.rows = rs.toArray)
    (hm : G.members.foldl (fun a o => a ++ ((S.oracles[o]?).map (·.sampleRows)).getD #[]) #[] =
      ss.toArray) :
    replayRows batch (.ordered inherited samples) = some (OnBytes.Slice.runRows S G).toList := by
  rw [replay_ordered hi hs]
  congr 1
  simp only [OnBytes.Slice.runRows, hg, hm, Array.toList_append, Array.toList_filter,
    orderedRows]

theorem next_batch {batch : RowRef → Option Row} {h samples : History} {rs ss : List Row}
    (hi : replayRows batch h = some rs) (hs : replayRows batch samples = some ss)
    {L : Type} (d d' : _root_.Desc.Plain.DState L) (g : Nat) (i : RunInput)
    (hr : Ground.beginRunP d g = some (i, d')) (G : Group)
    (hg : d.st.groups[g]? = some G) (hrows : G.rows = rs.toArray)
    (hm : G.members.foldl (fun a o => a ++ ((d.st.oracles[o]?).map (·.sampleRows)).getD #[]) #[] =
      ss.toArray) (b : BatchFrame) (hl : b.layout = i.layout) (row : GroupRow)
    (hb : Own.batch b.st b.group i b.chi = some row) :
    replayBatch batch (.ordered h samples) b = some row := by
  obtain ⟨G', hg', _, hir⟩ := beginRun_result d d' g i hr
  have he : G' = G := Option.some.inj (hg'.symm.trans hg)
  subst G'
  unfold replayBatch
  rw [next_input hi hs d.st G hrows hm, ← hir]
  simpa only [batchRows, Array.toArray_toList, hl] using hb

theorem replay_switch {batch : RowRef → Option Row} {h : History} {b : BatchFrame}
    {f : ClosingFrame} {s : SwitchRecipe} {row : GroupRow} {samples : List (Array Row)}
    {rows : List Row} (hb : replayBatch batch h b = some row)
    (hs : sampleTable s.samples = some samples) (ht : SampleBindings s.st samples)
    (hr : Own.swRows s.st (closeRow f row) s.target s.group s.anew s.positions s.symbols =
      some rows) : replayRows batch (.switch h b f s) = some rows := by
  change (replayRows batch h).bind (batchRows b) = some row at hb
  obtain ⟨rs, hi, hb⟩ := Option.bind_eq_some_iff.mp hb
  simp only [replayRows, hi, bind, Option.bind, hb]
  unfold switchRows
  simp only [hs, bind, Option.bind, withSamples_eq s.st samples ht]
  exact hr

/-- Extract the closing frame from a real successful fold; this also replays every kept form.
The batch may be the initial chi batch or any later theta batch. -/
theorem close_of_foldD {batch : RowRef → Option Row} {h : History} {b : BatchFrame}
    {row : GroupRow} (hb : replayBatch batch h b = some row)
    {L : Type} (firstTree : Nat) (d d' : _root_.Desc.Plain.DState L) (F : FoldShape)
    (mask : Option Nat) (es : List Fmt.Entry) (rounds : List Fmt.RoundView) (out : SingleRows)
    (hf : First.Close.foldD firstTree d F row mask es rounds = .ok (out, d')) :
    ∃ f : ClosingFrame, replayClosed batch h b f = some out := by
  obtain ⟨fresh, eps, gamma, claim, he, _⟩ :=
    K12Replay.foldD_result firstTree d F row mask es rounds out d' hf
  refine ⟨⟨d'.st, F, fresh, eps, gamma, claim⟩, ?_⟩
  unfold replayClosed
  rw [hb]
  exact congrArg some he.symm

/-- Primitive-call trace for arbitrarily many closings and switches. No ExactRows
appears in the step: next_batch derives it from the inherited/sample bindings and beginRun.
Bindings still have to be extracted from the enclosing guarded block's store mutations. -/
inductive Trace (batch : RowRef → Option Row) : History → List (History × BatchFrame × ClosingFrame) →
    List SingleRows → List Row → Prop where
  | start {h : History} {rs : List Row} (base : replayRows batch h = some rs) : Trace batch h [] [] rs
  | step {h samples : History} {cuts : List (History × BatchFrame × ClosingFrame)}
      {outs : List SingleRows} {rs ss rows : List Row}
      (prev : Trace batch h cuts outs rs) (send : replayRows batch samples = some ss)
      (d d' : _root_.Desc.Plain.DState Unit) (g : Nat) (i : RunInput)
      (beg : Ground.beginRunP d g = some (i, d')) (G : Group)
      (groupAt : d.st.groups[g]? = some G) (inherited : G.rows = rs.toArray)
      (members : G.members.foldl
        (fun a o => a ++ ((d.st.oracles[o]?).map (·.sampleRows)).getD #[]) #[] = ss.toArray)
      (b : BatchFrame) (layout : b.layout = i.layout) (row : GroupRow)
      (bat : Own.batch b.st b.group i b.chi = some row)
      (f : ClosingFrame) (s : SwitchRecipe) (sampleArrays : List (Array Row))
      (seeds : sampleTable s.samples = some sampleArrays) (stored : SampleBindings s.st sampleArrays)
      (sw : Own.swRows s.st (closeRow f row) s.target s.group s.anew s.positions s.symbols =
        some rows) :
      Trace batch (.switch (.ordered h samples) b f s)
        ((.ordered h samples, b, f) :: cuts) (closeRow f row :: outs) rows

/-- Full induction: the next producer environment and every historical closing (c AND kept)
are replayed. This works for all prefix lengths, including prefixes crossing earlier links. -/
theorem trace_replay {batch : RowRef → Option Row} {h : History}
    {cuts : List (History × BatchFrame × ClosingFrame)} {outs : List SingleRows} {rs : List Row}
    (ht : Trace batch h cuts outs rs) :
    replayRows batch h = some rs ∧
      List.Forall₂ (fun cut out => replayClosed batch cut.1 cut.2.1 cut.2.2 = some out) cuts outs := by
  induction ht with
  | start base => exact ⟨base, .nil⟩
  | step prev send d d' g i beg G groupAt inherited members b layout row bat f s
      sampleArrays seeds stored sw ih =>
    have hb := next_batch ih.1 send d d' g i beg G groupAt inherited members b layout row bat
    refine ⟨replay_switch hb seeds stored sw, .cons ?_ ih.2⟩
    unfold replayClosed
    rw [hb]
    rfl

/-- The terminal theta batch is replayed without inventing a terminal epsilon or fold. -/
theorem terminal_batch {batch : RowRef → Option Row} {h : History}
    {cuts : List (History × BatchFrame × ClosingFrame)} {outs : List SingleRows} {rs ss : List Row}
    (ht : Trace batch h cuts outs rs) {samples : History}
    (hs : replayRows batch samples = some ss) (d d' : _root_.Desc.Plain.DState Unit)
    (g : Nat) (i : RunInput) (hr : Ground.beginRunP d g = some (i, d')) (G : Group)
    (hg : d.st.groups[g]? = some G) (hrows : G.rows = rs.toArray)
    (hm : G.members.foldl (fun a o => a ++ ((d.st.oracles[o]?).map (·.sampleRows)).getD #[]) #[] =
      ss.toArray) (b : BatchFrame) (hl : b.layout = i.layout) (row : GroupRow)
    (hb : Own.batch b.st b.group i b.chi = some row) :
    replayBatch batch (.ordered h samples) b = some row :=
  next_batch (trace_replay ht).1 hs d d' g i hr G hg hrows hm b hl row hb

/-- Extend the complete prefix using an actual successful closing and switch. Challenges,
fresh mask and claim are extracted from foldD; no equation about out.c or out.kept is a premise. -/
theorem trace_step_of_foldD {batch : RowRef → Option Row} {h samples : History}
    {cuts : List (History × BatchFrame × ClosingFrame)} {outs : List SingleRows}
    {rs ss rows : List Row} (ht : Trace batch h cuts outs rs)
    (hs : replayRows batch samples = some ss)
    (d d' : _root_.Desc.Plain.DState Unit) (g : Nat) (i : RunInput)
    (beg : Ground.beginRunP d g = some (i, d')) (G : Group)
    (hg : d.st.groups[g]? = some G) (hrows : G.rows = rs.toArray)
    (hm : G.members.foldl (fun a o => a ++ ((d.st.oracles[o]?).map (·.sampleRows)).getD #[]) #[] =
      ss.toArray) (b : BatchFrame) (hl : b.layout = i.layout) (row : GroupRow)
    (hb : Own.batch b.st b.group i b.chi = some row)
    (firstTree : Nat) (df df' : _root_.Desc.Plain.DState Unit) (F : FoldShape)
    (mask : Option Nat) (es : List Fmt.Entry) (rounds : List Fmt.RoundView) (out : SingleRows)
    (hf : First.Close.foldD firstTree df F row mask es rounds = .ok (out, df'))
    (s : SwitchRecipe) (arrays : List (Array Row)) (hd : sampleTable s.samples = some arrays)
    (stored : SampleBindings s.st arrays)
    (sw : Own.swRows s.st out s.target s.group s.anew s.positions s.symbols = some rows) :
    ∃ f : ClosingFrame,
      Trace batch (.switch (.ordered h samples) b f s)
        ((.ordered h samples, b, f) :: cuts) (out :: outs) rows ∧
      replayClosed batch (.ordered h samples) b f = some out := by
  obtain ⟨fresh, eps, gamma, claim, he, _⟩ :=
    K12Replay.foldD_result firstTree df F row mask es rounds out df' hf
  let f : ClosingFrame := ⟨df'.st, F, fresh, eps, gamma, claim⟩
  have he' : closeRow f row = out := he.symm
  have sw' : Own.swRows s.st (closeRow f row) s.target s.group s.anew s.positions s.symbols =
      some rows := by rw [he']; exact sw
  have step := Trace.step ht hs d d' g i beg G hg hrows hm b hl row hb f s arrays hd stored sw'
  refine ⟨f, ?_, ?_⟩
  · simpa only [he'] using step
  · unfold replayClosed
    rw [next_batch (trace_replay ht).1 hs d d' g i beg G hg hrows hm b hl row hb]
    exact congrArg some he'

/-- Success of the actual insertion exposes its precise row-store mutation. This is the
store-side fact needed to propagate the inherited binding through switchBehind's row loop. -/
theorem addRowS_effect (S : Statement) (g : Nat) (r : Row) (S' : Statement)
    (ha : Tw.L9.addRowS S g r = .ok S') :
    ∃ G, S.groups[g]? = some G ∧
      S' = { S with groups := S.groups.modify g fun G => { G with rows := G.rows.push r } } := by
  unfold Tw.L9.addRowS at ha
  cases hg : S.groups[g]? with
  | none => simp only [hg] at ha; cases ha
  | some G =>
    simp only [hg] at ha
    repeat' first | split at ha | contradiction
    all_goals cases ha; exact ⟨G, rfl, rfl⟩

/-- Legacy exact replay at F_j. Contract 17 uses K12Rel's relational boundary;
this full-history equality remains available for reasoning about the shape. -/
def ReplayAt (batch : RowRef → Option Row) (h : History) (b : BatchFrame) (f : ClosingFrame)
    (old : SingleRows) : Prop := replayClosed batch h b f = some old

theorem replayAt_forms {batch : RowRef → Option Row} {h : History} {b : BatchFrame}
    {f : ClosingFrame} {old : SingleRows} (hr : ReplayAt batch h b f old) :
    (replayClosed batch h b f).map (·.c) = some old.c ∧
      (replayClosed batch h b f).map (·.kept) = some old.kept := by
  rw [hr]
  exact ⟨rfl, rfl⟩

def replayC (batch : RowRef → Option Row) (h : History) (b : BatchFrame) (f : ClosingFrame) : Form :=
  ((replayClosed batch h b f).map (·.c)).getD {}

def replayKept (batch : RowRef → Option Row) (h : History) (b : BatchFrame)
    (f : ClosingFrame) : Array KeptForm :=
  ((replayClosed batch h b f).map (·.kept)).getD #[]

/-- Exact full-history replay, including kept forms. The successful ReplayAt
premise proves both defaults are unreachable; the relational boundary does not require it. -/
theorem replayAt_literal {batch : RowRef → Option Row} {h : History} {b : BatchFrame}
    {f : ClosingFrame} {old : SingleRows} (hr : ReplayAt batch h b f old) :
    replayC batch h b f = old.c ∧ replayKept batch h b f = old.kept := by
  unfold replayC replayKept
  rw [hr]
  exact ⟨rfl, rfl⟩

section Values

open FlashVerify.Lane.Batch.FormRecipe

variable {K : Type} [CommRing K] (ρ : OnBytes.Model.Reading K)

/-- SEND's live answer is only a target: it does not alter FV-1b's seed-derived c recipe. -/
theorem sendRow_values {S : Statement} {L : GroupLayout} {n : Nat} {codes : Codes}
    {s : OracleShape} {o : Nat} {seed : SampleSeed} {answer : Nat} {live : Row} {i first : Nat}
    (hf : Send.form codes s o seed answer = some live) (target : E)
    (hi : L.find o = some i) (hk : L.kept.getD i false = false)
    (hm : L.mainFirst.getD i none = some first)
    (hz : S.rowBits o .main ≤ (seed.z.take (Send.cube codes s).mainBits).length)
    (hn : (seed.z.take (Send.cube codes s).mainBits).length + (L.k - S.rowBits o .main) = n) :
    ∃ places, Send.pad codes s = some places ∧
      RowR ρ S L n { live with target := target }
        (sampleRecipe ρ S L codes s o (seed.z.map ρ.val) (ρ.val seed.beta) answer places first) := by
  obtain ⟨places, hp, hr⟩ := sampleRow_R ρ hf hi hk hm hz hn
  exact ⟨places, hp, hr⟩

/-- The same target update preserves the kept member's seed recipe. -/
theorem sendRow_kept_values {codes : Codes} {s : OracleShape} {o : Nat} {seed : SampleSeed}
    {answer : Nat} {live : Row} (hf : Send.form codes s o seed answer = some live) (target : E) :
    ∃ places, Send.pad codes s = some places ∧
      KeptR ρ o { live with target := target }
        (sampleKeptRecipe ρ codes s o (seed.z.map ρ.val) (ρ.val seed.beta) answer places) := by
  obtain ⟨places, hp, hr⟩ := sampleRow_keptR ρ hf
  exact ⟨places, hp, hr⟩

/-- Use Batch FV-1b for the value side of the structurally replayed c and kept forms.
The RowR/KeptR and RowFits premises are exactly Batch's; they do not establish ExactRows.
In particular, a carried run's d[0] coefficients remain recipe leaves until Batch/K10-C
ties them to d0Bytes. Closing and batching statements may differ after mask reception. -/
theorem replay_values {batch : RowRef → Option Row} {h : History} {b : BatchFrame}
    {f : ClosingFrame} {rows : List Row} {row : GroupRow} {n : Nat}
    (hi : replayRows batch h = some rows) (hb : batchRows b rows = some row)
    (Rs : List (RFE K)) (hr : List.Forall₂ (RowR ρ b.st b.layout n) rows Rs)
    (hfit : ∀ r ∈ rows, RowFits b.st r) (Ks : Nat → List (RFE K))
    (hk : ∀ o, keptWeight (K := K) b.layout o = 1 →
      List.Forall₂ (KeptR ρ o) rows (Ks o)) (hg : f.gamma.length ≤ n) :
    ReadsE ρ (batchRecipeE (ρ.val b.chi) Rs) row.c ∧ Plain row.c n ∧
      ReadsE ρ (closeRecipeE (Closing.read ρ b.chi f.eps f.gamma) Rs) (replayC batch h b f) ∧
      ∀ o, keptWeight (K := K) b.layout o = 1 → ∀ idx,
        keptSum ρ o idx row.kept.toList = (batchRecipeE (ρ.val b.chi) (Ks o)).val idx ∧
        keptSum ρ o idx (replayKept batch h b f).toList =
          (batchRecipeE (ρ.val b.chi) (Ks o)).val idx *
            (ρ.val f.eps * (f.gamma.map fun x => 1 - ρ.val x).prod) := by
  have hv := FlashVerify.Lane.Batch.FormRecipeEq.NonQuietRecipe ρ Rs hb hr hfit Ks hk
    f.shape f.fresh f.eps f.gamma f.claim hg
  have hrb : replayBatch batch h b = some row := by
    unfold replayBatch
    rw [hi]
    exact hb
  have he : ReplayAt batch h b f (closeRow f row) := by
    unfold ReplayAt replayClosed
    rw [hrb]
    rfl
  obtain ⟨hc, hkept⟩ := replayAt_literal he
  refine ⟨hv.1, hv.2.1, ?_, ?_⟩
  · rw [hc]
    exact hv.2.2.1
  · rw [hkept]
    exact hv.2.2.2

end Values

/-- Enc-SW owns the concrete decoder, bounds and serialization size. This named interface
requires the serialized state to decode to this *same* history, not merely its evaluations. -/
structure SerializedAt (Encoded : Type) (decode : Encoded → Option History)
    (batch : RowRef → Option Row) (encoded : Encoded) (b : BatchFrame) (f : ClosingFrame)
    (old : SingleRows) where
  history : History
  decoded : decode encoded = some history
  exactAt : ReplayAt batch history b f old

end FlashVerify.Lane.Prox.K12ReplayFull
