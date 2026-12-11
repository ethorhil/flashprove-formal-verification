import FlashVerify.Lane.Prox.K12ReplayStore

/-!
Extraction through actual closing and guarded K12 decisions. The initial store relation is
explicit: this module must not turn it into a claim about the first chain's entry producers.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayPath

open OnBytes VerifiableInference.Desc K12ReplayFull K12ReplayStore

theorem bind_ok {A B : Type} {v : Except String A} {k : A → Except String B} {b : B}
    (h : (v >>= k) = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem map_ok {A B : Type} {v : Except String A} {k : A → B} {b : B}
    (h : v.map k = .ok b) : ∃ a, v = .ok a ∧ k a = b := by
  cases v with
  | error e => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

theorem mapError_ok {A : Type} {f : String → String} {v : Except String A} {a : A}
    (h : v.mapError f = .ok a) : v = .ok a := by
  cases v <;> simp_all only [Except.mapError, Except.ok.injEq, reduceCtorEq]

theorem toOption_some {A : Type} {v : Except String A} {a : A}
    (h : v.toOption = some a) : v = .ok a := by
  cases v <;> simp_all only [Except.toOption, Option.some.injEq, reduceCtorEq]

theorem opt_ok {A : Type} {v : Option A} {a : A} (name : String)
    (h : H2K.opt name v = .ok a) : v = some a := by
  cases v <;> simp_all only [H2K.opt, Except.ok.injEq, reduceCtorEq]

/-- Appending an empty group does not introduce a new coefficient leaf. -/
theorem bindings_newGroupP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (code maskCode g : Nat)
    (hr : Ground.newGroupP d code maskCode = some (g, d')) :
    StoreBindings env d'.st gs ss := by
  unfold Ground.newGroupP at hr
  split at hr
  · cases hr
    apply hb.transport
    · intro j
      unfold groupRows
      by_cases hj : j < d.st.groups.size
      · simp only [Ground.withGroup, Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
      · have he : d.st.groups[j]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hj)
        simp only [Ground.withGroup, Array.getElem?_push, he, Option.map_none,
          Option.getD_none]
        split <;> rfl
    · intro o; rfl
  · cases hr

/-- The entire BAT wrapper supplies its own history and chi, not an ExactRows premise. -/
theorem bat_replay {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (e : Fmt.Entry) (r : Fmt.RoundView)
    (row : GroupRow) (layout : GroupLayout)
    (hr : First.Close.bat S g e r = .ok (row, layout, S')) :
    ∃ (h : History) (b : BatchFrame) (gs' : Store),
      b.layout = layout ∧ replayBatch env h b = some row ∧
      StoreBindings env S' gs' ss := by
  unfold First.Close.bat at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨pair, hbeg, hr⟩ := bind_ok hr
  rcases pair with ⟨input, d⟩
  dsimp only at hr
  obtain ⟨chi, _, hr⟩ := bind_ok hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨out, hbat, he⟩ := bind_ok hr
  cases he
  have beg := got_some _ _ _ hbeg
  have bat := got_some _ _ _ hbat
  obtain ⟨G, hg, _, hi⟩ := beginRun_result (First.Close.onSt S) d g input beg
  change input.rows = OnBytes.Slice.runRows S G at hi
  refine ⟨inputHistory gs ss g G, ⟨d.st, g, _, chi⟩, put gs g empty, rfl, ?_,
    bindings_beginRunP hb g _ beg⟩
  unfold replayBatch
  rw [inputHistory_replay hb g G hg, ← hi]
  simpa only [batchRows, Array.toArray_toList] using bat

/-- A complete closing of a first-chain link, including both upstream BAT and FOLD. -/
theorem closing_replay {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (P : First.Close.Plan) (g : Nat) (mask : Option Nat)
    (rs : List Fmt.RoundView) (out : SingleRows)
    (hr : First.Close.closing P S g mask rs = .ok (out, S')) :
    ∃ (h : History) (b : BatchFrame) (f : ClosingFrame) (gs' : Store),
      ReplayAt env h b f out ∧ StoreBindings env S' gs' ss := by
  unfold First.Close.closing at hr
  split at hr
  · obtain ⟨_, hm, hr⟩ := bind_ok hr
    obtain ⟨value, hbat, hr⟩ := bind_ok hr
    rcases value with ⟨row, layout, S1⟩
    dsimp only at hr
    obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨h, b, gs', _, hrow, hstore⟩ := bat_replay hb g _ _ row layout hbat
    unfold First.Close.fold at hr
    obtain ⟨pair, hf, he⟩ := map_ok hr
    rcases pair with ⟨single, d⟩
    cases he
    obtain ⟨f, hc⟩ := close_of_foldD hrow 0 (First.Close.onSt S1) d _ _ _ _ single hf
    exact ⟨h, b, f, gs', hc, bindings_foldD 0 _ _ hstore _ _ _ _ _ _ hf⟩
  · cases hr

/-- This theorem reads a successful K10 outer decision, rather than an assumed primitive trace. -/
theorem closeFrame_replay {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (owed : Option Nat) (frame frame' : ReqFrame)
    (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (hr : First.Close.closeFrame owed frame S es rs = .ok (frame', S')) :
    ∃ (h : History) (b : BatchFrame) (f : ClosingFrame) (gs' : Store),
      ReplayAt env h b f frame'.rows ∧ StoreBindings env S' gs' ss := by
  unfold First.Close.closeFrame at hr
  repeat' first
    | ((try dsimp only [bind, Except.bind, pure, Except.pure, First.Close.need] at hr);
        split at hr)
    | contradiction
  all_goals
    cases hr
    apply closing_replay hb
    assumption

/-! ## Whole K12 primitive wrappers -/

theorem batE_replay {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (g : Nat)
    (result : (GroupRow × GroupLayout) × H2K.PS)
    (hr : H2K.batE g s = .ok result) :
    ∃ (h : History) (b : BatchFrame) (gs' : Store),
      replayBatch env h b = some result.1.1 ∧
      StoreBindings env result.2.d.st gs' ss := by
  unfold H2K.batE at hr
  split at hr
  · obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨value, hv, he⟩ := bind_ok hr
    cases he
    obtain ⟨h, b, gs', _, hc, hs⟩ := bat_replay hb g _ _ _ _ (mapError_ok hv)
    exact ⟨h, b, gs', hc, hs⟩
  · cases hr

theorem foldE_replay {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (h : History) (b : BatchFrame)
    (F : FoldShape) (row : GroupRow) (mask : Option Nat)
    (hc : replayBatch env h b = some row) (out : SingleRows) (s' : H2K.PS)
    (hr : H2K.foldE F row mask s = .ok (out, s')) :
    ∃ f : ClosingFrame, ReplayAt env h b f out ∧ StoreBindings env s'.d.st gs ss := by
  unfold H2K.foldE at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨pair, hf, he⟩ := bind_ok hr
  rcases pair with ⟨closedRow, d⟩
  cases he
  have hf := mapError_ok hf
  obtain ⟨f, hc'⟩ := close_of_foldD hc s.p.firstTree s.d d F mask _ _ closedRow hf
  exact ⟨f, hc', bindings_foldD _ _ _ hb _ _ _ _ _ _ hf⟩

theorem newGroupE_bindings {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (code maskCode g : Nat) (s' : H2K.PS)
    (hr : H2K.newGroupE code maskCode s = .ok (g, s')) :
    StoreBindings env s'.d.st gs ss := by
  obtain ⟨pair, hn, he⟩ := map_ok hr
  rcases pair with ⟨g', d⟩
  cases he
  exact bindings_newGroupP hb code maskCode g' (opt_ok _ hn)

/-- All SEND sample recipes and the switch row append are extracted inside switchE. -/
theorem switchE_bindings {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (hs : Seeded ss)
    (h : History) (b : BatchFrame) (f : ClosingFrame) (old : SingleRows)
    (hc : ReplayAt env h b f old) (T : SwitchTarget) (dest : Nat)
    (others : Array OracleNotice) (th : Bool) (result : (Switched × E) × H2K.PS)
    (hr : H2K.switchE old T dest others th s = .ok result) :
    ∃ gs' ss', StoreBindings env result.2.d.st gs' ss' ∧ Seeded ss' := by
  unfold H2K.switchE at hr
  split at hr
  · iterate 9 obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨sent, hsend, hr⟩ := bind_ok hr
    rcases sent with ⟨ids, zs, betas, took, d2⟩
    dsimp only at hr
    split at hr
    · simp only [pure, Except.pure, bind, Except.bind] at hr
      obtain ⟨out, hout, he⟩ := bind_ok hr
      cases he
      have hsend := opt_ok _ hsend
      obtain ⟨ss', hb', hs'⟩ := seeded_sendP s.p false s.d _ _ _ _ hsend hb hs
      obtain ⟨_, gs', _, hb'', _⟩ :=
        switchBehind_bindings _ out (mapError_ok hout) hb' hs' h b f hc
      exact ⟨gs', ss', hb'', hs'⟩
    · cases hr
  · cases hr

/-- beginRunE reads the ordered resolver before clearing the group's row store. -/
theorem beginRunE_replay {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (g : Nat) (i : RunInput) (s' : H2K.PS)
    (hr : H2K.beginRunE g s = .ok (i, s')) :
    ∃ h : History, replayRows env h = some i.rows.toList ∧
      StoreBindings env s'.d.st (put gs g empty) ss := by
  obtain ⟨pair, hi, he⟩ := map_ok hr
  rcases pair with ⟨i', d⟩
  cases he
  have hi := opt_ok _ hi
  obtain ⟨G, hg, _, hir⟩ := beginRun_result s.d d g i' hi
  exact ⟨inputHistory gs ss g G, by rw [hir]; exact inputHistory_replay hb g G hg,
    bindings_beginRunP hb g i' hi⟩

theorem askOwedE_st (s s' : H2K.PS) (rows : Nat)
    (hr : H2K.askOwedE rows s = .ok s') : s'.d = s.d := by
  unfold H2K.askOwedE at hr
  split at hr
  · split at hr
    · cases hr; rfl
    · cases hr
  · cases hr

/-- Exact next batching from the actual csTest wrapper, with no next-input tie hypothesis. -/
theorem behind_replay {env : Env} {gs ss : Store} (s : H2K.PS)
    (hb : StoreBindings env s.d.st gs ss) (out : Switched) (theta : E) (dest : Nat)
    (result : (Switched × GroupRow × GroupLayout) × H2K.PS)
    (hr : Test.csTest { H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) }
      {} (switchTargetStage 0 0 0 0 0) dest #[] s = some result) :
    ∃ (h : History) (b : BatchFrame), replayBatch env h b = some result.1.2.1 ∧
      StoreBindings env result.2.d.st (put gs dest empty) ss := by
  unfold Test.csTest at hr
  dsimp only [H2K.csParts] at hr
  cases hbeg : (H2K.beginRunE dest s).toOption with
  | none => simp only [hbeg] at hr; cases hr
  | some pair =>
    rcases pair with ⟨i, s2⟩
    rw [hbeg] at hr
    dsimp only at hr
    cases ha : (H2K.askOwedE i.rows.size s2).toOption with
    | none => rw [ha] at hr; cases hr
    | some s3 =>
      rw [ha] at hr
      dsimp only at hr
      cases hbat : Own.batch s3.d.st dest i theta with
      | none => rw [hbat] at hr; cases hr
      | some row =>
        rw [hbat] at hr
        cases hr
        obtain ⟨h, hi, hb'⟩ := beginRunE_replay s hb dest i s2 (toOption_some hbeg)
        have hd := askOwedE_st s2 s3 i.rows.size (toOption_some ha)
        refine ⟨h, ⟨s3.d.st, dest, i.layout, theta⟩, ?_, ?_⟩
        · unfold replayBatch
          rw [hi]
          simpa only [batchRows, Array.toArray_toList] using hbat
        · rw [hd]; exact hb'

/-! ## Guarded parts and their actual composition -/

open VerifiableInference.Desc.K12

abbrev Cut := History × BatchFrame × ClosingFrame

def FullReplay (env : Env) (cuts : List Cut) (outs : List SingleRows) : Prop :=
  List.Forall₂ (fun cut out => ReplayAt env cut.1 cut.2.1 cut.2.2 out) cuts outs

def PassReplay (env : Env) : Passing → Prop
  | .nothing => True
  | .claim row _ => ∃ h b, replayBatch env h b = some row
  | .single old _ => ∃ h b f, ReplayAt env h b f old
  | .switched _ _ _ => True

def Ready (env : Env) (t : T12) : Prop :=
  (∃ gs ss, StoreBindings env t.st gs ss ∧ Seeded ss) ∧ PassReplay env t.pass

theorem back_state (t : T12) (s : H2K.PS) (pass : Passing) (mask : Option Nat)
    (t' : T12) (hr : back t s pass mask = .ok t') :
    t'.st = s.d.st ∧ t'.pass = pass := by
  unfold back at hr
  obtain ⟨_, _, he⟩ := bind_ok hr
  cases he
  exact ⟨rfl, rfl⟩

theorem named_ok {A : Type} {v : Option A} {a : A} (name : String)
    (h : VerifiableInference.Desc.named name v = .ok a) : v = some a := by
  cases v <;> simp_all only [VerifiableInference.Desc.named, Except.ok.injEq, reduceCtorEq]

theorem ranged_result (x : K12.Part T12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hr : (ranged cut x).decide t rs cols = .ok t') : x.decide t rs cols = .ok t' := by
  exact (bind_ok hr).choose_spec.2

theorem batJ_ready {env : Env} (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : ∃ gs ss, StoreBindings env t.st gs ss ∧ Seeded ss)
    (hr : (batJ p cut).decide t rs cols = .ok t') : Ready env t' := by
  rcases hb with ⟨gs, ss, hb, hs⟩
  unfold batJ at hr
  dsimp only at hr
  split at hr
  · obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨pair, hbat, hr⟩ := bind_ok hr
    obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨h, b, gs', hc, hb'⟩ := batE_replay (lay p cut none t rs cols) hb t.g pair hbat
    obtain ⟨hst, hpass⟩ := back_state _ _ _ _ _ hr
    constructor
    · rw [hst]; exact ⟨gs', ss, hb', hs⟩
    · rw [hpass]; exact ⟨h, b, hc⟩
  · cases hr

theorem guarded_bat_ready {env : Env} (p : P12) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : ∃ gs ss, StoreBindings env t.st gs ss ∧ Seeded ss)
    (hr : (guardedProximityTestParts.bat p cut).decide t rs cols = .ok t') : Ready env t' := by
  have hr := ranged_result _ cut t t' rs cols hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨mid, hm, hr⟩ := bind_ok hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨_, _, he⟩ := bind_ok hr
  cases he
  exact batJ_ready p cut t _ rs cols hb hm

/-- A guarded fold contributes exactly one complete closing to the history list. -/
theorem guarded_fold_ready {env : Env} (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) (hb : Ready env t)
    (hr : (guardedProximityTestParts.fold p j cur cut).decide t rs cols = .ok t') :
    Ready env t' ∧ ∃ (cut : Cut) (old : SingleRows) (dest : Nat),
      t'.pass = .single old dest ∧ ReplayAt env cut.1 cut.2.1 cut.2.2 old := by
  have hr := ranged_result (foldJ p j cur cut) cut t t' rs cols hr
  rcases hb with ⟨⟨gs, ss, hb, hs⟩, hp⟩
  unfold foldJ at hr
  dsimp only at hr
  split at hr
  · rename_i row layout c n hpass hstage hn
    rw [hpass] at hp
    obtain ⟨h, b, hc⟩ := hp
    obtain ⟨pair, hf, hr⟩ := bind_ok hr
    obtain ⟨next, hg, hr⟩ := bind_ok hr
    obtain ⟨f, hc', hb'⟩ := foldE_replay (lay p cut none t rs cols) hb h b _ row _ hc _ _ hf
    have hb'' := newGroupE_bindings pair.2 hb' n.1 n.2 next.1 next.2 hg
    obtain ⟨hst, hpass'⟩ := back_state _ _ _ _ _ hr
    refine ⟨⟨?_, ?_⟩, (h, b, f), pair.1, next.1, hpass', hc'⟩
    · rw [hst]; exact ⟨gs, ss, hb'', hs⟩
    · rw [hpass']; exact ⟨h, b, f, hc'⟩
  · cases hr

theorem guarded_switch_ready {env : Env} (p : P12) (j : Nat)
    (cur next : Fmt.M1.Stage) (last : Bool) (cut : List Fmt.DeclaredRound)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : Ready env t)
    (hr : (guardedProximityTestParts.switch p j cur next last cut).decide t rs cols = .ok t') :
    Ready env t' := by
  have hr := ranged_result (switchJ p j cur next last cut) cut t t' rs cols hr
  rcases hb with ⟨⟨gs, ss, hb, hs⟩, hp⟩
  unfold switchJ at hr
  dsimp only at hr
  split at hr
  · rename_i old dest n hpass hstage
    rw [hpass] at hp
    obtain ⟨h, b, f, hc⟩ := hp
    obtain ⟨pair, hsw, hr⟩ := bind_ok hr
    obtain ⟨gs', ss', hb', hs'⟩ := switchE_bindings (lay p cut none t rs cols)
      hb hs h b f old hc _ dest _ true pair hsw
    obtain ⟨hst, hpass'⟩ := back_state _ _ _ _ _ hr
    constructor
    · rw [hst]; exact ⟨gs', ss', hb', hs'⟩
    · rw [hpass']; trivial
  · cases hr

theorem behindJ_ready {env : Env} (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64))) (hb : Ready env t)
    (hr : (behindJ p j next cut).decide t rs cols = .ok t') : Ready env t' := by
  rcases hb with ⟨⟨gs, ss, hb, hs⟩, _⟩
  unfold behindJ at hr
  dsimp only at hr
  split at hr
  · rename_i out theta dest hpass
    obtain ⟨pair, hcs, hr⟩ := bind_ok hr
    have hcs := named_ok _ hcs
    obtain ⟨h, b, hc, hb'⟩ := behind_replay
      (lay p [] (cut.getLast?.map (·.entry)) t rs cols) hb out theta dest pair hcs
    obtain ⟨hst, hpass'⟩ := back_state _ _ _ _ _ hr
    constructor
    · rw [hst]; exact ⟨_, ss, hb', hs⟩
    · rw [hpass']; exact ⟨h, b, hc⟩
  · cases hr

theorem asks_state {Cl : Type} (name : String) (place : Place) (ok : T12 → Bool)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hr : (asks name place ok : Block T12 Cl).decide t rs cols = .ok t') : t' = t := by
  obtain ⟨_, _, he⟩ := map_ok hr
  exact he.symm

theorem base_input (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t t' : T12) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (hr : (guardedProximityTestParts.base p j cur cut).decide t rs cols = .ok t') :
    ∃ row layout, t.pass = .claim row layout := by
  have hr := ranged_result (baseJ5 p j cur cut) cut t t' rs cols hr
  unfold baseJ5 at hr
  dsimp only at hr
  split at hr
  · exact ⟨_, _, by assumption⟩
  · cases hr

/-- Terminal theta batching immediately before the actual guarded BASE. -/
def TerminalReplay (env : Env) (p : P12) (j : Nat) (cur : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (final : T12) : Prop :=
  ∃ (before : T12) (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (row : GroupRow) (layout : GroupLayout) (h : History) (b : BatchFrame),
    before.pass = .claim row layout ∧ replayBatch env h b = some row ∧
    (guardedProximityTestParts.base p j cur cut).decide before rs cols = .ok final

/-- Actual outer stage decisions supply the entire list of internal closing histories. The
length is the number of nonterminal stages. Every ordered switch draw remains in its history. -/
theorem stages_replay {env : Env} {Cl : Type} (p : P12) (rest : List Fmt.M1.Stage) :
    ∀ (j : Nat) (cur : Fmt.M1.Stage) (laid : Laid) (t t' : T12)
      (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64))),
      Ready env t →
      (stagesFrom guardedProximityTestParts p j cur rest laid : Block T12 Cl).decide
        t rs cols = .ok t' →
      ∃ (cuts : List Cut) (outs : List SingleRows) (last : Fmt.M1.Stage)
        (cut : List Fmt.DeclaredRound),
        cuts.length = rest.length ∧ FullReplay env cuts outs ∧
        TerminalReplay env p (j + rest.length) last cut t' := by
  induction rest with
  | nil =>
    intro j cur laid t t' rs cols hb hr
    obtain ⟨row, layout, hp⟩ := base_input p j cur _ t t' rs cols hr
    have hc := hb.2
    rw [hp] at hc
    obtain ⟨h, b, hc⟩ := hc
    refine ⟨[], [], cur, laid.map (·.1), rfl, .nil,
      t, rs, cols, row, layout, h, b, hp, hc, ?_⟩
    simpa only [stagesFrom, K12.Part.at, Nat.add_zero, List.length_nil] using hr
  | cons next rest ih =>
    intro j cur laid t t' rs cols hb hr
    dsimp only [stagesFrom, Block.andThen, K12.Part.at] at hr
    obtain ⟨tm, hm, ht⟩ := bind_ok hr
    obtain ⟨tb, hbStep, hm⟩ := bind_ok hm
    obtain ⟨ts, hs, hbStep⟩ := bind_ok hbStep
    obtain ⟨tf, hf, hs⟩ := bind_ok hs
    obtain ⟨hfReady, cut, old, dest, _, hc⟩ := guarded_fold_ready p j cur _ t tf _ _ hb hf
    have hsReady := guarded_switch_ready p j cur next rest.isEmpty _ tf ts _ _ hfReady hs
    have hbReady := behindJ_ready p (j+1) next _ ts tb _ _ hsReady hbStep
    have he : tm = tb := asks_state _ _ _ tb tm _ _ hm
    subst tm
    obtain ⟨cuts, outs, last, finalCut, hl, hr, ht⟩ := ih (j+1) next _ tb t' _ _ hbReady ht
    refine ⟨cut :: cuts, old :: outs, last, finalCut, ?_, .cons hc hr, ?_⟩
    · simp only [List.length_cons, hl]
    · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem guarded_front_state (p : P12) (t t' : T12) (rs : List Fmt.RoundView)
    (cols : List (List (Nat × List UInt64)))
    (hr : (guardedProximityTestParts.front p).decide t rs cols = .ok t') : t' = t := by
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨mid, hm, hr⟩ := bind_ok hr
  obtain ⟨_, _, he⟩ := bind_ok hr
  cases he
  unfold frontJ at hm
  dsimp only at hm
  split at hm
  · obtain ⟨_, _, he⟩ := bind_ok hm
    exact (Except.ok.inj he).symm
  · cases hm

/-- Full guarded K12 extraction, from the real outer decision and one incoming store
invariant. There are no per-stage producer, ExactRows, switch-table or replay premises. -/
theorem guarded_replay {env : Env} {Cl : Type} (p : P12) (t t' : T12)
    (rs : List Fmt.RoundView) (cols : List (List (Nat × List UInt64)))
    (hb : ∃ gs ss, StoreBindings env t.st gs ss ∧ Seeded ss)
    (hr : (proximityTestKind guardedProximityTestParts p : Block T12 Cl).decide
      t rs cols = .ok t') :
    ∃ (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage) (cuts : List Cut)
      (outs : List SingleRows) (last : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound),
      p.nums.stages = first :: rest ∧ cuts.length = rest.length ∧ FullReplay env cuts outs ∧
      TerminalReplay env p rest.length last cut t' := by
  unfold proximityTestKind at hr
  split at hr
  · rename_i first rest declared oracles hst hrounds horacles
    dsimp only [Block.andThen, K12.Part.at] at hr
    obtain ⟨tfit, hbefore, hstages⟩ := bind_ok hr
    obtain ⟨tbat, hhead, hfit⟩ := bind_ok hbefore
    obtain ⟨tfront, hfront, hbat⟩ := bind_ok hhead
    have hfront := guarded_front_state p t tfront _ _ hfront
    subst tfront
    have hready := guarded_bat_ready p _ t tbat _ _ hb hbat
    have he : tfit = tbat := asks_state _ _ _ tbat tfit _ _ hfit
    subst tfit
    obtain ⟨cuts, outs, last, cut, hlen, hfull, hterminal⟩ :=
      stages_replay p rest 0 first _ tbat t' _ _ hready hstages
    exact ⟨first, rest, cuts, outs, last, cut, hst, hlen, hfull, by
      simpa only [Nat.zero_add] using hterminal⟩
  · simp only [asks, need, Bool.false_eq_true, ↓reduceIte, Except.map] at hr
    cases hr

/-- A pre-existing first-chain log can be retained verbatim when K12 starts. -/
theorem FullReplay.append {env : Env} {a b : List Cut} {x y : List SingleRows}
    (ha : FullReplay env a x) (hb : FullReplay env b y) : FullReplay env (a ++ b) (x ++ y) := by
  induction ha with
  | nil => exact hb
  | cons hc _ ih => exact .cons hc ih

/-- Every extracted cut has literal c AND kept equality, suitable for the Enc adapter. -/
theorem FullReplay.literal {env : Env} {cuts : List Cut} {outs : List SingleRows}
    (h : FullReplay env cuts outs) :
    List.Forall₂ (fun cut out => replayC env cut.1 cut.2.1 cut.2.2 = out.c ∧
      replayKept env cut.1 cut.2.1 cut.2.2 = out.kept) cuts outs := by
  induction h with
  | nil => exact .nil
  | cons hc _ ih => exact .cons (replayAt_literal hc) ih

/-- The executable block-step interface: rounds and column checks are consumed here. -/
theorem guarded_step_replay {env : Env} {Cl : Type} (firstTree : Nat) (p : P12)
    (t t' : T12) (rs : List Fmt.RoundView) (cols : List OpenedColumn) (took : Nat)
    (hb : ∃ gs ss, StoreBindings env t.st gs ss ∧ Seeded ss)
    (hr : (proximityTestKind guardedProximityTestParts p : Block T12 Cl).step
      firstTree t rs cols = .ok (t', took)) :
    ∃ (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage) (cuts : List Cut)
      (outs : List SingleRows) (last : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound),
      p.nums.stages = first :: rest ∧ cuts.length = rest.length ∧ FullReplay env cuts outs ∧
      TerminalReplay env p rest.length last cut t' := by
  unfold Block.step at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨mid, hd, he⟩ := bind_ok hr
  cases he
  exact guarded_replay p t _ _ _ hb hd

end FlashVerify.Lane.Prox.K12ReplayPath
