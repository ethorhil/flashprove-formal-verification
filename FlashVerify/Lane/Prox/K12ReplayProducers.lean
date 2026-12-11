import FlashVerify.Lane.Prox.K12ReplayPath

/-! First-chain producer effects needed before the guarded K12 extraction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12ReplayProducers

open OnBytes OnBytes.Model VerifiableInference.Desc K12ReplayFull K12ReplayStore K12ReplayPath

theorem there_ok {A : Type} {v : Option A} {a : A} (name : String)
    (h : K9.there name v = .ok a) : v = some a := by
  cases v <;> simp_all only [K9.there, Except.ok.injEq, reduceCtorEq]

theorem bindings_takeMaskP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (o index : Nat)
    (hr : Ground.takeMaskP d o = some (index, d')) : StoreBindings env d'.st gs ss := by
  unfold Ground.takeMaskP at hr
  split at hr
  · obtain ⟨ledger, _, he⟩ := Option.map_eq_some_iff.mp hr
    cases he
    apply hb.transport
    · intro g; rfl
    · intro j
      simp only [oracleRows, Array.getElem?_modify]
      split <;> cases d.st.oracles[j]? <;> rfl
  · cases hr

theorem bindings_takeN {env : Env} {L : Type} (o n : Nat)
    (d d' : _root_.Desc.Plain.DState L) (acc indices : List Nat) {gs ss : Store}
    (hb : StoreBindings env d.st gs ss)
    (hr : K9.takeN o n d acc = .ok (indices, d')) : StoreBindings env d'.st gs ss := by
  induction n generalizing d acc with
  | zero => cases hr; exact hb
  | succ n ih =>
    obtain ⟨pair, ht, hr⟩ := bind_ok hr
    rcases pair with ⟨index, d1⟩
    exact ih d1 _ (bindings_takeMaskP hb o index (there_ok _ ht)) hr

/-- The door producer's mask allocations preserve all row/sample coefficient bindings. -/
theorem bindings_asRow {env : Env} {gs ss : Store}
    (R : ReqRows) (frame : ReqFrame) (q : K9.Equation)
    (d d' : _root_.Desc.Plain.DState Unit) (row : Row)
    (hb : StoreBindings env d.st gs ss)
    (hr : K9.asRow R frame q d = .ok (row, d')) : StoreBindings env d'.st gs ss := by
  unfold K9.asRow at hr
  obtain ⟨made, _, hr⟩ := bind_ok hr
  split at hr
  · cases hr; exact hb
  · obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨_, _, hr⟩ := bind_ok hr
    obtain ⟨o, _, hr⟩ := bind_ok hr
    obtain ⟨pair, ht, hr⟩ := bind_ok hr
    rcases pair with ⟨indices, d1⟩
    obtain ⟨_, _, he⟩ := bind_ok hr
    cases he
    exact bindings_takeN o q.onMasks.size d d1 [] indices hb ht

/-- Ground's insertion supplies the destination lookup; the caller does not assume it. -/
theorem bindings_addRowP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (g : Nat) (row : Row)
    (recipe : History) (hc : replayRows env recipe = some [row])
    (hr : Ground.addRowP d g row = some d') :
    StoreBindings env d'.st (put gs g (.append (gs g) recipe)) ss := by
  unfold Ground.addRowP at hr
  split at hr
  · rename_i hok
    cases hr
    cases hg : d.st.groups[g]? with
    | none => simp only [Ground.ok, Ground.rowL, hg, Option.isSome_none,
        List.all_cons, Bool.false_and] at hok; cases hok
    | some G =>
      exact bindings_withRows hb g G hg recipe [row] hc
  · cases hr

/-- Successful whole K9 door: reconstruct its row, preserve mask provenance, append its recipe. -/
theorem door_bindings {env : Env} {gs ss : Store} {L : LinkCtx} {F : Fork}
    (owed : K9.RowsOwed) (laid : Option Nat) (d : _root_.Desc.Plain.DState Unit)
    (out : K9.Out Unit) (hb : StoreBindings env d.st gs ss)
    (hr : K9.door owed laid L F d = .ok out) :
    ∃ (q : K9.Equation), StoreBindings env out.d.st
      (put gs L.check.group (.append (gs L.check.group)
        (.base [.door L.check.rows L.check.frame q d]))) ss := by
  unfold K9.door at hr
  obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨equation, _, hr⟩ := bind_ok hr
  iterate 3 obtain ⟨_, _, hr⟩ := bind_ok hr
  obtain ⟨pair, hrow, hr⟩ := bind_ok hr
  rcases pair with ⟨row, d1⟩
  obtain ⟨d2, hadd, he⟩ := bind_ok hr
  cases he
  have hb' := bindings_asRow L.check.rows L.check.frame equation.1 d d1 row hb hrow
  exact ⟨equation.1, bindings_addRowP hb' L.check.group row _
    (replay_door env L.check.rows L.check.frame equation.1 d d1 row hrow) (there_ok _ hadd)⟩

theorem bindings_joinP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (g o : Nat) (kept : Bool)
    (hr : Ground.joinP d g o kept = some d') : StoreBindings env d'.st gs ss := by
  unfold Ground.joinP at hr
  split at hr
  · obtain ⟨G, _, he⟩ := Option.map_eq_some_iff.mp hr
    cases he
    apply hb.transport
    · intro j
      simp only [groupRows, OnBytes.Slice.withMessageInGroup, Array.getElem?_modify]
      split <;> cases d.st.groups[j]? <;> rfl
    · intro j
      simp only [oracleRows, OnBytes.Slice.withMessageInGroup, Array.getElem?_modify]
      split <;> cases d.st.oracles[j]? <;> rfl
  · cases hr

theorem bindings_closeLedgerP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (o : Nat)
    (hr : Ground.closeLedgerP d o = some d') : StoreBindings env d'.st gs ss := by
  unfold Ground.closeLedgerP at hr
  split at hr
  · cases hr
    exact bindings_closeLedgers hb [o]
  · cases hr

theorem addRowsFrom_effect {L : Type} (g : Nat) (rows : List Row)
    (d d' : _root_.Desc.Plain.DState L)
    (hr : Ground.addRowsFrom g rows d = some d') :
    d'.st = OnBytes.Slice.withRows d.st g rows := by
  induction rows generalizing d with
  | nil => cases hr; rfl
  | cons row rows ih =>
    obtain ⟨d1, hi, hr⟩ := Option.bind_eq_some_iff.mp hr
    unfold Ground.addRowP at hi
    split at hi
    · cases hi
      exact ih _ hr
    · cases hi

theorem bindings_addRowsP {env : Env} {L : Type}
    {d d' : _root_.Desc.Plain.DState L} {gs ss : Store}
    (hb : StoreBindings env d.st gs ss) (g : Nat) (rows : List Row)
    (recipe : History) (hc : replayRows env recipe = some rows)
    (hr : Ground.addRowsP d g rows = some d') :
    StoreBindings env d'.st (put gs g (.append (gs g) recipe)) ss := by
  unfold Ground.addRowsP at hr
  split at hr
  · rename_i hok
    rw [addRowsFrom_effect g rows d d' hr]
    cases hg : d.st.groups[g]? with
    | none => simp only [Ground.ok, Ground.rowsL, hg, Option.isSome_none,
        List.all_cons, Bool.false_and] at hok; cases hok
    | some G => exact bindings_withRows hb g G hg recipe rows hc
  · cases hr

/-- The K2 implementations use the plain-ground adapters; they are not L9's switch text. -/
theorem bindings_joinG {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g o : Nat) (kept : Bool)
    (hr : Tw.K2.joinG S g o kept = .ok S') : StoreBindings env S' gs ss := by
  unfold Tw.K2.joinG at hr
  split at hr
  · cases hr
    exact bindings_joinP hb g o kept (by assumption)
  · cases hr

theorem bindings_closeLedgerG {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (o : Nat)
    (hr : Tw.K2.closeLedgerG S o = .ok S') : StoreBindings env S' gs ss := by
  unfold Tw.K2.closeLedgerG at hr
  split at hr
  · cases hr
    exact bindings_closeLedgerP hb o (by assumption)
  · cases hr

theorem bindings_joinsG {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (ps : List (Nat × Bool))
    (hr : ps.foldlM (fun S p => Tw.K2.joinG S g p.1 p.2) S = .ok S') :
    StoreBindings env S' gs ss := by
  induction ps generalizing S with
  | nil => cases hr; exact hb
  | cons p ps ih =>
    obtain ⟨S1, hj, hr⟩ := bind_ok hr
    exact ih (bindings_joinG hb g p.1 p.2 hj) hr

theorem bindings_keptJoinsG {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (ps : List (Nat × KeptTarget))
    (hr : ps.foldlM (fun S p => Tw.K2.joinG S g p.1 p.2.keptAgain) S = .ok S') :
    StoreBindings env S' gs ss := by
  induction ps generalizing S with
  | nil => cases hr; exact hb
  | cons p ps ih =>
    obtain ⟨S1, hj, hr⟩ := bind_ok hr
    exact ih (bindings_joinG hb g p.1 p.2.keptAgain hj) hr

theorem bindings_addRowsG {env : Env} {S S' : Statement} {gs ss : Store}
    (hb : StoreBindings env S gs ss) (g : Nat) (rows : List Row)
    (recipe : History) (hc : replayRows env recipe = some rows)
    (hr : Tw.K2.addRowsG S g rows = .ok S') :
    StoreBindings env S' (put gs g (.append (gs g) recipe)) ss := by
  unfold Tw.K2.addRowsG at hr
  split at hr
  · cases hr
    exact bindings_addRowsP hb g rows recipe hc (by assumption)
  · cases hr

end FlashVerify.Lane.Prox.K12ReplayProducers
