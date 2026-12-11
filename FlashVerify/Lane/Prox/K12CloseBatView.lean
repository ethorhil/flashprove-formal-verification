import FlashVerify.Lane.Prox.K12BehindView

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes VerifiableInference.Desc

noncomputable section

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem got_ok {α : Type} {x : Option α} {a : α} {msg : String}
    (h : First.Close.got msg x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem need_ok {b : Bool} {u : Unit} {msg : String}
    (h : First.Close.need msg b = .ok u) : b = true := by
  cases b with
  | false => cases h
  | true => rfl

structure CloseBatReady (S : Statement) (g : Nat) (e : Fmt.Entry) (r : Fmt.RoundView) where
  input : RunInput
  d : _root_.Desc.Plain.DState Unit
  chi : OnBytes.E
  row : GroupRow
  guard : First.Close.named (Ground.beginRunL S g) = .ok ()
  begin_eq : Ground.beginRunP (First.Close.onSt S) g = some (input, d)
  heard : ((First.Close.heard "BAT" 0 e r).map (·.2)) = .ok chi
  rows : (e.rows == input.rows.size) = true
  batch : Own.batch d.st g input chi = some row

theorem closeBatReady_of_success {S : Statement} {g : Nat} {e : Fmt.Entry}
    {r : Fmt.RoundView} {out : GroupRow × GroupLayout × Statement}
    (h : First.Close.bat S g e r = .ok out) :
    ∃ b : CloseBatReady S g e r, out = (b.row, b.input.layout, b.d.st) := by
  unfold First.Close.bat at h
  obtain ⟨u, hguard, h⟩ := bind_ok h
  obtain ⟨x, hb, h⟩ := bind_ok h
  obtain ⟨chi, hh, h⟩ := bind_ok h
  obtain ⟨u', hrows, h⟩ := bind_ok h
  obtain ⟨row, hc, h⟩ := bind_ok h
  cases u
  cases u'
  exact ⟨⟨x.1, x.2, chi, row, hguard, got_ok hb, hh, need_ok hrows, got_ok hc⟩,
    (Except.ok.inj h).symm⟩

theorem CloseBatReady.success {S : Statement} {g : Nat} {e : Fmt.Entry}
    {r : Fmt.RoundView} (b : CloseBatReady S g e r) :
    First.Close.bat S g e r = .ok (b.row, b.input.layout, b.d.st) := by
  simp only [First.Close.bat, b.guard, b.begin_eq, First.Close.got,
    bind, Except.bind, b.heard, b.rows, First.Close.need, ite_true,
    b.batch, pure, Except.pure]

/-- The literal Close.bat decision transports its complete result, not only
the Own.batch call inside it. -/
theorem CloseBatReady.view {S S' : Statement} {g : Nat} {e : Fmt.Entry}
    {r : Fmt.RoundView} (b : CloseBatReady S g e r)
    (h : statementObs S = statementObs S')
    (hg : ∀ G ∈ S.groups.toList, ∀ r ∈ G.rows.toList, RowShape S r)
    (ho : ∀ o ∈ S.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape S r)
    (hg' : ∀ G ∈ S'.groups.toList, ∀ r ∈ G.rows.toList, RowShape S' r)
    (ho' : ∀ o ∈ S'.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape S' r) :
    ∃ b' : CloseBatReady S' g e r, claimObs b.row = claimObs b'.row ∧
      b.input.layout = b'.input.layout ∧ statementObs b.d.st = statementObs b'.d.st := by
  have hd : dstateObs (First.Close.onSt S) = dstateObs (First.Close.onSt S') :=
    Prod.ext h rfl
  have hb := beginRun_view hd g
  rw [b.begin_eq] at hb
  cases hx : Ground.beginRunP (First.Close.onSt S') g with
  | none => simp only [hx, Option.map_none, Option.map_some] at hb; cases hb
  | some x =>
    simp only [hx, Option.map_some, Option.some.injEq] at hb
    have hinput := congrArg Prod.fst hb
    have hL : b.input.layout = x.1.layout := congrArg Prod.fst hinput
    have hr : b.input.rows.toList.map rowObs = x.1.rows.toList.map rowObs :=
      congrArg Prod.snd hinput
    have hst : statementObs b.d.st = statementObs x.2.st :=
      congrArg (fun x => x.2.1) hb
    have hf := beginRun_input_shapes b.begin_eq hg ho
    have hf' := beginRun_input_shapes hx hg' ho'
    have hbatch : (Own.batch b.d.st g b.input b.chi).map claimObs =
        (Own.batch x.2.st g x.1 b.chi).map claimObs := by
      have eta : b.input = ⟨x.1.layout, b.input.rows⟩ := by rw [← hL]
      rw [eta]
      exact batch_view (frontStatement_congr hst) g x.1.layout b.chi hr hf hf'
    rw [b.batch] at hbatch
    cases hc : Own.batch x.2.st g x.1 b.chi with
    | none => simp only [hc, Option.map_none, Option.map_some] at hbatch; cases hbatch
    | some row =>
      simp only [hc, Option.map_some, Option.some.injEq] at hbatch
      have hsize : b.input.rows.size = x.1.rows.size := by
        simpa only [List.length_map, Array.length_toList] using congrArg List.length hr
      refine ⟨⟨x.1, x.2, b.chi, row, ?_, hx, b.heard, ?_, hc⟩, hbatch, hL, hst⟩
      · rw [← beginRunL_view h]
        exact b.guard
      · rw [← hsize]
        exact b.rows

def batResultObs (x : (GroupRow × GroupLayout) × H2K.PS) :=
  ((claimObs x.1.1, x.1.2), psObs x.2)

/-- Lift the complete closing decision through the PS round bookkeeping. -/
theorem batE_view {s s' : H2K.PS} (h : psObs s = psObs s') (g : Nat)
    (hg : ∀ G ∈ s.d.st.groups.toList, ∀ r ∈ G.rows.toList, RowShape s.d.st r)
    (ho : ∀ o ∈ s.d.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape s.d.st r)
    (hg' : ∀ G ∈ s'.d.st.groups.toList, ∀ r ∈ G.rows.toList, RowShape s'.d.st r)
    (ho' : ∀ o ∈ s'.d.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape s'.d.st r)
    {out : (GroupRow × GroupLayout) × H2K.PS} (hy : H2K.batE g s = .ok out) :
    ∃ out', H2K.batE g s' = .ok out' ∧ batResultObs out = batResultObs out' := by
  have hm := congrArg (fun x => x.2.1) h
  have he := congrArg H2K.PS.entries hm
  have hr := congrArg H2K.PS.rounds hm
  dsimp only [psObs] at he hr
  unfold H2K.batE at hy ⊢
  rw [← he, ← hr]
  split at hy
  · rename_i e es r rs hes hrs
    obtain ⟨u, hu, hy⟩ := bind_ok hy
    obtain ⟨x, hx, hy⟩ := bind_ok hy
    have hx' : First.Close.bat s.d.st g e r = .ok x := by
      cases hh : First.Close.bat s.d.st g e r with
      | error err => simp only [hh, Except.mapError] at hx; cases hx
      | ok val => simp only [hh, Except.mapError, Except.ok.injEq] at hx; exact hx ▸ rfl
    obtain ⟨b, rfl⟩ := closeBatReady_of_success hx'
    obtain ⟨b', hrow, hL, hs⟩ := b.view (psObs_statement h) hg ho hg' ho'
    have hneed : H2K.need "bat (o1): a count of rows is owed" s'.owed.isNone = .ok u := by
      rw [← psObs_owed h]
      exact hu
    rw [hneed, b'.success]
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure]
    simp only [pure, Except.pure, Except.ok.injEq] at hy
    subst out
    refine ⟨_, rfl, Prod.ext (Prod.ext hrow hL) ?_⟩
    have hd := congrArg (fun x => x.1.2) h
    exact Prod.ext (Prod.ext hs hd)
      (Prod.ext (congrArg (fun z => { z with entries := es, rounds := rs, last := some e, asked := true }) hm) (congrArg (fun x => x.2.2) h))
  · cases hy

/-- Recover the concrete maker equations from the PS wrapper, so output
validity is a theorem of the actual checkpoint. -/
theorem batE_checkpoint {s : H2K.PS} {g : Nat}
    {out : (GroupRow × GroupLayout) × H2K.PS} (h : H2K.batE g s = .ok out) :
    ∃ (e : Fmt.Entry) (r : Fmt.RoundView) (b : CloseBatReady s.d.st g e r),
      out.1.1 = b.row ∧ out.1.2 = b.input.layout ∧ out.2.d.st = b.d.st := by
  unfold H2K.batE at h
  split at h
  · rename_i e es r rs he hr
    obtain ⟨u, _, h⟩ := bind_ok h
    obtain ⟨x, hx, h⟩ := bind_ok h
    have hx' : First.Close.bat s.d.st g e r = .ok x := by
      cases hh : First.Close.bat s.d.st g e r with
      | error err => simp only [hh, Except.mapError] at hx; cases hx
      | ok val => simp only [hh, Except.mapError, Except.ok.injEq] at hx; exact hx ▸ rfl
    obtain ⟨b, rfl⟩ := closeBatReady_of_success hx'
    cases h
    exact ⟨e, r, b, rfl, rfl, rfl⟩
  · cases h

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
