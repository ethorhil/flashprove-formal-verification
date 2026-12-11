import FlashVerify.Lane.Prox.K12LiveBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

namespace FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
open OnBytes OnBytes.Means VerifiableInference.Desc

noncomputable section

def psObs (s : H2K.PS) := (dstateObs s.d,
  { s with d := ⟨{}, {}, 0, [], ()⟩, cur := none },
  s.cur.map fun x => (x.1, claimObs x.2.1, x.2.2))

theorem lay_view {t t' : K12.T12} (h : SEquiv t t') (p : K12.P12)
    (cut : List Fmt.DeclaredRound) (last : Option Fmt.Entry)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    psObs (K12.lay p cut last t rs gs) = psObs (K12.lay p cut last t' rs gs) := by
  have hb := congrArg K12.T12.book h.1
  have hr := congrArg K12.T12.roots h.1
  dsimp only at hb hr
  exact Prod.ext (Prod.ext h.2.1 (by simp only [psObs, dstateObs, K12.lay, hb, hr])) rfl

theorem psObs_statement {s s' : H2K.PS} (h : psObs s = psObs s') :
    statementObs s.d.st = statementObs s'.d.st :=
  congrArg (fun x => x.1.1) h

theorem psObs_owed {s s' : H2K.PS} (h : psObs s = psObs s') : s.owed = s'.owed := by
  have hm := congrArg (fun x => x.2.1) h
  have hl := congrArg H2K.PS.last hm
  have ha := congrArg H2K.PS.asked hm
  dsimp only [psObs] at hl ha
  simp only [H2K.PS.owed, hl, ha]

theorem beginRunE_view {s s' : H2K.PS} (h : psObs s = psObs s') (g : Nat) :
    ((H2K.beginRunE g s).toOption.map fun x => (runInputObs x.1, psObs x.2)) =
      ((H2K.beginRunE g s').toOption.map fun x => (runInputObs x.1, psObs x.2)) := by
  have hb := beginRun_view (congrArg Prod.fst h) g
  unfold H2K.beginRunE H2K.opt
  cases hx : Ground.beginRunP s.d g with
  | none =>
    cases hy : Ground.beginRunP s'.d g with
    | none => rfl
    | some y => simp only [hx, hy, Option.map_none, Option.map_some] at hb; cases hb
  | some x =>
    cases hy : Ground.beginRunP s'.d g with
    | none => simp only [hx, hy, Option.map_none, Option.map_some] at hb; cases hb
    | some y =>
      simp only [hx, hy, Option.map_some, Option.some.injEq] at hb
      change some (runInputObs x.1, psObs { s with d := x.2 }) =
        some (runInputObs y.1, psObs { s' with d := y.2 })
      apply congrArg some
      have hi := congrArg Prod.fst hb
      have hd := congrArg Prod.snd hb
      have hm := congrArg Prod.snd h
      exact Prod.ext hi (Prod.ext hd hm)

theorem askOwedE_view {s s' : H2K.PS} (h : psObs s = psObs s') (n : Nat) :
    ((H2K.askOwedE n s).toOption.map psObs) =
      ((H2K.askOwedE n s').toOption.map psObs) := by
  unfold H2K.askOwedE
  rw [psObs_owed h]
  cases s'.owed with
  | none => rfl
  | some k =>
    dsimp only
    split
    · change some (psObs { s with asked := true }) = some (psObs { s' with asked := true })
      apply congrArg some
      have hd := congrArg Prod.fst h
      have hm := congrArg (fun x => x.2.1) h
      have hc := congrArg (fun x => x.2.2) h
      exact Prod.ext hd
        (Prod.ext (congrArg (fun z => { z with asked := true }) hm) hc)
    · rfl

theorem beginRunE_inv {s : H2K.PS} {g : Nat} {input : RunInput} {s' : H2K.PS}
    (h : (H2K.beginRunE g s).toOption = some (input, s')) :
    ∃ d', Ground.beginRunP s.d g = some (input, d') ∧ s' = { s with d := d' } := by
  unfold H2K.beginRunE H2K.opt at h
  cases hb : Ground.beginRunP s.d g with
  | none => simp only [hb, Except.map, Except.toOption] at h; cases h
  | some x =>
    simp only [hb, Except.map, Except.toOption, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨x.2, by rw [← h.1], h.2.symm⟩

theorem askOwedE_inv {s s' : H2K.PS} {n : Nat}
    (h : (H2K.askOwedE n s).toOption = some s') : s' = { s with asked := true } := by
  unfold H2K.askOwedE at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

theorem beginRun_input_shapes {d d' : _root_.Desc.Plain.DState Unit}
    {g : Nat} {input : RunInput} (hb : Ground.beginRunP d g = some (input, d'))
    (hg : ∀ G ∈ d.st.groups.toList, ∀ r ∈ G.rows.toList, RowShape d.st r)
    (ho : ∀ o ∈ d.st.oracles.toList, ∀ r ∈ o.sampleRows.toList, RowShape d.st r) :
    ∀ r ∈ input.rows.toList, RowShape d'.st r := by
  obtain ⟨G, hG, he, hout⟩ := beginRunP_inv hb
  have hr := runRows_forall (P := RowShape d.st) hG hg ho
  rw [he, hout]
  intro r hm
  have hh := hr r hm
  simpa only [RowShape, K12Shape.ShapeOk, begun_tableBits] using hh

/-- The complete csTest used by BEHIND, with the already-completed switch
held exact. Source envelopes come from the input state, not from its output. -/
theorem csBehind_view {t t' : K12.T12} (h : ShapeRel SEquiv t t')
    (p : K12.P12) (cut : List Fmt.DeclaredRound) (out : Switched) (theta : OnBytes.E)
    (dest : Nat) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    let P : Test.CsParts H2K.PS :=
      { H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) }
    let obs := fun x : (Switched × GroupRow × GroupLayout) × H2K.PS =>
      ((x.1.1, claimObs x.1.2.1, x.1.2.2), psObs x.2)
    (Test.csTest P {} (switchTargetStage 0 0 0 0 0) dest #[]
      (K12.lay p [] (cut.getLast?.map (·.entry)) t rs gs)).map obs =
    (Test.csTest P {} (switchTargetStage 0 0 0 0 0) dest #[]
      (K12.lay p [] (cut.getLast?.map (·.entry)) t' rs gs)).map obs := by
  dsimp only
  let s := K12.lay p [] (cut.getLast?.map (·.entry)) t rs gs
  let s' := K12.lay p [] (cut.getLast?.map (·.entry)) t' rs gs
  have hl : psObs s = psObs s' := lay_view h.1 p [] _ rs gs
  have hb := beginRunE_view hl dest
  unfold Test.csTest
  dsimp only [H2K.csParts]
  cases hx : (H2K.beginRunE dest s).toOption with
  | none =>
    cases hy : (H2K.beginRunE dest s').toOption with
    | none => rfl
    | some y => simp only [hx, hy, Option.map_none, Option.map_some] at hb; cases hb
  | some x =>
    cases hy : (H2K.beginRunE dest s').toOption with
    | none => simp only [hx, hy, Option.map_none, Option.map_some] at hb; cases hb
    | some y =>
      simp only [hx, hy, Option.map_some, Option.some.injEq] at hb
      have hi : runInputObs x.1 = runInputObs y.1 := congrArg Prod.fst hb
      have hs : psObs x.2 = psObs y.2 := congrArg Prod.snd hb
      have hL : x.1.layout = y.1.layout := congrArg Prod.fst hi
      have hsize : x.1.rows.size = y.1.rows.size := by
        simpa only [runInputObs, List.length_map, Array.length_toList] using
          congrArg List.length (congrArg Prod.snd hi)
      have ha := askOwedE_view hs x.1.rows.size
      rw [hsize] at ha
      cases hx3 : (H2K.askOwedE y.1.rows.size x.2).toOption with
      | none =>
        cases hy3 : (H2K.askOwedE y.1.rows.size y.2).toOption with
        | none => simp only [s, s', hx, hy, hsize, hx3, hy3, Option.map_none]
        | some b => simp only [hx3, hy3, Option.map_none, Option.map_some] at ha; cases ha
      | some a =>
        cases hy3 : (H2K.askOwedE y.1.rows.size y.2).toOption with
        | none => simp only [hx3, hy3, Option.map_none, Option.map_some] at ha; cases ha
        | some b =>
          have hab : psObs a = psObs b := by simpa only [hx3, hy3, Option.map_some,
            Option.some.injEq] using ha
          obtain ⟨dx, hdx, ex⟩ := beginRunE_inv hx
          obtain ⟨dy, hdy, ey⟩ := beginRunE_inv hy
          have eax := askOwedE_inv hx3
          have eby := askOwedE_inv hy3
          have hsa : ∀ r ∈ x.1.rows.toList, RowShape a.d.st r := by
            rw [eax, ex]
            exact beginRun_input_shapes hdx h.2.1.1.1 h.2.1.1.2.1
          have hsb : ∀ r ∈ y.1.rows.toList, RowShape b.d.st r := by
            rw [eby, ey]
            exact beginRun_input_shapes hdy h.2.2.1.1 h.2.2.1.2.1
          have hbatch : (Own.batch a.d.st dest x.1 theta).map claimObs =
              (Own.batch b.d.st dest y.1 theta).map claimObs := by
            have hxinput : x.1 = ⟨y.1.layout, x.1.rows⟩ := by rw [← hL]
            rw [hxinput]
            exact batch_view (frontStatement_congr (psObs_statement hab)) dest
              y.1.layout theta (congrArg Prod.snd hi) hsa hsb
          simp only [s, s', hx, hy, hsize, hx3, hy3]
          cases hba : Own.batch a.d.st dest x.1 theta with
          | none =>
            cases hbb : Own.batch b.d.st dest y.1 theta with
            | none => rfl
            | some b => simp only [hba, hbb, Option.map_none, Option.map_some] at hbatch; cases hbatch
          | some ra =>
            cases hbb : Own.batch b.d.st dest y.1 theta with
            | none => simp only [hba, hbb, Option.map_none, Option.map_some] at hbatch; cases hbatch
            | some rb =>
              have he : claimObs ra = claimObs rb := by
                simpa only [hba, hbb, Option.map_some, Option.some.injEq] using hbatch
              simp only [hba, hbb, Option.map_some]
              exact congrArg some (Prod.ext (Prod.ext rfl (Prod.ext he hL)) hab)

/-- The real csTest output exposes the same beginRun/batch checkpoint used
by batch_live_invariant. Row-count checking changes no stored data. -/
theorem csBehind_inv (s : H2K.PS) (out : Switched) (theta : OnBytes.E) (dest : Nat)
    {z : (Switched × GroupRow × GroupLayout) × H2K.PS}
    (h : Test.csTest
      ({ H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) } :
        Test.CsParts H2K.PS) {} (switchTargetStage 0 0 0 0 0) dest #[] s = some z) :
    ∃ (input : RunInput) (d' : _root_.Desc.Plain.DState Unit),
      Ground.beginRunP s.d dest = some (input, d') ∧
      Own.batch d'.st dest input theta = some z.1.2.1 ∧
      input.layout = z.1.2.2 ∧ z.2 = { s with d := d', asked := true } := by
  unfold Test.csTest at h
  dsimp only [H2K.csParts] at h
  cases hb : (H2K.beginRunE dest s).toOption with
  | none => simp only [hb] at h; cases h
  | some b =>
    rcases b with ⟨run, s2⟩
    rw [hb] at h
    dsimp only at h
    cases ha : (H2K.askOwedE run.rows.size s2).toOption with
    | none => simp only [ha] at h; cases h
    | some a =>
      rw [ha] at h
      dsimp only at h
      cases hc : Own.batch a.d.st dest run theta with
      | none => simp only [hc] at h; cases h
      | some row =>
        simp only [hc, Option.some.injEq] at h
        subst z
        obtain ⟨d', hd', he⟩ := beginRunE_inv hb
        have hea := askOwedE_inv ha
        refine ⟨run, d', hd', ?_, rfl, ?_⟩
        · simpa only [hea, he] using hc
        · simp only [hea, he]

theorem back_view {t t' : K12.T12} (ht : SEquiv t t')
    {s s' : H2K.PS} (hs : psObs s = psObs s')
    {pass pass' : K12.Passing} (hp : passObs pass = passObs pass')
    (mask : Option Nat) {u : K12.T12} (hu : K12.back t s pass mask = .ok u) :
    ∃ u', K12.back t' s' pass' mask = .ok u' ∧ SEquiv u u' := by
  have hm := congrArg (fun x => x.2.1) hs
  have hr := congrArg H2K.PS.rounds hm
  have he := congrArg H2K.PS.entries hm
  have hd := congrArg (fun x => x.1.2) hs
  have hopen := congrArg (_root_.Desc.Plain.DState.opened) hd
  have hbook := congrArg (_root_.Desc.Plain.DState.book) hd
  have hroots := congrArg (_root_.Desc.Plain.DState.roots) hd
  have hg := congrArg K12.T12.g ht.1
  dsimp only [psObs, dstateObs] at hr he hopen hbook hroots hg
  unfold K12.back need at hu ⊢
  split at hu
  · rename_i hguard
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hu
    subst u
    refine ⟨{ t' with st := s'.d.st, book := s'.d.book, roots := s'.d.roots, pass := pass', mask := mask }, ?_, ?_⟩
    · rw [← hr, ← he, ← hopen, if_pos hguard]
      rfl
    · exact ⟨by simp only [hbook, hroots, hg], psObs_statement hs, hp⟩
  · cases hu

theorem back_fields {t : K12.T12} {s : H2K.PS} {pass : K12.Passing}
    {mask : Option Nat} {u : K12.T12} (h : K12.back t s pass mask = .ok u) :
    u.st = s.d.st ∧ u.pass = pass := by
  unfold K12.back need at h
  split at h
  · simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    cases h
    exact ⟨rfl, rfl⟩
  · cases h

theorem invariant_of_fields {a b : K12.T12} (hs : a.st = b.st) (hp : a.pass = b.pass)
    (h : StateShape a ∧ StateOrder a ∧ StateRows a ∧ StateBounds a) :
    StateShape b ∧ StateOrder b ∧ StateRows b ∧ StateBounds b := by
  simpa only [StateShape, StateOrder, StateRows, StateBounds, hs, hp] using h

private theorem bind_ok {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem named_ok {α : Type} {x : Option α} {a : α} {msg : String}
    (h : named msg x = .ok a) : x = some a := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

open FlashVerify.Contract FlashVerify.Compose

/-- Full BEHIND transport under the common normalized relation. This covers
the actual csTest, row-count guard, beginRun effect, complete batching, back
guard, and preservation of all PlanRel conjuncts. -/
theorem behind_view (ft : Nat) (plan : List Fmt.M1.Stage) (p : K12.P12) (j : Nat)
    (next : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound) (laid : K12.Laid)
    (name : String) (place : Place) :
    Composition.PartTransport ft (PlanRel plan SEquiv)
      ((K12.guardedProximityTestParts.batBehind p j next cut).at name place laid :
        Block K12.T12 Unit) := by
  apply partTransport_of_decide
  intro t t' hr rs gs u hu
  change (K12.behindJ p j next cut).decide t rs gs = .ok u at hu
  change ∃ u', (K12.behindJ p j next cut).decide t' rs gs = .ok u' ∧ _
  unfold K12.behindJ at hu ⊢
  dsimp only at hu ⊢
  cases hp : t.pass with
  | nothing => rw [hp] at hu; cases hu
  | claim r L => rw [hp] at hu; cases hu
  | single r dest => rw [hp] at hu; cases hu
  | switched out theta dest =>
    have he := hr.2.1.1.1.2.2
    rw [hp] at he
    cases hp' : t'.pass <;> simp only [hp', passObs] at he
    case nothing => cases he
    case claim => cases he
    case single => cases he
    case switched out' theta' dest' =>
      obtain ⟨rfl, rfl, rfl⟩ := PassObs.switched.inj he
      rw [hp] at hu
      dsimp only at hu ⊢
      obtain ⟨z, hz, hu⟩ := bind_ok hu
      have hcs := named_ok hz
      have hv := csBehind_view hr.2.1.1 p cut out theta dest rs gs
      dsimp only at hv
      rw [hcs] at hv
      cases hc' : Test.csTest
          ({ H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) } :
            Test.CsParts H2K.PS) {} (switchTargetStage 0 0 0 0 0) dest #[]
          (K12.lay p [] (cut.getLast?.map (·.entry)) t' rs gs) with
      | none => simp only [hc', Option.map_none, Option.map_some] at hv; cases hv
      | some z' =>
        simp only [hc', Option.map_some, Option.some.injEq] at hv
        have hrow := congrArg (fun x => x.1.2.1) hv
        have hL := congrArg (fun x => x.1.2.2) hv
        have hs := congrArg Prod.snd hv
        dsimp only at hrow hL hs
        obtain ⟨u', hu', hview⟩ := back_view hr.2.1.1.1 hs
          (pass := .claim z.1.2.1 z.1.2.2) (pass' := .claim z'.1.2.1 z'.1.2.2)
          (congrArg₂ PassObs.claim hrow hL) _ hu
        have inv {a b : K12.T12} (h : PlanRel plan SEquiv a b)
            {zz : (Switched × GroupRow × GroupLayout) × H2K.PS}
            (hzz : Test.csTest
              ({ H2K.csParts with switch := fun _ _ _ _ _ s => some ((out, theta), s) } :
                Test.CsParts H2K.PS) {} (switchTargetStage 0 0 0 0 0) dest #[]
              (K12.lay p [] (cut.getLast?.map (·.entry)) a rs gs) = some zz)
            {v : K12.T12}
            (hb : K12.back a zz.2 (.claim zz.1.2.1 zz.1.2.2)
              (if p.early then out.others[0]? else none) = .ok v) :
            StateShape v ∧ StateOrder v ∧ StateRows v ∧ StateBounds v := by
          obtain ⟨input, d', hbegin, hbatch, hL, hps⟩ :=
            csBehind_inv _ out theta dest hzz
          have hs := batch_live_invariant h rfl hbegin hbatch
          have hf := back_fields hb
          apply invariant_of_fields (a := { a with st := d'.st, pass := .claim zz.1.2.1 input.layout })
            ?_ ?_ hs
          · simpa only [hps] using hf.1.symm
          · rw [hf.2, hL]
        have hi := inv hr hcs hu
        have hi' := inv (planRel_symm plan hr) hc' hu'
        refine ⟨u', ?_, ?_⟩
        · rw [show named "the batching behind the switch refuses" _ = .ok z' from
            by simp only [hc', named]]
          exact hu'
        · exact ⟨hr.1, ⟨⟨hview, ⟨hi.1, hi.2.1⟩, ⟨hi'.1, hi'.2.1⟩⟩,
            hi.2.2.1, hi'.2.2.1⟩, hi.2.2.2, hi'.2.2.2⟩

end
end FlashVerify.Lane.Prox.K12CoeffIndep.Normalized
