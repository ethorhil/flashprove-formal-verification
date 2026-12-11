import FlashVerify.Lane.Prox.K12ShapeRunSwitch
import FlashVerify.Lane.Prox.K12ShapeCalls

/-! Omission-tolerant envelopes through the entire real K12 stage list.
Each fold, switch and terminal BASE checkpoint is retained. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK

theorem trace_codes {ft : Nat} {d d' : DS} (h : Calls ft d d') :
    d'.st.codes = d.st.codes := by
  induction h with
  | nil _ => rfl
  | cons hc _ ih => exact ih.trans (call_codes _ _ hc)

inductive EnvelopeTrace (p : P12) : List Fmt.M1.Stage → Nat → Fmt.M1.Stage → T12 → T12 → Prop
  | base {j cur t t'} (cut : List Fmt.DeclaredRound) (rs : List Fmt.RoundView) (gs : Gs)
      (row : GroupRow) (L : GroupLayout) (hp : t.pass = .claim row L)
      (env : ClaimEnvelope cur row)
      (guard : ∀ cu, stageAt p j cur = some cu →
        (t.st.codes.base[cu.code]?).any (fun k =>
          Own.formFits (row.c.fixLow [zeroE]) (ceilLog2 k.ell)) = true)
      (run : (baseJ5 p j cur cut).decide t rs gs = .ok t') :
      EnvelopeTrace p [] j cur t t'
  | next {j cur nxt rest t t1 t2 t3 t'}
      (fc sc : List Fmt.DeclaredRound) (fr sr : List Fmt.RoundView) (fg sg : Gs)
      (row : GroupRow) (L : GroupLayout) (hp : t.pass = .claim row L)
      (env : ClaimEnvelope cur row)
      (guard : ∀ cu, stageAt p j cur = some cu → ∀ S, S.codes = t.st.codes →
        Own.foldRowFits S (ioppFoldShape cu L) row = true)
      (c : SwitchCheckpoint p j nxt rest.isEmpty sc t1 t3 sg) (checks : c.Checked)
      (hf : (foldJ p j cur fc).decide t fr fg = .ok t1)
      (hs : (switchJ p j cur nxt rest.isEmpty sc).decide t1 sr sg = .ok t2)
      (hb : (behindJ p (j + 1) nxt sc).decide t2 [] [] = .ok t3)
      (tail : EnvelopeTrace p rest (j + 1) nxt t3 t') :
      EnvelopeTrace p (nxt :: rest) j cur t t'

/-- There is one incoming source/envelope premise, and no per-stage
Safe, no-kept, layout-width or G28 premise. -/
theorem stages_envelope_trace (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (inst : StoredInstance) (hstored : p.nums.stages = storedStages inst) :
    ∀ (rest : List Fmt.M1.Stage) (j : Nat) (cur : Fmt.M1.Stage) (la : Laid)
      (t t' : T12) (rs : List Fmt.RoundView) (gs : Gs) (row : GroupRow) (L : GroupLayout),
      p.nums.stages.drop j = cur :: rest → scheduleOk (cur :: rest) = true →
      t.pass = .claim row L → ClaimEnvelope cur row →
      SourceValid t.st → t.st.codes.lengthsOk = true → codesFit p t.st = true →
      (stagesFrom guardedProximityTestParts p j cur rest la : Blk').decide t rs gs = .ok t' →
      EnvelopeTrace p rest j cur t t'
  | [], j, cur, la, t, t', rs, gs, row, L, hshape, hsch, hp, env, _, _, hcodes, h => by
    have hidx : p.nums.stages[j]? = some cur := by
      have hh := congrArg (fun ss : List Fmt.M1.Stage => ss[0]?) hshape
      change (p.nums.stages.drop j)[0]? = some cur at hh
      rw [List.getElem?_drop, Nat.add_zero] at hh
      exact hh
    have hk : cur.k = 0 := by simpa only [scheduleOk, beq_iff_eq] using hsch
    rw [stagesFrom_last] at h
    exact .base _ rs gs row L hp env
      (fun cu hcu => claimEnvelope_base_guard hidx hcodes hcu hk env)
      (ranged_ok _ _ _ _ _ _ h).1
  | nxt :: rest, j, cur, la, t, t', rs, gs, row, L,
      hshape, hsch, hp, env, hsource, hlengths, hcodes, h => by
    have hidx : p.nums.stages[j]? = some cur := by
      have hh := congrArg (fun ss : List Fmt.M1.Stage => ss[0]?) hshape
      change (p.nums.stages.drop j)[0]? = some cur at hh
      rw [List.getElem?_drop, Nat.add_zero] at hh
      exact hh
    have hidx' : p.nums.stages[j + 1]? = some nxt := by
      have hh := congrArg (fun ss : List Fmt.M1.Stage => ss[1]?) hshape
      change (p.nums.stages.drop j)[1]? = some nxt at hh
      rw [List.getElem?_drop] at hh
      exact hh
    have hm : cur ∈ storedStages inst := by
      rw [← hstored]
      exact List.mem_of_getElem? hidx
    have hm' : nxt ∈ storedStages inst := by
      rw [← hstored]
      exact List.mem_of_getElem? hidx'
    have hnums : 1 ≤ cur.k ∧ scheduleOk (nxt :: rest) = true := by
      simpa only [scheduleOk, Bool.and_eq_true, decide_eq_true_eq] using hsch
    obtain ⟨t1, t2, t3, hf, hsw, hb, _, hrest⟩ :=
      (stagesFrom_ok guardedProximityTestParts p j cur nxt rest la t t' rs gs).1 h
    have hf' := (like_P5 p).fold _ _ _ _ _ _ _ hf
    have hs' := (like_P5 p).switch _ _ _ _ _ _ _ _ _ hsw
    have hb' := (like_P5 p).behind _ _ _ _ _ hb
    have hlen : ((rs.drop (foldAt guardedProximityTestParts p j cur la : Blk').rounds.length).take
        (switchAt guardedProximityTestParts p j cur nxt rest.isEmpty la : Blk').rounds.length).length ≤ 2 := by
      refine (List.length_take_le _ _).trans ?_
      show (((la.drop (1 + cur.k)).take 2).map (·.1)).length ≤ 2
      rw [List.length_map]
      exact List.length_take_le _ _
    obtain ⟨c⟩ := fold_switch_checkpoint p he ha j cur nxt rest.isEmpty
      _ _ t t1 t2 t3 _ _ _ _ hlen hf' hs' hb'
    have hcall1 := foldJ_calls p j cur _ t t1 _ _ hf' [] []
    have hcall2 := switchJ_calls p j cur nxt rest.isEmpty _ t1 t2 _ _ hlen hs' [] []
    have hcall3 := behindJ_calls (ft := p.nums.firstTree) p (j + 1) nxt _ t2 t3 hb' [] []
    have hc1 : t1.st.codes = t.st.codes := trace_codes hcall1
    have hc2 : t2.st.codes = t1.st.codes := trace_codes hcall2
    have hc3 : t3.st.codes = t2.st.codes := trace_codes hcall3
    have hv1 := calls_sourceValid hcall1 hlengths hsource
    have hl1 : t1.st.codes.lengthsOk = true := by rw [hc1]; exact hlengths
    have hv2 := calls_sourceValid hcall2 hl1 hv1
    have hl2 : t2.st.codes.lengthsOk = true := by rw [hc2]; exact hl1
    have hv3 := calls_sourceValid hcall3 hl2 hv2
    have hl3 : t3.st.codes.lengthsOk = true := by rw [hc3]; exact hl2
    have hcodes1 : codesFit p t1.st = true := by unfold codesFit; rw [hc1]; exact hcodes
    have hcodes3 : codesFit p t3.st = true := by
      unfold codesFit
      rw [hc3, hc2]
      exact hcodes1
    have hnext := c.theta_envelope inst hm' hidx' hcodes1 hv2.1 (begin_certificate hv2) hb'
    have hdrop : p.nums.stages.drop (j + 1) = nxt :: rest := by
      rw [← List.drop_drop, hshape]
      rfl
    have htail := stages_envelope_trace p he ha inst hstored rest (j + 1) nxt _
      t3 t' _ _ c.row c.layout hdrop hnums.2 c.claim hnext hv3 hl3 hcodes3 hrest
    cases hcu : stageAt p j cur with
    | none => simp only [foldJ, hp, hcu] at hf'; cases hf'
    | some cu =>
      obtain ⟨old, dest, hp1, hcode, hk, hsafe⟩ :=
        foldJ_result p j cur _ t t1 _ _ row L cu hp hcu hf'
      obtain ⟨eo, ed⟩ := Passing.single.inj (hp1.symm.trans c.pass)
      subst old
      subst dest
      obtain ⟨hbase, _, hck, _⟩ := codesFit_at hcodes hidx hcu
      have hmain : Safe (cu.k + ceilLog2 cur.C.l) row.c := by
        rw [hck]
        simpa only [stageWidth, Nat.max_eq_right hnums.1] using env.main
      have hc : Safe (t1.st.codes.base.getD c.old.code default).logEll c.old.c := by
        rw [hc1, hcode, hbase]
        exact hsafe _ hmain
      exact .next _ _ _ _ _ _ row L hp env
        (fun cu hcu S heq => claimEnvelope_fold_guard L inst hm hnums.1 hidx hcodes hcu env S heq)
        c (c.g28_stored inst hm' hidx' hcodes1 hc (hk env.kept)) hf' hs' hb' htail

end FlashVerify.Lane.Prox.K12Shape
