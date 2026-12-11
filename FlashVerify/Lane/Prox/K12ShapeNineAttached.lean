import FlashVerify.Lane.Prox.K12ShapeNine

/-! Retain the initial batch's actual input-round slice as well as the
internal EnvelopeTrace. Its output is thus tied to the real execution. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK

def BatchCheckpoint (p : P12) (t : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (first : Fmt.M1.Stage) (rest : List Fmt.M1.Stage) (t1 : T12) : Prop :=
  ∃ ds, p.nums.stages = first :: rest ∧ H2U.roundsOfNums p.nums = some ds ∧
    (batAt guardedProximityTestParts p (ds.zip p.oracles) : Blk').decide t
      (rs.take (batAt guardedProximityTestParts p (ds.zip p.oracles) : Blk').rounds.length)
      (gs.take (batAt guardedProximityTestParts p (ds.zip p.oracles) : Blk').openings) = .ok t1

def AttachedZeroCellAt (p : P12) (t : T12) : Prop :=
  ∀ (t' : T12) (rs : List Fmt.RoundView) (gs : Gs),
    (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t' →
    ∃ first rest t1 row L, BatchCheckpoint p t rs gs first rest t1 ∧
      t1.pass = .claim row L ∧ ClaimEnvelope first row ∧
      EnvelopeTrace p rest 0 first t1 t'

theorem guarded_attached_envelope (inst : StoredInstance) (p : P12)
    (plan : SeatPlan inst p) (t : T12)
    (hs : SourceValid t.st) (hl : t.st.codes.lengthsOk = true) : AttachedZeroCellAt p t := by
  intro t' rs gs h
  obtain ⟨first, rest, ds, tF, t1, hstages, hds, hfront, hbat, hg, hst⟩ :=
    k12_ok guardedProximityTestParts p t t' rs gs h
  have ht : tF = t := by
    have hf := (like_P5 p).front _ _ hfront
    unfold frontJ at hf
    dsimp only at hf
    split at hf
    · obtain ⟨_, _, hf⟩ := H2K.FoldLaw.bind_ok hf
      cases hf
      rfl
    · cases hf
  subst ht
  have hm : first ∈ storedStages inst := by
    rw [← plan.stages, hstages]
    exact List.mem_cons_self
  have hk : 1 ≤ first.k := by
    have hh := stored_first_positive inst
    rwa [← plan.stages, hstages, List.headD_cons] at hh
  obtain ⟨hcodes, row, L, hp, env⟩ := guarded_bat_envelope p _ tF t1 _ _ hs
    hbat inst first hm hk hg
  have hb := (like_P5 p).bat _ _ _ _ _ hbat
  have hc := batJ_calls (ft := p.nums.firstTree) p _ tF t1 _ _ hb [] []
  have hs1 := calls_sourceValid hc hl hs
  have hc1 : t1.st.codes = tF.st.codes := trace_codes hc
  have hl1 : t1.st.codes.lengthsOk = true := by rw [hc1]; exact hl
  have hf1 : codesFit p t1.st = true := by unfold codesFit; rw [hc1]; exact hcodes
  have hsch : scheduleOk (first :: rest) = true := by
    rw [← hstages, plan.stages]
    exact stored_schedule inst
  exact ⟨first, rest, t1, row, L, ⟨ds, hstages, hds, hbat⟩, hp, env,
    stages_envelope_trace p plan.early plan.answers inst plan.stages rest 0 first _ t1 t'
      _ _ row L (by simpa using hstages) hsch hp env hs1 hl1 hf1 hst⟩

theorem attached_implies_zeroCellAt {p : P12} {t : T12}
    (h : AttachedZeroCellAt p t) : ZeroCellAt p t := by
  intro t' rs gs hr
  obtain ⟨first, rest, t1, row, L, hb, hp, env, trace⟩ := h t' rs gs hr
  obtain ⟨ds, hstages, _, _⟩ := hb
  exact ⟨first, rest, t1, row, L, hstages, hp, env, trace⟩

theorem attached_of_entry {inst : StoredInstance} {p : P12} {t : T12}
    (plan : SeatPlan inst p) (entry : EntryProvenance inst t.st)
    (lengths : t.st.codes.lengthsOk = true) : AttachedZeroCellAt p t :=
  guarded_attached_envelope inst p plan t (entryProvenance_sources entry) lengths

/-- All nine stored instances, with actual entry-producer evidence,
the initial batch attached to its real rounds, and every internal check. -/
theorem concrete_nine_attached_certificate (t : StoredInstance → T12)
    (entries : ∀ i, EntryProvenance i (t i).st)
    (lengths : ∀ i, (t i).st.codes.lengthsOk = true) :
    ∀ i, AttachedZeroCellAt (storedParams i) (t i) :=
  fun i => attached_of_entry (stored_seatPlan i) (entries i) (lengths i)

end FlashVerify.Lane.Prox.K12Shape
