import FlashVerify.Lane.Prox.K12ShapeRun
import FlashVerify.Lane.Prox.K12ShapeRunShared

/-! Entry attachments for the real first and shared-chain prefixes.
ZeroCellAt retains all internal checkpoints, not just the empty final pass. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc VerifiableInference.Desc.K12
open H2K.Out H2K.JointK

/-- All form guards on a successful real test have producer/plan proofs;
no form shape, count, coefficient or seed is a circuit input to these proofs. -/
def ZeroCellAt (p : P12) (t : T12) : Prop :=
  ∀ (t' : T12) (rs : List Fmt.RoundView) (gs : Gs),
    (proximityTestKind guardedProximityTestParts p : Blk').decide t rs gs = .ok t' →
    ∃ first rest t1 row L, p.nums.stages = first :: rest ∧
      t1.pass = .claim row L ∧ ClaimEnvelope first row ∧
      EnvelopeTrace p rest 0 first t1 t'

theorem zeroCellAt_of_sources (p : P12) (he : p.early = true) (ha : p.answers = 1)
    (inst : StoredInstance) (hstored : p.nums.stages = storedStages inst)
    (t : T12) (hs : SourceValid t.st) (hl : t.st.codes.lengthsOk = true) : ZeroCellAt p t :=
  fun t' rs gs h => guarded_envelope_trace p he ha inst hstored t t' rs gs hs hl h

theorem first_entry_zeroCellAt
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 (cF.blocksInOrder.map Sound.below)
      (ProofFile.startS Zp) 354 (pub, s))
    {t : T12} (he : enterFinish s = .ok t)
    (p : P12) (hp : p.early = true) (ha : p.answers = 1)
    (inst : StoredInstance) (hstored : p.nums.stages = storedStages inst)
    (hl : t.st.codes.lengthsOk = true) : ZeroCellAt p t := by
  apply zeroCellAt_of_sources p hp ha inst hstored t _ hl
  obtain ⟨o, _, _, _, hst⟩ := K12.Seat.enterFinish_ok s t he
  have hst' : t.st = s.st := by rw [hst]
  rw [hst'] at hl ⊢
  exact first_chain_sourceValid h (by decide) hr hl

/-- The actual front plus eight producers, with the stored wrappers.
The same theorem attaches proof-file and key-file shared entries. -/
theorem shared_prefix_zeroCellAt (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks Q = some bs) (hplan : ∀ b ∈ bs, b.planOk = true)
    (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
    (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
    (hf : foldBlocks ft (H2K.JointK.sharedPre Cl c Q N)
      (_root_.Desc.K14.first Q.codes key) rs cols = .ok out)
    (t : T12) (he : t.st = out.1.st)
    (p : P12) (hp : p.early = true) (ha : p.answers = 1)
    (inst : StoredInstance) (hstored : p.nums.stages = storedStages inst)
    (hl : t.st.codes.lengthsOk = true) : ZeroCellAt p t := by
  apply zeroCellAt_of_sources p hp ha inst hstored t _ hl
  rw [he]
  exact sharedPre_sourceValid Cl c Q N bs hb hplan ft key rs cols out hf

/-- The second shared test inherits sources through the first actual
test. Its length and row invariants need no new producer premise. -/
theorem following_zeroCellAt (p q : P12) (hp : q.early = true) (ha : q.answers = 1)
    (inst : StoredInstance) (hstored : q.nums.stages = storedStages inst)
    (a b t : T12) (rs : List Fmt.RoundView) (gs : Gs)
    (h : (proximityTestKind guardedProximityTestParts p : Blk').decide a rs gs = .ok b)
    (he : t.st = b.st) (hs : SourceValid a.st) (hl : a.st.codes.lengthsOk = true) :
    ZeroCellAt q t := by
  have hs' := guarded_sourceValid p a b rs gs h hl hs
  have hc : b.st.codes = a.st.codes := trace_codes (k12_calls p a b rs gs h [] [])
  apply zeroCellAt_of_sources q hp ha inst hstored t
  · rw [he]; exact hs'
  · rw [he, hc]; exact hl

end FlashVerify.Lane.Prox.K12Shape
