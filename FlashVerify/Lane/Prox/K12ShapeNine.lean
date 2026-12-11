import FlashVerify.Lane.Prox.K12ShapeKeyEntry
import FlashVerify.Lane.Prox.K12ShapeSharedEntries

/-! A single certificate interface for the nine stored seats. Entry
provenance consists of actual producer executions, never row, tensor,
ShapeOk or form-guard hypotheses. The public plan is a separate record.

The first-chain reach and producer folds are retained as evidence: this
interface does not parse a FileDescription.runEnd result into nine cuts. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes VerifiableInference.Desc H2K.JointK
open Johnson.Desc.First.Walk.Tied (Reach)

def sharedSeatPrefix (i : StoredInstance) (Cl : Type) (c : Model.Verify.Chains)
    (Q : _root_.Desc.K14.P14) (N : H2U.Places4) : List (Block _root_.Desc.K14.St Cl) :=
  sharedPre Cl c Q N ++
    if i = .proofOmega ∨ i = .keyOmega then [guEntry Cl N] else []

/-- Coverage of all nine entry producers. The constructors retain the
real prefix/start/SEND/own execution evidence. -/
inductive EntryProvenance : StoredInstance → Statement → Prop
  | proofFirst
      {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
      {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
      {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
      (head : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
      {pub : ProofFile.InstPub} {s : First.S}
      (reach : Reach 0 (cF.blocksInOrder.map Sound.below)
        (ProofFile.startS Zp) 354 (pub, s))
      {t : K12.T12} (enter : K12.enterFinish s = .ok t)
      (lengths : t.st.codes.lengthsOk = true) : EntryProvenance .proofFirst t.st
  | shared (i : StoredInstance)
      (which : i ∈ [StoredInstance.proofFolded, .proofOmega, .keyFolded, .keyOmega])
      (Cl : Type) (c : Model.Verify.Chains) (Q : _root_.Desc.K14.P14) (N : H2U.Places4)
      (bs : List (Block _root_.Desc.K14.St Unit))
      (made : _root_.Desc.K14.blocks Q = some bs) (plan : ∀ b ∈ bs, b.planOk = true)
      (lengths : Q.codes.lengthsOk = true)
      (ft : Nat) (key : TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
      (out : _root_.Desc.K14.St × List Fmt.RoundView × List OpenedColumn)
      (hprefix : foldBlocks ft (sharedSeatPrefix i Cl c Q N)
        (_root_.Desc.K14.first Q.codes key) rs cols = .ok out) :
      EntryProvenance i out.1.st
  | proofOwn {Cl : Type}
      {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
      {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
      {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
      (head : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
      (pub : ProofFile.InstPub) {e1 : First.S} {e2 : _root_.Desc.K14.St}
      {r1 z1 r2 z2 : List Fmt.RoundView} {c1 l1 c2 l2 : List OpenedColumn}
      (drawn : ∀ y ∈ r1, First.K2.OkDrawn y)
      (first : foldBlocks 0 cF.blocksInOrder (ProofFile.startS Zp pub) r1 c1 = .ok (e1, z1, l1))
      (shared : foldBlocks 0 (P5J.F0T OnBytes.secondHashFunction Zp Np cF).shared.blocksInOrder
        ((P5J.F0T OnBytes.secondHashFunction Zp Np cF).start₂ pub) r2 c2 = .ok (e2, z2, l2))
      {s0 s : Third.S₃} {rs : List Fmt.RoundView} {gs : List (List (Nat × List UInt64))}
      (start : (P5J.F0T OnBytes.secondHashFunction Zp Np cF).start₃ pub e1 e2 = .ok s0)
      (producer : (Third.batchLinearConstraintsSecondPart (Cl := Cl)
        (p₁₄N Zp)).decide s0 rs gs = .ok s)
      {t : K12.T12} (enter : K12.Seat.enterOwn s = .ok t) : EntryProvenance .proofOwn t.st
  | keyRanges {Z : VerifierAndGoals.PublicFiles}
      (Xs : Key.Source) (N : H2U.PlaceNums) (Pl : Key.LaterPlaces)
      (source : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
      (scope : VerifierAndGoals.InScope Z = true)
      (x : Key.Xi) (s : Key.FirstState)
      (reach : Reach 0 (Key.descriptionFromSource Xs N Pl).first.blocksInOrder
        (Key.descriptionFromSource Xs N Pl).start₁ 15 (x, s))
      {t : K12.T12}
      (enter : Key.rangesRecord (Key.enterRanges Xs.Y.k.oneTime) s = .ok t) :
      EntryProvenance .keyRanges t.st
  | keyOwn {Cl : Type} {Z : VerifierAndGoals.PublicFiles}
      (Xs : Key.Source) (N : H2U.PlaceNums) (Pl : Key.LaterPlaces)
      (source : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
      (scope : VerifierAndGoals.InScope Z = true)
      (nO : H2U.PlaceNums) (omega : Pl.O = some nO)
      (bs : List (Block _root_.Desc.K14.St Unit))
      (made : _root_.Desc.K14.blocks (Key.sharedPar Xs.chains (Key.beforeSharedPoint Pl)) = some bs)
      (plan : ∀ b ∈ bs, b.planOk = true)
      (lengths : Xs.chains.made.sized.key.codes.lengthsOk = true)
      (x : Key.Xi) (e1 : Key.FirstState) (e2 : _root_.Desc.K14.St)
      (r1 z1 r2 z2 : List Fmt.RoundView) (c1 l1 c2 l2 : List OpenedColumn)
      (first : foldBlocks 0 (Key.descriptionFromSource Xs N Pl).first.blocksInOrder
        ((Key.descriptionFromSource Xs N Pl).start₁ x) r1 c1 = .ok (e1, z1, l1))
      (shared : foldBlocks 0 (Key.descriptionFromSource Xs N Pl).shared.blocksInOrder
        ((Key.descriptionFromSource Xs N Pl).start₂ x) r2 c2 = .ok (e2, z2, l2))
      (s0 s : Third.S₃)
      (start : (Key.descriptionFromSource Xs N Pl).start₃ x e1 e2 = .ok s0)
      (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
      (producer : (Third.batchLinearConstraintsSecondPart (Cl := Cl)
        (Key.thirdPar Xs.chains)).decide s0 rs gs = .ok s)
      (t : K12.T12) (enter : K12.Seat.enterOwn s = .ok t) : EntryProvenance .keyOwn t.st
  | link (key : TableKey × TableKey) (rs : List Fmt.RoundView) (cols : List OpenedColumn)
      (out : _root_.Desc.K15.St × List Fmt.RoundView × List OpenedColumn)
      (hprefix : foldBlocks 0 ((_root_.Desc.K15.linkProtocolChain _root_.Desc.K15.frP).blocksInOrder.take 6)
        (_root_.Desc.K15.first _root_.Desc.K15.frP.codes key) rs cols = .ok out) :
      EntryProvenance .link out.1.st

theorem entryProvenance_sources {i : StoredInstance} {S : Statement}
    (h : EntryProvenance i S) : SourceValid S := by
  cases h with
  | proofFirst head reach enter lengths =>
    obtain ⟨o, _, _, _, hst⟩ := K12.Seat.enterFinish_ok _ _ enter
    cases hst
    exact first_chain_sourceValid head (by decide) reach lengths
  | shared i which Cl c Q N bs made plan lengths ft key rs cols out hprefix =>
    by_cases hi : i = .proofOmega ∨ i = .keyOmega
    · simp only [sharedSeatPrefix, if_pos hi] at hprefix
      exact (sharedOmegaPre_sourceReady Cl c Q N bs made plan lengths ft key rs cols out hprefix).1
    · simp only [sharedSeatPrefix, if_neg hi, List.append_nil] at hprefix
      exact (sharedPre_sourceReady Cl c Q N bs made plan lengths ft key rs cols out hprefix).1
  | proofOwn head pub drawn first shared start producer enter =>
    exact proof_own_entry_sources head pub drawn first shared start producer enter
  | keyRanges Xs N Pl source scope x s reach enter =>
    rw [rangesRecord_st enter]
    exact key_first_sourceValid Xs N Pl source scope 15 x s (by decide) reach
  | keyOwn Xs N Pl source scope nO omega bs made plan lengths x e1 e2
      r1 z1 r2 z2 c1 l1 c2 l2 first shared s0 s start rs gs producer t enter =>
    exact key_own_entry_sources Xs N Pl source scope nO omega bs made plan lengths x e1 e2
      r1 z1 r2 z2 c1 l1 c2 l2 first shared s0 s start rs gs producer t enter
  | link key rs cols out hprefix => exact (stored_link_entry_sources key rs cols out hprefix).1

/-- These are public scalar/list facts, with no live form or tensor count. -/
structure SeatPlan (i : StoredInstance) (p : K12.P12) : Prop where
  early : p.early = true
  answers : p.answers = 1
  stages : p.nums.stages = storedStages i

theorem stored_seatPlan (i : StoredInstance) : SeatPlan i (storedParams i) :=
  ⟨(storedParams_controls i).1, (storedParams_controls i).2, storedParams_stages i⟩

theorem seat_zero_cell_certificate {i : StoredInstance} {p : K12.P12} {t : K12.T12}
    (plan : SeatPlan i p) (entry : EntryProvenance i t.st)
    (lengths : t.st.codes.lengthsOk = true) : ZeroCellAt p t :=
  zeroCellAt_of_sources p plan.early plan.answers i plan.stages t
    (entryProvenance_sources entry) lengths

/-- Simultaneous coverage of the nine concrete seat classes. Every
internal fold, ordered G28 row and terminal BASE is retained by ZeroCellAt.
No per-stage source, shape or guard premise is accepted. -/
theorem nine_seat_zero_cell_certificate
    (p : StoredInstance → K12.P12) (t : StoredInstance → K12.T12)
    (plans : ∀ i, SeatPlan i (p i))
    (entries : ∀ i, EntryProvenance i (t i).st)
    (lengths : ∀ i, (t i).st.codes.lengthsOk = true) :
    ∀ i, ZeroCellAt (p i) (t i) :=
  fun i => seat_zero_cell_certificate (plans i) (entries i) (lengths i)

/-- The closed nine-instance assembly. The parameter family is fixed,
and each conjunct names its actual stored seat class. -/
theorem concrete_nine_zero_cell_certificate
    (t : StoredInstance → K12.T12)
    (entries : ∀ i, EntryProvenance i (t i).st)
    (lengths : ∀ i, (t i).st.codes.lengthsOk = true) :
    ZeroCellAt (storedParams .proofFirst) (t .proofFirst) ∧
    ZeroCellAt (storedParams .proofFolded) (t .proofFolded) ∧
    ZeroCellAt (storedParams .proofOmega) (t .proofOmega) ∧
    ZeroCellAt (storedParams .proofOwn) (t .proofOwn) ∧
    ZeroCellAt (storedParams .keyRanges) (t .keyRanges) ∧
    ZeroCellAt (storedParams .keyFolded) (t .keyFolded) ∧
    ZeroCellAt (storedParams .keyOmega) (t .keyOmega) ∧
    ZeroCellAt (storedParams .keyOwn) (t .keyOwn) ∧
    ZeroCellAt (storedParams .link) (t .link) := by
  have h := nine_seat_zero_cell_certificate storedParams t stored_seatPlan entries lengths
  exact ⟨h .proofFirst, h .proofFolded, h .proofOmega, h .proofOwn,
    h .keyRanges, h .keyFolded, h .keyOmega, h .keyOwn, h .link⟩

end FlashVerify.Lane.Prox.K12Shape
