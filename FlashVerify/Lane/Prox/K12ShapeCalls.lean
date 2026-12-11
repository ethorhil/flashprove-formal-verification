import FlashVerify.Lane.Prox.K12ShapeBatchCert
import FlashVerify.Lane.Prox.K12ShapeReach
import FlashVerify.Lane.Prox.K12ShapeFrame
import Johnson.Desc.K12.Law.CallsWalkG

/-! Numeric source invariants along actual guarded K12 call histories.
These are properties of producers and carried stores, not of batch outputs.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means OnBytes.Slice VerifiableInference.Desc
open H2K.Out

theorem call_inOrder {ft : Nat} (d d' : DS) (hl : d.st.codes.lengthsOk = true)
    (h : Call ft d d') (hi : InOrder d.st) : InOrder d'.st := by
  cases h with
  | newGroup h => exact newGroupP_keeps h hi
  | recv h => exact recvP_keeps h hi
  | join h => exact joinP_keeps h hi
  | addRow h => exact (addRowP_keeps h hi).1
  | closeLedger h => exact closeLedgerP_keeps h hi
  | spend h => exact spendAsMaskP_keeps h hi
  | begin h => exact beginRunP_keeps h hi
  | count t => exact hi
  | cols l => exact hi
  | admit hs hfit hlong hr h =>
    apply admitP_keeps h hi
    have he := h
    unfold Ground.admitP at he
    split at he
    · obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨pl, hpl, _⟩ := Option.bind_eq_some_iff.mp he
      rw [hx, Option.map_some] at hs
      cases hs
      exact rowsFor_on d.st _ x hx _ (sampleFit_of d.st x _ pl hl hfit hlong hpl)
        _ _ _ _ _ (fun r hr => by simp at hr) hr
    · cases he

theorem calls_inOrder {ft : Nat} {d d' : DS} (h : Calls ft d d')
    (hl : d.st.codes.lengthsOk = true) (hi : InOrder d.st) : InOrder d'.st := by
  induction h with
  | nil _ => exact hi
  | cons hc _ ih =>
    exact ih (by rw [call_codes _ _ hc]; exact hl) (call_inOrder _ _ hl hc hi)

theorem calls_openOrd {ft : Nat} {d d' : DS} (h : Calls ft d d')
    (hi : Johnson.AtFull.Shape.OpenOrd d.st) : Johnson.AtFull.Shape.OpenOrd d'.st :=
  K13.Law.calls_keeps Johnson.AtFull.Shape.stKeeps_ord h hi

def SamplesPure (S : Statement) : Prop :=
  ∀ x ∈ S.oracles.toList, ∀ r ∈ x.sampleRows.toList, PlainRow r

theorem samplesPure_iff (S : Statement) :
    SamplesPure S ↔ Johnson.AtFull.Shape.SamplesPlain S := by
  constructor
  · intro h o x hx
    exact h x (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hx))
  · intro h x hx
    obtain ⟨o, ho⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hx)
    exact h o x ho

theorem samplesPure_modify {S : Statement} (h : SamplesPure S) (o : Nat)
    (f : OnBytes.Oracle → OnBytes.Oracle)
    (hf : ∀ x, (∀ r ∈ x.sampleRows.toList, PlainRow r) →
      ∀ r ∈ (f x).sampleRows.toList, PlainRow r) :
    SamplesPure { S with oracles := S.oracles.modify o f } :=
  array_modify_preserves _ _ o f h hf

theorem samplesPure_sent {S : Statement} (h : SamplesPure S) (sent : Array OracleNotice) :
    SamplesPure (stSent S sent) := by
  intro x hx
  change x ∈ (S.oracles ++ sent.map _).toList at hx
  rw [Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h x hx
  · rw [Array.toList_map] at hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    intro r hr
    cases hr

theorem samplesPure_closeLedgers (os : List Nat) (S : Statement) (h : SamplesPure S) :
    SamplesPure (closeLedgers S os) := by
  induction os generalizing S with
  | nil => exact h
  | cons o os ih => exact ih _ (samplesPure_modify h o _ (fun _ hr => hr))

theorem rowsFor_plain (codes : Codes) (s : OracleShape) (o : Nat)
    (seeds : List SampleSeed) :
    ∀ (is : List Nat) (ys ys' : List E) (acc rows : Array Row),
      (∀ r ∈ acc.toList, PlainRow r) →
      _root_.Desc.Plain.rowsFor codes s o seeds is ys acc = some (rows, ys') →
      ∀ r ∈ rows.toList, PlainRow r
  | [], _, _, _, _, ha, h => by cases h; exact ha
  | _ :: _, [], _, _, _, _, h => by cases h
  | i :: is, y :: ys, ys', acc, rows, ha, h => by
    unfold _root_.Desc.Plain.rowsFor at h
    split at h
    · cases h
    · rename_i sd hsd
      split at h
      · cases h
      · rename_i row hrow
        apply rowsFor_plain codes s o seeds is ys ys' _ rows _ h
        intro r hr
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact ha r hr
        · have he : Send.form codes s o sd i = some row := hrow
          exact OnBytes.Slice.plainRow_form codes s o sd i row he

theorem call_samplesPure {ft : Nat} (d d' : DS) (hc : Call ft d d')
    (hp : SamplesPure d.st) : SamplesPure d'.st := by
  cases hc with
  | count t => exact hp
  | cols l => exact hp
  | newGroup h =>
    unfold Ground.newGroupP at h
    split at h
    · cases h; exact hp
    · cases h
  | recv h =>
    unfold Ground.recvP at h
    split at h
    · obtain ⟨lay, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact samplesPure_sent hp _
    · cases h
  | admit _ _ _ hr h =>
    have hplain := rowsFor_plain _ _ _ _ _ _ _ _ _ (fun r hr => by simp at hr) hr
    unfold Ground.admitP at h
    split at h
    · obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pl, _, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact samplesPure_modify hp _ _ (fun _ _ => hplain)
    · cases h
  | join h =>
    unfold Ground.joinP at h
    split at h
    · obtain ⟨G, _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact samplesPure_modify hp _ _ (fun _ h => h)
    · cases h
  | addRow h =>
    unfold Ground.addRowP at h
    split at h
    · cases h; exact hp
    · cases h
  | closeLedger h =>
    unfold Ground.closeLedgerP at h
    split at h
    · cases h; exact samplesPure_closeLedgers _ _ hp
    · cases h
  | spend h =>
    unfold Ground.spendAsMaskP at h
    split at h
    · cases h; exact samplesPure_modify hp _ _ (fun _ h => h)
    · cases h
  | begin h =>
    obtain ⟨G, _, _, hs⟩ := beginRunP_inv h
    rw [hs]
    exact samplesPure_closeLedgers _ _ hp

theorem calls_samplesPlain {ft : Nat} {d d' : DS} (h : Calls ft d d')
    (hp : Johnson.AtFull.Shape.SamplesPlain d.st) :
    Johnson.AtFull.Shape.SamplesPlain d'.st := by
  induction h with
  | nil _ => exact hp
  | cons hc _ ih =>
    exact ih ((samplesPure_iff _).mp
      (call_samplesPure _ _ hc ((samplesPure_iff _).mpr hp)))

def SourceValid (S : Statement) : Prop :=
  InOrder S ∧ Johnson.AtFull.Shape.OpenOrd S ∧ Johnson.AtFull.Shape.SamplesPlain S

theorem calls_sourceValid {ft : Nat} {d d' : DS} (h : Calls ft d d')
    (hl : d.st.codes.lengthsOk = true) (hs : SourceValid d.st) : SourceValid d'.st :=
  ⟨calls_inOrder h hl hs.1, calls_openOrd h hs.2.1, calls_samplesPlain h hs.2.2⟩

/-- Applies to every actual P12, including each of the nine stored choices,
with no early/answer count restriction and no internal-stage invariant premise. -/
theorem guarded_sourceValid (p : K12.P12) (t t' : K12.T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t rs gs = .ok t') (hl : t.st.codes.lengthsOk = true) (hs : SourceValid t.st) :
    SourceValid t'.st :=
  calls_sourceValid (k12_calls p t t' rs gs h [] []) hl hs

/-- The only extra numeric premise on SEND terms is the width of the table
on which the term lies. It is public metadata, not a bound on tensor count. -/
theorem mainOk_of_plain {S : Statement} {G : Group} {r : Row}
    (hi : RowIn S G r) (hp : PlainRow r)
    (hn : ∀ o ∈ G.members.toList, S.tableBits o .main ≤ 63) :
    ∀ t ∈ r.terms.toList, t.part = .main → t.v.ok = true := by
  intro t ht hm
  obtain ⟨hmem, _, hv, _⟩ := (placeOk_iff _ _ _ _ _ _).mp (hi.terms t ht)
  have hb := hn t.oracle hmem
  rw [hm] at hv
  have hvars : t.v.vars ≤ 63 := by rw [hv]; exact hb
  unfold Tensor.ok
  rw [(hp.1 t ht)]
  simp only [List.isEmpty_nil, Bool.true_or, List.all_nil, distinctNats,
    decide_eq_true hvars, Bool.and_self]

/-- All ordered input rows: plain open rows, SEND samples in member order,
then generators. Source validity is derived once from the store invariants. -/
theorem runRows_mainOk {S : Statement} {g : Nat} {G : Group}
    (hi : InOrder S) (ho : Johnson.AtFull.Shape.OpenOrd S)
    (hp : Johnson.AtFull.Shape.SamplesPlain S) (hG : S.groups[g]? = some G)
    (hn : ∀ o ∈ G.members.toList, S.tableBits o .main ≤ 63) :
    ∀ r ∈ (runRows S G).toList, ∀ t ∈ r.terms.toList,
      t.part = .main → t.v.ok = true := by
  intro r hr
  have hrin := hi.runRows g G hG r hr
  unfold runRows at hr
  simp only [Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter] at hr
  rcases hr with (hr | hr) | hr
  · exact fun t ht _ => (ho g G hG r hr.1).1 t ht
  · rw [← Array.foldl_toList] at hr
    rcases mem_samples S r _ _ hr with hempty | ⟨o, _, x, hx, hrx⟩
    · cases hempty
    · exact mainOk_of_plain hrin (hp o x hx r hrx) hn
  · exact fun t ht _ => (ho g G hG r hr.1).1 t ht

/-- The concrete beginRun/batch pair now needs no RowIn, ExactRows,
input-term validity or per-row shape premise. Only source invariants and
public table/layout widths remain. -/
theorem source_batch_safe {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} {chi : E} {row : GroupRow}
    (hi : InOrder d.st) (ho : Johnson.AtFull.Shape.OpenOrd d.st)
    (hp : Johnson.AtFull.Shape.SamplesPlain d.st)
    (hb : Ground.beginRunP d g = some (input, d'))
    (hn : ∀ G, d.st.groups[g]? = some G →
      ∀ o ∈ G.members.toList, d.st.tableBits o .main ≤ 63)
    (hw : input.layout.k + input.layout.logEll ≤ 63)
    (hbatch : Own.batch d'.st g input chi = some row) :
    Safe (input.layout.k + input.layout.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, Safe (d'.st.tableBits k.oracle .main) k.c := by
  apply beginRun_batch_safe hi hb _ hw hbatch
  obtain ⟨G, hG, he, _⟩ := beginRunP_inv hb
  rw [he]
  exact runRows_mainOk hi ho hp hG (hn G hG)

/-- In a nonkept group, a member's present main table fits in the resolved
group layout. Thus no separate per-member width bound is necessary. -/
theorem member_main_width {S : Statement} {G : Group} {L : GroupLayout}
    (h : LayFacts S G L) (hk : ∀ i, L.kept.getD i false = false)
    {o : Nat} (hm : o ∈ G.members.toList) (hh : S.has o .main = true) :
    S.tableBits o .main ≤ L.k + L.logEll := by
  obtain ⟨i, hi⟩ := h.find_of_mem o hm
  obtain ⟨first, hf⟩ := h.main_block_of o i hi hh (hk i)
  have hb := (h.main_block o i first hi hf).2.2.le
  rw [Statement.tableBits, h.main_places o hm hh]
  omega

theorem mainOk_of_plain_present {S : Statement} {G : Group} {r : Row}
    (hi : RowIn S G r) (hp : PlainRow r)
    (hn : ∀ o ∈ G.members.toList, S.has o .main = true → S.tableBits o .main ≤ 63) :
    ∀ t ∈ r.terms.toList, t.part = .main → t.v.ok = true := by
  intro t ht hm
  obtain ⟨hmem, hhas, hv, _⟩ := (placeOk_iff _ _ _ _ _ _).mp (hi.terms t ht)
  rw [hm] at hhas hv
  have hvars : t.v.vars ≤ 63 := by rw [hv]; exact hn t.oracle hmem hhas
  unfold Tensor.ok
  rw [(hp.1 t ht)]
  simp only [List.isEmpty_nil, Bool.true_or, List.all_nil, distinctNats,
    decide_eq_true hvars, Bool.and_self]

theorem runRows_mainOk_present {S : Statement} {g : Nat} {G : Group}
    (hi : InOrder S) (ho : Johnson.AtFull.Shape.OpenOrd S)
    (hp : Johnson.AtFull.Shape.SamplesPlain S) (hG : S.groups[g]? = some G)
    (hn : ∀ o ∈ G.members.toList, S.has o .main = true → S.tableBits o .main ≤ 63) :
    ∀ r ∈ (runRows S G).toList, ∀ t ∈ r.terms.toList,
      t.part = .main → t.v.ok = true := by
  intro r hr
  have hrin := hi.runRows g G hG r hr
  unfold runRows at hr
  simp only [Array.toList_append, List.mem_append, Array.toList_filter, List.mem_filter] at hr
  rcases hr with (hr | hr) | hr
  · exact fun t ht _ => (ho g G hG r hr.1).1 t ht
  · rw [← Array.foldl_toList] at hr
    rcases mem_samples S r _ _ hr with hempty | ⟨o, _, x, hx, hrx⟩
    · cases hempty
    · exact mainOk_of_plain_present hrin (hp o x hx r hrx) hn
  · exact fun t ht _ => (ho g G hG r hr.1).1 t ht

/-- Numeric batch certificate with only the nonkept-layout metadata and
the total public width. SEND source widths follow from the layout itself. -/
theorem source_batch_safe_noKept {L : Type} {d d' : _root_.Desc.Plain.DState L}
    {g : Nat} {input : RunInput} {chi : E} {row : GroupRow}
    (hi : InOrder d.st) (ho : Johnson.AtFull.Shape.OpenOrd d.st)
    (hp : Johnson.AtFull.Shape.SamplesPlain d.st)
    (hb : Ground.beginRunP d g = some (input, d'))
    (hk : ∀ i, input.layout.kept.getD i false = false)
    (hw : input.layout.k + input.layout.logEll ≤ 63)
    (hbatch : Own.batch d'.st g input chi = some row) :
    Safe (input.layout.k + input.layout.logEll) row.c ∧
      ∀ k ∈ row.kept.toList, Safe (d'.st.tableBits k.oracle .main) k.c := by
  apply beginRun_batch_safe hi hb _ hw hbatch
  obtain ⟨G, hG, he, _⟩ := beginRunP_inv hb
  have hL : d.st.layout g = some input.layout := by
    rw [he]
    exact layout_eq d.st g G hG
  have hf := layFacts hG hL (hi.groups g G hG)
  have hn : ∀ o ∈ G.members.toList, d.st.has o .main = true →
      d.st.tableBits o .main ≤ 63 := by
    intro o hm hh
    exact (member_main_width hf hk hm hh).trans hw
  rw [he]
  exact runRows_mainOk_present hi ho hp hG hn

theorem begin_certificate {d : DS} (h : SourceValid d.st) : BeginShapeCertificate d :=
  fun _ _ _ hb hk hw _ _ hbatch =>
    source_batch_safe_noKept h.1 h.2.1 h.2.2 hb hk hw hbatch

/-- Every physical checkpoint, not only the final (usually empty) pass.
This follows the existing upstream Call trace, retaining SEND provenance. -/
inductive SourceTrace (ft : Nat) : DS → DS → Prop where
  | nil (d : DS) (hs : SourceValid d.st) (hb : BeginShapeCertificate d) : SourceTrace ft d d
  | cons {a b c : DS} (call : Call ft a b)
      (hs : SourceValid a.st) (hb : BeginShapeCertificate a)
      (tail : SourceTrace ft b c) : SourceTrace ft a c

theorem calls_sourceTrace {ft : Nat} {d d' : DS} (h : Calls ft d d')
    (hl : d.st.codes.lengthsOk = true) (hs : SourceValid d.st) : SourceTrace ft d d' := by
  induction h with
  | nil _ => exact .nil _ hs (begin_certificate hs)
  | cons hc _ ih =>
    exact .cons hc hs (begin_certificate hs)
      (ih (by rw [call_codes _ _ hc]; exact hl)
        ⟨call_inOrder _ _ hl hc hs.1, calls_openOrd (.one hc) hs.2.1,
          calls_samplesPlain (.one hc) hs.2.2⟩)

theorem guarded_sourceTrace (p : K12.P12) (t t' : K12.T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (h : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t rs gs = .ok t') (hl : t.st.codes.lengthsOk = true) (hs : SourceValid t.st) :
    SourceTrace p.nums.firstTree (dT t []) (dT t' []) :=
  calls_sourceTrace (k12_calls p t t' rs gs h [] []) hl hs

theorem first_chain_sourceValid
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {k : Nat} (hk : k ≤ 354) {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 (cF.blocksInOrder.map Sound.below)
      (ProofFile.startS Zp) k (pub, s)) (hl : s.st.codes.lengthsOk = true) :
    SourceValid s.st := by
  refine ⟨first_chain_inOrder h hk hr hl,
    Johnson.AtFull.Shape.openOrd_reach h (Johnson.Desc.First.Walk.Tied.reach_raw hr), ?_⟩
  by_cases he : k = 354
  · subst k
    exact Johnson.AtFull.Shape.samplesPlain_at_354 h hr
  · exact Johnson.AtFull.Shape.samplesPlain_reached h (by omega) hr

/-- First K12 entry is discharged from the real chain start. Every physical
beginRun in its internal stages has a source certificate; the remaining
premises at those checkpoints are nonkept layout and public total width. -/
theorem guarded_sourceTrace_from_start
    {Z : VerifierAndGoals.PublicFiles} {D : OnBytes.Maker.WholeD}
    {run : LPFD.Full.RunPF} {Zp : ProofFile.Pub} {Np : H2U.Places4}
    {cF : Chain First.S ProofFile.Cl} {x : First.Look.Place}
    (h : P5J.AtMgA OnBytes.secondHashFunction Z D run Zp Np cF x)
    {pub : ProofFile.InstPub} {s : First.S}
    (hr : Johnson.Desc.First.Walk.Tied.Reach 0 (cF.blocksInOrder.map Sound.below)
      (ProofFile.startS Zp) 354 (pub, s))
    {t : K12.T12} (he : K12.enterFinish s = .ok t)
    (p : K12.P12) (t' : K12.T12) (rs : List Fmt.RoundView)
    (gs : List (List (Nat × List UInt64)))
    (ht : (K12.proximityTestKind K12.guardedProximityTestParts p : Block K12.T12 Unit).decide
      t rs gs = .ok t') (hl : t.st.codes.lengthsOk = true) :
    SourceTrace p.nums.firstTree (dT t []) (dT t' []) := by
  apply guarded_sourceTrace p t t' rs gs ht hl
  obtain ⟨o, _, _, _, hst⟩ := K12.Seat.enterFinish_ok s t he
  have hst' : t.st = s.st := by rw [hst]
  rw [hst'] at hl ⊢
  exact first_chain_sourceValid h (by decide) hr hl

end FlashVerify.Lane.Prox.K12Shape
