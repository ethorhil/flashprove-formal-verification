import FlashVerify.Lane.Prox.K12BatRows
import Johnson.Desc.Means.TestsLaw

/-!
# K12-2b: guarded BAT using Batch BX-1

The circuit computes targets, powers, every dense-mask entry, and the count in
`combineAt`. BX-1 replaces all coefficient-routing and written-row hypotheses.
Record validation is the explicit `RecordOk` contract (provided by PX-R).
The mask-input producer is BX-1's named `Ties` spec (provided by Batch K10-C).
-/

namespace FlashVerify.Lane.Prox.K12Bat

open FlashVerify.E3
open FlashVerify.Lane
open VerifiableInference.Desc
open VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Inputs := K12BatRows.Inputs
abbrev Spec := @K12BatRows.Spec
abbrev main := K12BatRows.main

def word (x : Ext (F P)) : OnBytes.E := OnBytes.E.ofTriple (K12Base.words x)

theorem tw_word (x : Ext (F P)) : FlashVerify.Round.tw (word x) = toE x := by
  exact OnBytes.Slice.toE_ofE (toE x)

/-- BAT has an empty message and one element draw; its digest is not read by `heard`. -/
def heardChecks (e : Fmt.Entry) (r : Fmt.RoundView) : Bool :=
  e.name == "BAT" && e.drawNZ == 0 && e.count == 1 && e.msg == 0 &&
  e.roots == 0 && e.answers == 0 && e.poss == 0 && e.trits == 0 && e.drawE == 1 &&
  r.vals.isEmpty && r.drawn.poss.isEmpty && r.drawn.trits.isEmpty

theorem heard_of_checks (e : Fmt.Entry) (r : Fmt.RoundView) (x : OnBytes.E)
    (h : heardChecks e r = true) (hd : r.drawn.elems = [x.triple]) :
    First.Close.heard "BAT" 0 e r = .ok ([], x) := by
  simp only [heardChecks, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hnz⟩, hc⟩, hm⟩, hroot⟩, ha⟩, hp⟩, ht⟩, he⟩, hv⟩, hrp⟩, hrt⟩
  simp [First.Close.heard, First.Close.need, First.Close.got, hn, hnz, hc, hm,
    hroot, ha, hp, ht, he, hv, hrp, hrt, hd, bind, Except.bind, pure, Except.pure]
  exact OnBytes.triple_inj rfl

def inputFor (t : T12) (G : OnBytes.Group) : OnBytes.RunInput :=
  ⟨Own.layoutOf t.st G, OnBytes.Slice.runRows t.st G⟩

def after (p : P12) (t : T12) (G : OnBytes.Group) (row : OnBytes.GroupRow) : T12 :=
  { t with st := OnBytes.Slice.begun t.st t.g G, pass := .claim row (inputFor t G).layout, mask := if p.early then t.mask else none }


theorem beginRun_of_checks (t : T12) (G : OnBytes.Group)
    (hg : t.st.groups[t.g]? = some G) (h : Ground.ok (Ground.beginRunL t.st t.g) = true) :
    Ground.beginRunP (First.Close.onSt t.st) t.g =
      some (inputFor t G, { First.Close.onSt t.st with
        st := OnBytes.Slice.begun t.st t.g G }) := by
  simp [Ground.beginRunP, First.Close.onSt, h, hg, inputFor, bind, Option.bind]

theorem close_bat_of_batch (S : OnBytes.Statement) (g : Nat) (e : Fmt.Entry)
    (r : Fmt.RoundView) (input : OnBytes.RunInput) (S' : OnBytes.Statement)
    (x : OnBytes.E) (row : OnBytes.GroupRow)
    (hg : Ground.ok (Ground.beginRunL S g) = true)
    (hb : Ground.beginRunP (First.Close.onSt S) g =
      some (input, { First.Close.onSt S with st := S' }))
    (hh : First.Close.heard "BAT" 0 e r = .ok ([], x))
    (hn : e.rows = input.rows.size) (ha : Own.batch S' g input x = some row) :
    First.Close.bat S g e r = .ok (row, input.layout, S') := by
  have hnamed : First.Close.named (Ground.beginRunL S g) = .ok () := by
    unfold First.Close.named
    have hf : (Ground.beginRunL S g).find? (!·.2) = none := by
      apply List.find?_eq_none.mpr
      intro c hc
      have := List.all_eq_true.mp hg c hc
      simp [this]
    rw [hf]
  simp [First.Close.bat, hnamed, First.Close.got, hb, hh, First.Close.need, hn, ha,
    bind, Except.bind, pure, Except.pure, Except.map]

def afterBat (s : H2K.PS) (e : Fmt.Entry) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (S' : OnBytes.Statement) : H2K.PS :=
  { s with d := { s.d with st := S' }, entries := es, rounds := rs, last := some e, asked := true }

theorem batE_of_bat (g : Nat) (s : H2K.PS) (e : Fmt.Entry) (es : List Fmt.Entry)
    (r : Fmt.RoundView) (rs : List Fmt.RoundView) (row : OnBytes.GroupRow)
    (L : OnBytes.GroupLayout) (S' : OnBytes.Statement)
    (he : s.entries = e :: es) (hr : s.rounds = r :: rs) (ho : s.owed.isNone = true)
    (hb : First.Close.bat s.d.st g e r = .ok (row, L, S')) :
    H2K.batE g s = .ok ((row, L), afterBat s e es rs S') := by
  simp [H2K.batE, he, hr, H2K.need, ho, hb, afterBat,
    bind, Except.bind, pure, Except.pure, Except.mapError]

theorem batJ_of_bat (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (first : Nat × Nat) (rest : List (Nat × Nat)) (row : OnBytes.GroupRow)
    (hp : t.pass = .nothing) (hi : p.idx = first :: rest) (hc : codesFit p t.st = true)
    (hx : ((after p t G row).st.groups[t.g]?).any
      (fun G => G.code == first.1 && G.maskCode == first.2) = true)
    (ho : keyed p [d] gs = [])
    (hb : First.Close.bat t.st t.g d.entry r =
      .ok (row, (inputFor t G).layout, OnBytes.Slice.begun t.st t.g G)) :
    (batJ p [d]).decide t [r] gs = .ok (after p t G row) := by
  have he := batE_of_bat t.g (lay p [d] none t [r] gs) d.entry [] r [] row
    (inputFor t G).layout (OnBytes.Slice.begun t.st t.g G) rfl rfl rfl hb
  change ((OnBytes.Slice.begun t.st t.g G).groups[t.g]?).any
    (fun G => G.code == first.1 && G.maskCode == first.2) = true at hx
  simp only [batJ, hp, hi, hc, need, ite_true, bind, Except.bind, he]
  simp [back, afterBat, lay, ho, after, need, hx, bind, Except.bind, pure, Except.pure]


/-- Only record predicates. This is the single BAT record contract to be supplied
by PX-R's record gadgets; none of its fields binds a verdict cell to a predicate.
The row contract says a validated row has the upstream shape; the arithmetic
count, rather than this contract, forces all rows to be validated. -/
structure RecordOk (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (first : Nat × Nat) {n D : Nat} (i : Inputs n D (F P)) : Prop where
  group : t.st.groups[t.g]? = some G
  layout : t.st.layout t.g = some (inputFor t G).layout
  frame : OnBytes.Means.combineFrameAt (OnBytes.Slice.begun t.st t.g G) t.g (inputFor t G) = true
  mask : Batch.OwnBatch.MaskOk (OnBytes.Slice.begun t.st t.g G) (inputFor t G)
  length : (inputFor t G).rows.size = n
  row : ∀ k (hk : k < n), i.data[k].valid = 1 →
    ((OnBytes.Slice.begun t.st t.g G).groups[t.g]?).any
      (fun G' => OnBytes.Means.rowInB (OnBytes.Slice.begun t.st t.g G) G'
        ((inputFor t G).rows[k]'(by omega))) = true
  plan : (guardedProximityTestParts.bat p [d]).planOk = true
  codes : codesFit p t.st = true
  begin : Ground.ok (Ground.beginRunL t.st t.g) = true
  heard : heardChecks d.entry r = true
  noOpen : keyed p [d] gs = []
  range : inRange [d] [r] = true
  post : ∀ row, Own.batch (OnBytes.Slice.begun t.st t.g G) t.g (inputFor t G)
      (word i.x) = some row →
    ((after p t G row).st.groups[t.g]?).any
      (fun G' => G'.code == first.1 && G'.maskCode == first.2) = true ∧
    noKept (after p t G row) = true ∧ H2K.First.gpOk p (after p t G row) = true ∧
      H2K.First.labelsOk p (after p t G row) = true

/-- Raw channel/shape bindings only. No coefficient, sum, predicate, or batch result. -/
structure ViewBindings (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (first : Nat × Nat) (rest : List (Nat × Nat))
    {n D : Nat} (i : Inputs n D (F P)) : Prop where
  pass : t.pass = .nothing
  idx : p.idx = first :: rest
  draw : r.drawn.elems = [(word i.x).triple]
  rows : d.entry.rows = n
  maskLength : Batch.OwnBatch.maskLen (inputFor t G) = D

/-- Arithmetic validation flags give the actual upstream filter count. -/
theorem combineAt_of_rows (S : OnBytes.Statement) (g : Nat) (input : OnBytes.RunInput)
    (hf : OnBytes.Means.combineFrameAt S g input = true)
    (hr : ∀ k (hk : k < input.rows.size),
      (S.groups[g]?).any (fun G => OnBytes.Means.rowInB S G input.rows[k]) = true) :
    OnBytes.Means.combineAt S g input = true := by
  cases hg : S.groups[g]? with
  | none => simp [OnBytes.Means.combineFrameAt, hg] at hf
  | some G =>
    have hall : ∀ row ∈ input.rows.toList, OnBytes.Means.rowInB S G row = true := by
      intro row hm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
      simpa [hg] using hr k (by simpa using hk)
    have he : input.rows.toList.filter (OnBytes.Means.rowInB S G) = input.rows.toList :=
      List.filter_eq_self.mpr hall
    simp [OnBytes.Means.combineAt, hf, OnBytes.Means.combineRowsAt, hg, he]

theorem combOk_of_spec (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64))) (first : Nat × Nat)
    {n D : Nat} (i : Inputs n D (F P)) (hn : n < P)
    (hr : RecordOk p d t G r gs first i) (h : Spec i) : combOk t = true := by
  have hlen := hr.length
  have hc := combineAt_of_rows (OnBytes.Slice.begun t.st t.g G) t.g (inputFor t G)
    hr.frame (fun k hk => hr.row k (by omega)
      (K12BatRows.valid_all i hn h ⟨k, by omega⟩))
  simpa only [combOk, hr.group, hr.layout] using hc

/-- The computed combine guard supplies BX-1's shape contract; batch success is
not an additional hypothesis of the guarded transition. -/
theorem fits_of_record (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64))) (first : Nat × Nat)
    {n D : Nat} (i : Inputs n D (F P)) (hn : n < P)
    (hr : RecordOk p d t G r gs first i) (h : Spec i) :
    Batch.OwnBatch.Fits (OnBytes.Slice.begun t.st t.g G) t.g (inputFor t G) := by
  have hlen := hr.length
  have hc := combineAt_of_rows (OnBytes.Slice.begun t.st t.g G) t.g (inputFor t G)
    hr.frame (fun k hk => hr.row k (by omega)
      (K12BatRows.valid_all i hn h ⟨k, by omega⟩))
  obtain ⟨G', hg, hl, hok, hrows⟩ := OnBytes.Means.combineAt_gives hc
  exact Batch.OwnBatch.fits_of_rowIn
    (S := OnBytes.Slice.begun t.st t.g G) (g := t.g) (G := G')
    (L := (inputFor t G).layout) (rows := (inputFor t G).rows) hg hl hok hrows

/-- BX-1's spec discharges the entire `Own.batch` call. `Ties.mask` is the
named producer spec, from Batch K10-C, not an unnamed coefficient hypothesis. -/
theorem batch_of_spec (S : OnBytes.Statement) (g : Nat) (input : OnBytes.RunInput)
    {n D : Nat} (i : Inputs n D (F P))
    (hn : input.rows.size = n) (hD : Batch.OwnBatch.maskLen input = D)
    (hF : Batch.OwnBatch.Fits S g input) (hM : Batch.OwnBatch.MaskOk S input)
    (ProducerSpec : Batch.OwnBatch.Ties S input (word i.x) (toE i.x)
      (fun k => toE (K12BatRows.dataAt i k).target)
      (fun J k => toE ((K12BatRows.dataAt i k).mask.getD J ⟨0, 0, 0⟩)))
    (h : Spec i) :
    ∃ row, Own.batch S g input (word i.x) = some row ∧
      Batch.OwnBatch.Out input row (toE i.states[n].acc)
        (fun J => toE (i.states[n].mask.getD J ⟨0, 0, 0⟩)) := by
  apply Batch.OwnBatch.batch_of_spec hF hM ProducerSpec
  simpa only [hn, hD] using K12BatRows.chain_spec i h

theorem guarded_bat_of_spec (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (first : Nat × Nat) (rest : List (Nat × Nat)) {n D : Nat} (i : Inputs n D (F P))
    (hn : n < P) (hr : RecordOk p d t G r gs first i)
    (hb : ViewBindings p d t G r first rest i)
    (ProducerSpec : Batch.OwnBatch.Ties (OnBytes.Slice.begun t.st t.g G) (inputFor t G)
      (word i.x) (toE i.x) (fun k => toE (K12BatRows.dataAt i k).target)
      (fun J k => toE ((K12BatRows.dataAt i k).mask.getD J ⟨0, 0, 0⟩)))
    (h : Spec i) :
    (guardedProximityTestParts.bat p [d]).planOk = true ∧
    ∃ row, (guardedProximityTestParts.bat p [d]).decide t [r] gs =
      .ok (after p t G row) ∧
      Batch.OwnBatch.Out (inputFor t G) row (toE i.states[n].acc)
        (fun J => toE (i.states[n].mask.getD J ⟨0, 0, 0⟩)) := by
  have hF := fits_of_record p d t G r gs first i hn hr h
  obtain ⟨row, hbatch, hout⟩ := batch_of_spec _ _ _ i hr.length hb.maskLength hF hr.mask ProducerSpec h
  have hp := hr.post row hbatch
  have hc := combOk_of_spec p d t G r gs first i hn hr h
  have hclose := close_bat_of_batch t.st t.g d.entry r (inputFor t G)
    (OnBytes.Slice.begun t.st t.g G) (word i.x) row hr.begin
    (beginRun_of_checks t G hr.group hr.begin) (heard_of_checks d.entry r _ hr.heard hb.draw)
    (hb.rows.trans hr.length.symm) hbatch
  have hj := batJ_of_bat p d t G r gs first rest row hb.pass hb.idx hr.codes
    hp.1 hr.noOpen hclose
  refine ⟨hr.plan, row, ?_, hout⟩
  change (do
    need "(z): a drawn position is out of its round's range" (inRange [d] [r])
    need "(c): the group is not in order, or a batched row lies outside its members' tables" (combOk t)
    let t' ← (batJ p [d]).decide t [r] gs
    need "(k): behind the batching the claim has a kept form, or the group a kept member" (noKept t')
    need "(g): the group's trees in the record are not those that the place's numbers declare"
      (H2K.First.gpOk p t' && H2K.First.labelsOk p t')
    pure t') = _
  simp [need, hr.range, hc, hj, hp.2.1, hp.2.2.1, hp.2.2.2,
    bind, Except.bind, pure, Except.pure]

/-- Circuit acceptance, with PX-R record checks and Batch's named producer contracts,
refines the deployed guarded part and binds both the target and every mask entry. -/
theorem guarded_bat_of_circuit (p : P12) (d : Fmt.DeclaredRound) (t : T12) (G : OnBytes.Group)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (first : Nat × Nat) (rest : List (Nat × Nat)) (n D : Nat) (hn : n < P) :
    FormalAssertion.Soundness (F P) (main n D)
      (fun i => RecordOk p d t G r gs first i ∧ ViewBindings p d t G r first rest i ∧
        Batch.OwnBatch.Ties (OnBytes.Slice.begun t.st t.g G) (inputFor t G)
          (word i.x) (toE i.x) (fun k => toE (K12BatRows.dataAt i k).target)
          (fun J k => toE ((K12BatRows.dataAt i k).mask.getD J ⟨0, 0, 0⟩)))
      (fun i => (guardedProximityTestParts.bat p [d]).planOk = true ∧
        ∃ row, (guardedProximityTestParts.bat p [d]).decide t [r] gs =
          .ok (after p t G row) ∧
          Batch.OwnBatch.Out (inputFor t G) row (toE i.states[n].acc)
            (fun J => toE (i.states[n].mask.getD J ⟨0, 0, 0⟩))) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hrest⟩ := K12BatRows.soundness n D offset env input_var input hi trivial hh
  exact ⟨guarded_bat_of_spec p d t G r gs first rest input hn hb.1 hb.2.1
    hb.2.2 hs, hrest⟩

end FlashVerify.Lane.Prox.K12Bat
