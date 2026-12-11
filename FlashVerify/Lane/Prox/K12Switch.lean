import FlashVerify.Lane.Prox.K12Front
import FlashVerify.Lane.Prox.K12Group
import FlashVerify.Lane.Enc.SwitchState
import FlashVerify.Lane.Enc.Positions
import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Transcript.Draws
import FlashVerify.Round.Psc

/-!
# K12-6: the CS switch, through L9, and its following batching

The target is `guardedProximityTestParts.switch`, not K2's LOC switch. The
CS element survives the adapter; L9 sees LOC with no element draw. Schedule
checks are circuit constants; message lengths are bound natural counts.

Missing Encoding gadgets have explicit card-named specs: `SW2Spec`,
`SW3Spec`, `SW4Spec`, `SW5Spec`, `K1_1Spec`. `RecordOk` is the PX-R boundary,
on the actual intermediate statements, including row coefficients on pads.
There are no Boolean verdict-cell bindings and no assumed batching sum.
The separate behind-CS bridge uses BX-1's `spec_iff`.

This module creates no cut, fixed row-cell payload, hash, or K2 agreement lemma.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace FlashVerify.Lane.Prox.K12Switch

open FlashVerify.E3
open FlashVerify.Round (tw)
open OnBytes (Statement SingleRows SwitchTarget OracleNotice Positions Row Switched GroupRow)
open VerifiableInference.Desc
open VerifiableInference.Desc.K12

-- (SW-0b `Layout.decode` removed 9 Nov: SwitchState no longer has the SW-0b width API after SW-0e/0g; option A replay carries the form, see K12-6d.)

/-! ## c1-c6: constants of the schedule and counts of actual drawn lists -/

def noticesNZ (T : SwitchTarget) (others : Array OracleNotice) : Nat :=
  (Tw.L9.switchNotices T others).foldl (fun a n => max a n.shape.answers) 0

structure Inputs (F : Type) where
  sendCounts : Ext F
  csElems : F
  columnsLeft : F
deriving ProvableStruct

def Spec (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice)
    (i : Inputs (F P)) : Prop :=
  K12Front.bit (e₁.name == "SEND seed") = 1 ∧
  (e₁.drawNZ : F P) = (noticesNZ T others : F P) ∧
  (e₁.rows : F P) = 0 ∧
  K12Front.bit (e₂.name == "CS") = 1 ∧
  (e₂.drawE : F P) = 1 ∧
  i.sendCounts.c0 = (e₁.drawE : F P) ∧
  i.sendCounts.c1 = (e₁.poss : F P) ∧
  i.sendCounts.c2 = (e₁.trits : F P) ∧
  i.csElems = 1 ∧ i.columnsLeft = 0

def main (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice)
    (i : Var Inputs (F P)) : Circuit (F P) Unit := do
  (.const (K12Front.bit (e₁.name == "SEND seed")) : Expression (F P)) === 1
  (.const (e₁.drawNZ : F P) : Expression (F P)) === .const (noticesNZ T others : F P)
  (.const (e₁.rows : F P) : Expression (F P)) === 0
  (.const (K12Front.bit (e₂.name == "CS")) : Expression (F P)) === 1
  (.const (e₂.drawE : F P) : Expression (F P)) === 1
  i.sendCounts.c0 === .const (e₁.drawE : F P)
  i.sendCounts.c1 === .const (e₁.poss : F P)
  i.sendCounts.c2 === .const (e₁.trits : F P)
  i.csElems === 1
  i.columnsLeft === 0

instance elaborated (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice) :
    ElaboratedCircuit (F P) Inputs unit (main e₁ e₂ T others) := by elaborate_circuit

theorem soundness (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice) :
    FormalAssertion.Soundness (F P) (main e₁ e₂ T others) (fun _ => True)
      (Spec e₁ e₂ T others) := by
  circuit_proof_start [main]
  exact h_holds

theorem completeness (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice) :
    FormalAssertion.Completeness (F P) (main e₁ e₂ T others) (fun _ => True)
      (Spec e₁ e₂ T others) := by
  circuit_proof_start [main]
  exact h_spec

def circuit (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice) :
    FormalAssertion (F P) Inputs where
  main := main e₁ e₂ T others
  Spec := Spec e₁ e₂ T others
  soundness := soundness e₁ e₂ T others
  completeness := completeness e₁ e₂ T others

/-- These are data/length bindings, never encodings of record-check verdicts. -/
structure Bindings (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (left : List Tw.L9.Col) (i : Inputs (F P)) : Prop where
  elems : i.sendCounts.c0 = (r₁.drawn.elems.length : F P)
  poss : i.sendCounts.c1 = (r₁.drawn.poss.length : F P)
  trits : i.sendCounts.c2 = (r₁.drawn.trits.length : F P)
  cs : i.csElems = (r₂.drawn.elems.length : F P)
  columns : i.columnsLeft = (left.length : F P)
  small : e₁.drawNZ < P ∧ noticesNZ T others < P ∧ e₁.rows < P ∧ e₂.drawE < P ∧
    e₁.drawE < P ∧ e₁.poss < P ∧ e₁.trits < P ∧
    r₁.drawn.elems.length < P ∧ r₁.drawn.poss.length < P ∧ r₁.drawn.trits.length < P ∧
    r₂.drawn.elems.length < P ∧ left.length < P

structure Checks (e₁ e₂ : Fmt.Entry) (T : SwitchTarget) (others : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) : Prop where
  c1 : e₁.name = "SEND seed"
  c2 : e₁.drawNZ = noticesNZ T others
  c3 : H2K.fitsE e₁ r₁ = true
  o4 : e₁.rows = 0
  c4 : e₂.name = "CS"
  c5 : e₂.drawE = 1
  c6 : r₂.drawn.elems.length = 1

theorem checks_of_spec {e₁ e₂ : Fmt.Entry} {T : SwitchTarget} {others : Array OracleNotice}
    {r₁ r₂ : Fmt.RoundView} {left : List Tw.L9.Col} {i : Inputs (F P)}
    (hb : Bindings e₁ e₂ T others r₁ r₂ left i) (hs : Spec e₁ e₂ T others i) :
    Checks e₁ e₂ T others r₁ r₂ ∧ left = [] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ := hb.small
  have z : 0 < P := by decide
  have o : 1 < P := by decide
  refine ⟨⟨?_, K12Front.nat_eq_of_cast_eq s1 s2 h2, ?_,
    K12Front.nat_eq_of_cast_eq s3 z h3, ?_, K12Front.nat_eq_of_cast_eq s4 o h5,
    K12Front.nat_eq_of_cast_eq s11 o (hb.cs.symm.trans h9)⟩, ?_⟩
  · exact beq_iff_eq.mp ((K12Front.bit_eq_one _).mp h1)
  · have a := K12Front.nat_eq_of_cast_eq s8 s5 (hb.elems.symm.trans h6)
    have b := K12Front.nat_eq_of_cast_eq s9 s6 (hb.poss.symm.trans h7)
    have c := K12Front.nat_eq_of_cast_eq s10 s7 (hb.trits.symm.trans h8)
    simp [H2K.fitsE, a, b, c]
  · exact beq_iff_eq.mp ((K12Front.bit_eq_one _).mp h4)
  · exact List.eq_nil_of_length_eq_zero (K12Front.nat_eq_of_cast_eq s12 z (hb.columns.symm.trans h10))

/-! ## CS element decode: use the existing limb-word draw gadget -/

abbrev csDecode := FlashVerify.Transcript.Draws.DrawE

theorem cs_decode {x : FlashVerify.Transcript.Draws.W3 (F P)} {theta : Ext (F P)}
    (hs : FlashVerify.Transcript.Draws.DrawESpec x theta) :
    toE theta = tw (OnBytes.E.ofTriple (x.a.toU, x.b.toU, x.c.toU)) := by
  apply Code.Cubic.ext
  · exact FlashVerify.Transcript.Draws.val_eq_of hs.1.2
  · exact FlashVerify.Transcript.Draws.val_eq_of hs.2.1.2
  · exact FlashVerify.Transcript.Draws.val_eq_of hs.2.2.2

/-- Soundness of the actual existing decoder, with K12's saved-theta reading. -/
theorem csDecode_soundness :
    GeneralFormalCircuit.Soundness (Input := FlashVerify.Transcript.Draws.W3) (Output := Ext)
      (F P) FlashVerify.Transcript.Draws.drawEMain (fun x _ => x.a.Ok ∧ x.b.Ok ∧ x.c.Ok)
      (fun x theta _ => toE theta = tw (OnBytes.E.ofTriple (x.a.toU, x.b.toU, x.c.toU))) := by
  intro offset env input_var input hi ha hh
  obtain ⟨hs, hreq⟩ := csDecode.soundness offset env input_var input hi ha hh
  exact ⟨cs_decode hs, hreq⟩

/-! ## The exact SwIn adapter and missing Encoding-card boundaries -/

def swInput (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (ids : Array Nat) (took : Nat) (d₂ : Desc.Plain.DState Unit)
    (e₂ : Fmt.Entry) (r₂ : Fmt.RoundView) : Tw.L9.SwIn :=
  { st := d₂.st, book := d₂.book, firstTree := s.p.firstTree, opened := d₂.opened,
    old := old, T := T, grp := dst, ids := ids, entry := { e₂ with name := "LOC", drawE := 0 },
    settled := true, drawn := { r₂.drawn with elems := [] },
    itemsLeft := r₂.vals.length - took }

theorem swInput_adapter (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (ids : Array Nat) (took : Nat) (d₂ : Desc.Plain.DState Unit)
    (e₂ : Fmt.Entry) (r₂ : Fmt.RoundView) :
    (swInput s old T dst ids took d₂ e₂ r₂).entry.name = "LOC" ∧
    (swInput s old T dst ids took d₂ e₂ r₂).entry.drawE = 0 ∧
    (swInput s old T dst ids took d₂ e₂ r₂).drawn.elems = [] ∧
    (swInput s old T dst ids took d₂ e₂ r₂).drawn.poss = r₂.drawn.poss ∧
    (swInput s old T dst ids took d₂ e₂ r₂).settled = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- SW-4, Encoding: the target guard (the gadget is absent on this branch). -/
def SW4Spec (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) : Prop :=
  Tw.L9.switchGuard s.d.st old T = true

/-- K1-1, Encoding: the send gadget's complete result, not a locally claimed circuit. -/
def K1_1Spec (s : H2K.PS) (T : SwitchTarget) (others : Array OracleNotice)
    (r₁ r₂ : Fmt.RoundView) (ids : Array Nat) (seeds answers : List OnBytes.E)
    (took : Nat) (d₂ : Desc.Plain.DState Unit) : Prop :=
  Desc.Plain.sendP Ground.groundG s.p false s.d (Tw.L9.switchNotices T others) r₁ r₂ =
    some (ids, seeds, answers, took, d₂)

/-- SW-2, Encoding: the LOC close/shape checks, after the CS adapter. -/
def SW2Spec (i : Tw.L9.SwIn) (logN : Nat) (pos : Positions) : Prop :=
  Tw.L9.locPositions i logN = .ok pos

/-- SW-3, Encoding: the opened old rows and the exact book/column consumption. -/
def SW3Spec (i : Tw.L9.SwIn) (pos : Positions) (B : OnBytes.TreeBook)
    (left : List Tw.L9.Col) (y : Array OnBytes.E) : Prop :=
  Tw.L9.readOld i pos = .ok (B, left, y)

def switched (i : Tw.L9.SwIn) (pos : Positions) : Switched :=
  { g := i.ids.getD 0 OnBytes.noId, kept := i.ids.extract 1 (1 + i.T.kept.size),
    others := i.ids.extract (1 + i.T.kept.size) i.ids.size, positions := pos }

/-- The L9 ledger update, before any joining. -/
def closed (i : Tw.L9.SwIn) (pos : Positions) : Statement :=
  if 0 < i.T.shape.maskRows then
    { i.st with oracles := i.st.oracles.modify (switched i pos).g fun x =>
      { x with ledger := x.ledger.map fun l => { l with closed := true } } }
  else i.st

def joined (S : Statement) (g o : Nat) (kept : Bool) : Statement :=
  match S.groups[g]? with
  | none => S
  | some G => OnBytes.Slice.withMessageInGroup S g o kept G

def joinKept (g : Nat) (S : Statement) : List (Nat × OnBytes.KeptTarget) → Statement
  | [] => S
  | p :: ps => joinKept g (joined S g p.1 p.2.keptAgain) ps

def JoinsOk (g : Nat) (S : Statement) : List (Nat × OnBytes.KeptTarget) → Prop
  | [] => True
  | p :: ps => Ground.ok (Ground.joinL S g p.1 p.2.keptAgain) = true ∧
      JoinsOk g (joined S g p.1 p.2.keptAgain) ps

def mainJoined (i : Tw.L9.SwIn) (pos : Positions) : Statement :=
  joined (closed i pos) i.grp (switched i pos).g false

def allJoined (i : Tw.L9.SwIn) (pos : Positions) : Statement :=
  joinKept i.grp (mainJoined i pos) (((switched i pos).kept.zip i.T.kept).toList)

def RowsOk (g : Nat) (S : Statement) : List Row → Prop
  | [] => True
  | r :: rs => Ground.ok (Ground.rowL S g r) = true ∧
      RowsOk g (OnBytes.Slice.withRow S g r) rs

/-- SW-5, Encoding: the rows' computation, including all coefficients and targets. -/
def SW5Spec (i : Tw.L9.SwIn) (pos : Positions) (y : Array OnBytes.E) (rows : List Row) : Prop :=
  Tw.K2.rowsMade (allJoined i pos) i.old i.T (switched i pos).g (switched i pos).kept pos y =
    some rows

/-- PX-R owns the record predicates, on *each updated statement*. No verdict cells. -/
structure RecordOk (i : Tw.L9.SwIn) (pos : Positions) (rows : List Row) : Prop where
  ledger : 0 < i.T.shape.maskRows → (switched i pos).g < i.st.oracles.size
  mainJoin : Ground.ok (Ground.joinL (closed i pos) i.grp (switched i pos).g false) = true
  keptJoins : JoinsOk i.grp (mainJoined i pos) (((switched i pos).kept.zip i.T.kept).toList)
  group : ∃ G, (allJoined i pos).groups[i.grp]? = some G ∧ G.inRun = false
  rows : RowsOk i.grp (allJoined i pos) rows

theorem joinS_of_record (S : Statement) (g o : Nat) (kept : Bool)
    (h : Ground.ok (Ground.joinL S g o kept) = true) :
    Tw.L9.joinS S g o kept = .ok (joined S g o kept) := by
  cases hg : S.groups[g]? with
  | none => simp [Ground.ok, Ground.joinL, hg] at h
  | some G =>
    cases hx : S.oracles[o]? with
    | none => simp [Ground.ok, Ground.joinL, hx] at h
    | some x =>
      simp only [Ground.ok, Ground.joinL, hg, hx, Ground.has, List.all_cons,
        List.all_nil, Bool.and_eq_true, Option.isSome_some, true_and, and_true,
        Bool.not_eq_true', Option.map_some, Option.getD_some] at h
      rcases h with ⟨hs, hr, hc, hm, hn, hk⟩
      simp only [Tw.L9.joinS, hg, hx, hs, hr, hc, hm, hn, hk, joined,
        OnBytes.Slice.withMessageInGroup, Bool.not_false, Bool.not_true,
        Bool.and_true, Bool.false_eq_true, if_false]

theorem joinKept_of_record (g : Nat) (ps : List (Nat × OnBytes.KeptTarget)) (S : Statement)
    (h : JoinsOk g S ps) :
    ps.foldlM (fun s p => Tw.L9.joinS s g p.1 p.2.keptAgain) S = .ok (joinKept g S ps) := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih =>
    change (Tw.L9.joinS S g p.1 p.2.keptAgain >>= _) = _
    rw [joinS_of_record S g p.1 p.2.keptAgain h.1]
    exact ih _ h.2

theorem addRowS_of_record (S : Statement) (g : Nat) (row : Row)
    (h : Ground.ok (Ground.rowL S g row) = true) :
    Tw.L9.addRowS S g row = .ok (OnBytes.Slice.withRow S g row) := by
  cases hg : S.groups[g]? with
  | none => simp [Ground.ok, Ground.rowL, hg] at h
  | some G =>
    simp only [Ground.ok, Ground.rowL, hg, Ground.has, List.all_cons,
      List.all_nil, Bool.and_eq_true, Option.isSome_some, true_and, and_true,
      Bool.not_eq_true', Option.map_some, Option.getD_some] at h
    rcases h with ⟨hr, hk, ht, hu, hw, hf, hp⟩
    simp [Tw.L9.addRowS, hg, hr, hk, ht, hu, hw, hf, hp, OnBytes.Slice.withRow]

theorem addRows_of_record (g : Nat) (rows : List Row) (S : Statement)
    (h : RowsOk g S rows) :
    rows.foldlM (fun s r => Tw.L9.addRowS s g r) S = .ok (OnBytes.Slice.withRows S g rows) := by
  induction rows generalizing S with
  | nil => rfl
  | cons r rs ih =>
    change (Tw.L9.addRowS S g r >>= _) = _
    rw [addRowS_of_record S g r h.1]
    exact ih _ h.2

def swOutput (i : Tw.L9.SwIn) (pos : Positions) (B : OnBytes.TreeBook)
    (left : List Tw.L9.Col) (rows : List Row) : Tw.L9.SwOut :=
  ⟨OnBytes.Slice.withRows (allJoined i pos) i.grp rows, B, left, switched i pos⟩

theorem swOutput_rows (i : Tw.L9.SwIn) (pos : Positions) (B : OnBytes.TreeBook)
    (left : List Tw.L9.Col) (rows : List Row) (G : OnBytes.Group)
    (hg : (allJoined i pos).groups[i.grp]? = some G) :
    (swOutput i pos B left rows).st.groups[i.grp]? =
      some { G with rows := G.rows ++ rows.toArray } :=
  OnBytes.Slice.withRows_group i.grp rows (allJoined i pos) G hg

theorem swOutput_frame (i : Tw.L9.SwIn) (pos : Positions) (B : OnBytes.TreeBook)
    (left : List Tw.L9.Col) (rows : List Row) :
    (swOutput i pos B left rows).st.oracles = (allJoined i pos).oracles ∧
    (swOutput i pos B left rows).st.codes = (allJoined i pos).codes ∧
    (swOutput i pos B left rows).book = B ∧
    (swOutput i pos B left rows).opened = left :=
  ⟨(OnBytes.Slice.withRows_oracles i.grp rows (allJoined i pos)).1,
   (OnBytes.Slice.withRows_oracles i.grp rows (allJoined i pos)).2, rfl, rfl⟩

theorem switchBehind_of_specs (i : Tw.L9.SwIn) (code : OnBytes.Code)
    (pos : Positions) (B : OnBytes.TreeBook) (left : List Tw.L9.Col)
    (y : Array OnBytes.E) (rows : List Row)
    (hcode : i.st.codes.base[i.old.code]? = some code)
    (SW2 : SW2Spec i code.logN pos) (SW3 : SW3Spec i pos B left y)
    (SW5 : SW5Spec i pos y rows) (recordOk : RecordOk i pos rows) :
    Tw.L9.switchBehind i = .ok (swOutput i pos B left rows) := by
  change Tw.L9.locPositions i code.logN = .ok pos at SW2
  change Tw.L9.readOld i pos = .ok (B, left, y) at SW3
  change Tw.K2.rowsMade (allJoined i pos) i.old i.T (switched i pos).g
    (switched i pos).kept pos y = some rows at SW5
  have hj := joinS_of_record (closed i pos) i.grp (switched i pos).g false recordOk.mainJoin
  have hk := joinKept_of_record i.grp (((switched i pos).kept.zip i.T.kept).toList)
    (mainJoined i pos) recordOk.keptJoins
  rw [Array.foldlM_toList] at hk
  have ha := addRows_of_record i.grp rows (allJoined i pos) recordOk.rows
  obtain ⟨G, hg, hr⟩ := recordOk.group
  by_cases hm : 0 < i.T.shape.maskRows
  · have hb := recordOk.ledger hm
    simp [switched] at hb
    simp [allJoined, mainJoined, closed, hm, switched] at hj hk hg SW5 ha
    simp [Tw.L9.switchBehind, hcode, SW2, SW3, hm, hb, hj, hk, hg, hr, SW5, ha,
      swOutput, allJoined, mainJoined, closed, switched,
      bind, Except.bind, pure, Except.pure]
  · simp [allJoined, mainJoined, closed, hm, switched] at hj hk hg SW5 ha
    simp [Tw.L9.switchBehind, hcode, SW2, SW3, hm, hj, hk, hg, hr, SW5, ha,
      swOutput, allJoined, mainJoined, closed, switched,
      bind, Except.bind, pure, Except.pure]

def nextPS (s : H2K.PS) (e₂ : Fmt.Entry) (es : List Fmt.Entry) (rs : List Fmt.RoundView)
    (d₂ : Desc.Plain.DState Unit) (o : Tw.L9.SwOut) : H2K.PS :=
  { s with d := { d₂ with st := o.st, book := o.book, opened := o.opened }, entries := es, rounds := rs, last := some e₂, asked := false }

theorem nextPS_frame (s : H2K.PS) (e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (d₂ : Desc.Plain.DState Unit) (o : Tw.L9.SwOut) :
    (nextPS s e₂ es rs d₂ o).d.roots = d₂.roots ∧
    (nextPS s e₂ es rs d₂ o).d.loc = d₂.loc ∧
    (nextPS s e₂ es rs d₂ o).p = s.p ∧
    (nextPS s e₂ es rs d₂ o).later = s.later ∧
    (nextPS s e₂ es rs d₂ o).cur = s.cur ∧
    (nextPS s e₂ es rs d₂ o).last = some e₂ ∧
    (nextPS s e₂ es rs d₂ o).asked = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nextPS_debt (s : H2K.PS) (e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (rs : List Fmt.RoundView) (d₂ : Desc.Plain.DState Unit) (o : Tw.L9.SwOut) :
    (nextPS s e₂ es rs d₂ o).owed = if e₂.rows == 0 then none else some e₂.rows := by
  simp [nextPS, H2K.PS.owed]

theorem switchE_withoutTheta (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (others : Array OracleNotice) (e₁ e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (r₁ r₂ : Fmt.RoundView) (rs : List Fmt.RoundView)
    (he : s.entries = e₁ :: e₂ :: es) (hr : s.rounds = r₁ :: r₂ :: rs) :
    H2K.switchE old T dst others false s =
      .error "switch (f1): the form without theta is not served" := by
  simp [H2K.switchE, he, hr, H2K.need, bind, Except.bind]

theorem switchE_of_specs (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (others : Array OracleNotice) (e₁ e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (r₁ r₂ : Fmt.RoundView) (rs : List Fmt.RoundView) (x : Fmt.Ext)
    (ids : Array Nat) (seeds answers : List OnBytes.E) (took : Nat)
    (d₂ : Desc.Plain.DState Unit) (o : Tw.L9.SwOut)
    (he : s.entries = e₁ :: e₂ :: es) (hr : s.rounds = r₁ :: r₂ :: rs)
    (hdebt : s.last = none) (hc : Checks e₁ e₂ T others r₁ r₂)
    (hx : r₂.drawn.elems = [x]) (SW4 : SW4Spec s old T)
    (K1_1 : K1_1Spec s T others r₁ r₂ ids seeds answers took d₂)
    (hbehind : Tw.L9.switchBehind (swInput s old T dst ids took d₂ e₂ r₂) = .ok o) :
    H2K.switchE old T dst others true s =
      .ok ((o.out, OnBytes.E.ofTriple x), nextPS s e₂ es rs d₂ o) := by
  change Tw.L9.switchGuard s.d.st old T = true at SW4
  change Desc.Plain.sendP Ground.groundG s.p false s.d (Tw.L9.switchNotices T others) r₁ r₂ =
    some (ids, seeds, answers, took, d₂) at K1_1
  simp only [swInput] at hbehind
  simp [H2K.switchE, he, hr, H2K.need, H2K.PS.owed, hdebt,
    SW4, hc.c1, hc.c2, hc.c3, hc.o4, hc.c4, hc.c5,
    noticesNZ, K1_1, H2K.opt, hx, nextPS, hbehind,
    bind, Except.bind, pure, Except.pure, Except.mapError]

/-- Data returned by the shared Encoding gadgets, not extra circuit verdicts. -/
structure Witness where
  ids : Array Nat
  seeds : List OnBytes.E
  answers : List OnBytes.E
  took : Nat
  sent : Desc.Plain.DState Unit
  code : OnBytes.Code
  pos : Positions
  book : OnBytes.TreeBook
  left : List Tw.L9.Col
  symbols : Array OnBytes.E
  rows : List Row

def Witness.swIn (w : Witness) (s : H2K.PS) (old : SingleRows) (T : SwitchTarget)
    (dst : Nat) (e₂ : Fmt.Entry) (r₂ : Fmt.RoundView) : Tw.L9.SwIn :=
  swInput s old T dst w.ids w.took w.sent e₂ r₂

def Witness.swOut (w : Witness) (i : Tw.L9.SwIn) : Tw.L9.SwOut :=
  swOutput i w.pos w.book w.left w.rows

/-- Each field names its card owner. `recordOk` is the single PX-R obligation. -/
structure Dependencies (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (others : Array OracleNotice) (e₂ : Fmt.Entry) (r₁ r₂ : Fmt.RoundView)
    (w : Witness) : Prop where
  SW4 : SW4Spec s old T
  K1_1 : K1_1Spec s T others r₁ r₂ w.ids w.seeds w.answers w.took w.sent
  code : w.sent.st.codes.base[old.code]? = some w.code
  SW2 : SW2Spec (w.swIn s old T dst e₂ r₂) w.code.logN w.pos
  SW3 : SW3Spec (w.swIn s old T dst e₂ r₂) w.pos w.book w.left w.symbols
  SW5 : SW5Spec (w.swIn s old T dst e₂ r₂) w.pos w.symbols w.rows
  recordOk : RecordOk (w.swIn s old T dst e₂ r₂) w.pos w.rows

theorem switchE_of_spec (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (others : Array OracleNotice) (e₁ e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (r₁ r₂ : Fmt.RoundView) (rs : List Fmt.RoundView) (w : Witness) (i : Inputs (F P))
    (he : s.entries = e₁ :: e₂ :: es) (hr : s.rounds = r₁ :: r₂ :: rs)
    (hdebt : s.last = none) (dep : Dependencies s old T dst others e₂ r₁ r₂ w)
    (hb : Bindings e₁ e₂ T others r₁ r₂ w.left i) (hs : Spec e₁ e₂ T others i) :
    ∃ x : Fmt.Ext, r₂.drawn.elems = [x] ∧ w.left = [] ∧
      H2K.switchE old T dst others true s =
        .ok (((w.swOut (w.swIn s old T dst e₂ r₂)).out, OnBytes.E.ofTriple x),
          nextPS s e₂ es rs w.sent (w.swOut (w.swIn s old T dst e₂ r₂))) := by
  obtain ⟨hc, hl⟩ := checks_of_spec hb hs
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hc.c6
  refine ⟨x, hx, hl, ?_⟩
  exact switchE_of_specs s old T dst others e₁ e₂ es r₁ r₂ rs x w.ids w.seeds w.answers w.took
    w.sent _ he hr hdebt hc hx dep.SW4 dep.K1_1
    (switchBehind_of_specs _ w.code w.pos w.book w.left w.symbols w.rows dep.code
      dep.SW2 dep.SW3 dep.SW5 dep.recordOk)

theorem switchE_of_circuit (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (others : Array OracleNotice) (e₁ e₂ : Fmt.Entry) (es : List Fmt.Entry)
    (r₁ r₂ : Fmt.RoundView) (rs : List Fmt.RoundView) (w : Witness)
    (he : s.entries = e₁ :: e₂ :: es) (hr : s.rounds = r₁ :: r₂ :: rs)
    (hdebt : s.last = none) (dep : Dependencies s old T dst others e₂ r₁ r₂ w) :
    FormalAssertion.Soundness (F P) (main e₁ e₂ T others)
      (Bindings e₁ e₂ T others r₁ r₂ w.left)
      (fun _ => ∃ x : Fmt.Ext, r₂.drawn.elems = [x] ∧ w.left = [] ∧
        H2K.switchE old T dst others true s =
          .ok (((w.swOut (w.swIn s old T dst e₂ r₂)).out, OnBytes.E.ofTriple x),
            nextPS s e₂ es rs w.sent (w.swOut (w.swIn s old T dst e₂ r₂)))) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hreq⟩ := soundness e₁ e₂ T others offset env input_var input hi trivial hh
  exact ⟨switchE_of_spec s old T dst others e₁ e₂ es r₁ r₂ rs w input he hr hdebt dep hb hs, hreq⟩

/-! ## Guarded switchJ: SW-1 discharges guard (z) on both actual rounds -/

def nextT (t : T12) (s : H2K.PS) (out : Switched) (theta : OnBytes.E) (dst : Nat) : T12 :=
  { t with st := s.d.st, book := s.d.book, roots := s.d.roots, pass := .switched out theta dst, mask := t.mask }

def switchedNext (t : T12) (s : H2K.PS) (old : SingleRows) (T : SwitchTarget) (dst : Nat)
    (e₂ : Fmt.Entry) (r₂ : Fmt.RoundView) (w : Witness) (x : Fmt.Ext) : T12 :=
  let o := w.swOut (w.swIn s old T dst e₂ r₂)
  nextT t (nextPS s e₂ [] [] w.sent o) o.out (OnBytes.E.ofTriple x) dst

def stageOthers (p : P12) (n : OnBytes.Params.IoppStage) (last : Bool) : Array OracleNotice :=
  if !p.early then #[]
  else if last then #[OnBytes.baseMaskNotice n.code n.maskCode 1 0]
  else #[OnBytes.foldMaskNotice (OnBytes.ioppFoldShape n {})]

theorem inRange_of_positions {e₁ e₂ : Fmt.DeclaredRound} {r₁ r₂ : Fmt.RoundView}
    {m₁ m₂ : Nat} {xs₁ : ProvableVector FlashVerify.Narrow.Word m₁ (F P)}
    {xs₂ : ProvableVector FlashVerify.Narrow.Word m₂ (F P)}
    {ys₁ : fields m₁ (F P)} {ys₂ : fields m₂ (F P)}
    (SW1a : FlashVerify.Lane.Enc.Positions.Spec e₁.entry.logN m₁ xs₁ ys₁)
    (SW1b : FlashVerify.Lane.Enc.Positions.Spec e₂.entry.logN m₂ xs₂ ys₂)
    (h₁ : r₁.drawn.poss = FlashVerify.Lane.Enc.Positions.drawsOf ys₁)
    (h₂ : r₂.drawn.poss = FlashVerify.Lane.Enc.Positions.drawsOf ys₂) :
    inRange [e₁, e₂] [r₁, r₂] = true := by
  simp only [inRange, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true]
  exact ⟨h₁.symm ▸ FlashVerify.Lane.Enc.Positions.g34 SW1a,
    h₂.symm ▸ FlashVerify.Lane.Enc.Positions.g34 SW1b⟩

theorem guarded_switch_of_switchE (p : P12) (j : Nat) (cur next : Fmt.M1.Stage)
    (last : Bool) (cut : List Fmt.DeclaredRound) (t : T12)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (old : SingleRows) (dst : Nat) (n : OnBytes.Params.IoppStage)
    (s' : H2K.PS) (out : Switched) (theta : OnBytes.E)
    (hp : t.pass = .single old dst) (hn : stageAt p (j + 1) next = some n)
    (hplan : noStored cut = true) (hwidth : cut.all (fun d => decide (d.entry.logN ≤ 32)) = true)
    (hz : inRange cut rs = true)
    (hswitch : H2K.switchE old
      (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) dst (stageOthers p n last)
      true (lay p cut none t rs gs) = .ok ((out, theta), s'))
    (he : s'.entries = []) (hr : s'.rounds = []) (hc : s'.d.opened = []) :
    (guardedProximityTestParts.switch p j cur next last cut).planOk = true ∧
    (guardedProximityTestParts.switch p j cur next last cut).decide t rs gs =
      .ok (nextT t s' out theta dst) := by
  constructor
  · change (noStored cut && cut.all (fun d => decide (d.entry.logN ≤ 32))) = true
    simp only [hplan, hwidth, Bool.and_true]
  · change (ranged cut (switchJ p j cur next last cut)).decide t rs gs = _
    simp only [ranged, hz, need, if_true]
    simp only [switchJ, hp, hn]
    change (H2K.switchE old _ dst (stageOthers p n last) true _ >>= _) = _
    rw [hswitch]
    simp [back, need, he, hr, hc, nextT, bind, Except.bind, pure, Except.pure]

/-- Evidence supplied by the *proved* SW-1 circuit, bound to the round's draws.
The circuit is `Enc.Positions.circuit`; this is its named spec, not a new axiom. -/
def SW1Spec (d : Fmt.DeclaredRound) (r : Fmt.RoundView) : Prop :=
  ∃ (m : Nat) (xs : ProvableVector FlashVerify.Narrow.Word m (F P)) (ys : fields m (F P)),
    FlashVerify.Lane.Enc.Positions.Spec d.entry.logN m xs ys ∧
      r.drawn.poss = FlashVerify.Lane.Enc.Positions.drawsOf ys

theorem guarded_switch_of_spec (p : P12) (j : Nat) (cur next : Fmt.M1.Stage)
    (last : Bool) (d₁ d₂ : Fmt.DeclaredRound) (t : T12) (r₁ r₂ : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (old : SingleRows) (dst : Nat) (n : OnBytes.Params.IoppStage)
    (w : Witness) (i : Inputs (F P))
    (hp : t.pass = .single old dst) (hn : stageAt p (j + 1) next = some n)
    (hplan : noStored [d₁, d₂] = true)
    (hwidth : [d₁, d₂].all (fun d => decide (d.entry.logN ≤ 32)) = true)
    (SW1a : SW1Spec d₁ r₁) (SW1b : SW1Spec d₂ r₂)
    (dep : Dependencies (lay p [d₁, d₂] none t [r₁, r₂] gs) old
      (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) dst
      (stageOthers p n last) d₂.entry r₁ r₂ w)
    (hb : Bindings d₁.entry d₂.entry
      (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers)
      (stageOthers p n last) r₁ r₂ w.left i)
    (hs : Spec d₁.entry d₂.entry
      (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) (stageOthers p n last) i) :
    (guardedProximityTestParts.switch p j cur next last [d₁, d₂]).planOk = true ∧
    ∃ x, r₂.drawn.elems = [x] ∧
      (guardedProximityTestParts.switch p j cur next last [d₁, d₂]).decide t [r₁, r₂] gs =
        .ok (switchedNext t (lay p [d₁, d₂] none t [r₁, r₂] gs) old
          (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) dst d₂.entry r₂ w x) := by
  obtain ⟨m₁, xs₁, ys₁, h₁, b₁⟩ := SW1a
  obtain ⟨m₂, xs₂, ys₂, h₂, b₂⟩ := SW1b
  have hz := inRange_of_positions h₁ h₂ b₁ b₂
  obtain ⟨x, hx, hl, hsw⟩ := switchE_of_spec (lay p [d₁, d₂] none t [r₁, r₂] gs) old
    (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) dst (stageOthers p n last)
    d₁.entry d₂.entry [] r₁ r₂ [] w i rfl rfl rfl dep hb hs
  have h := guarded_switch_of_switchE p j cur next last [d₁, d₂] t [r₁, r₂] gs old dst n
    _ _ (OnBytes.E.ofTriple x) hp hn hplan hwidth hz hsw rfl rfl hl
  exact ⟨h.1, x, hx, h.2⟩

theorem guarded_switch_of_circuit (p : P12) (j : Nat) (cur next : Fmt.M1.Stage)
    (last : Bool) (d₁ d₂ : Fmt.DeclaredRound) (t : T12) (r₁ r₂ : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (old : SingleRows) (dst : Nat) (n : OnBytes.Params.IoppStage)
    (w : Witness) (hp : t.pass = .single old dst) (hn : stageAt p (j + 1) next = some n)
    (hplan : noStored [d₁, d₂] = true)
    (hwidth : [d₁, d₂].all (fun d => decide (d.entry.logN ≤ 32)) = true)
    (SW1a : SW1Spec d₁ r₁) (SW1b : SW1Spec d₂ r₂)
    (dep : Dependencies (lay p [d₁, d₂] none t [r₁, r₂] gs) old
      (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers) dst
      (stageOthers p n last) d₂.entry r₁ r₂ w) :
    FormalAssertion.Soundness (F P)
      (main d₁.entry d₂.entry (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers)
        (stageOthers p n last))
      (Bindings d₁.entry d₂.entry (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers)
        (stageOthers p n last) r₁ r₂ w.left)
      (fun _ => (guardedProximityTestParts.switch p j cur next last [d₁, d₂]).planOk = true ∧
        ∃ x, r₂.drawn.elems = [x] ∧
          (guardedProximityTestParts.switch p j cur next last [d₁, d₂]).decide t [r₁, r₂] gs =
            .ok (switchedNext t (lay p [d₁, d₂] none t [r₁, r₂] gs) old
              (OnBytes.switchTargetStage n.code n.maskCode n.k n.h p.answers)
              dst d₂.entry r₂ w x)) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hreq⟩ := soundness _ _ _ _ offset env input_var input hi trivial hh
  exact ⟨guarded_switch_of_spec p j cur next last d₁ d₂ t r₁ r₂ gs old dst n w input
    hp hn hplan hwidth SW1a SW1b dep hb hs, hreq⟩

/-! ## Behind CS: BX-1 computes the batch; PX-R owns begin-run records -/

namespace Behind
open FlashVerify.Lane.Batch

def input (t : T12) (G : OnBytes.Group) : OnBytes.RunInput :=
  ⟨Own.layoutOf t.st G, OnBytes.Slice.runRows t.st G⟩

/-- One named PX-R obligation for this part. -/
def RecordOk (t : T12) (g : Nat) : Prop := Ground.ok (Ground.beginRunL t.st g) = true

def beginState (p : P12) (cut : List Fmt.DeclaredRound) (t : T12) (g : Nat)
    (G : OnBytes.Group) : H2K.PS :=
  { K12Group.laid p cut t [] [] with
    d := { (K12Group.laid p cut t [] []).d with st := OnBytes.Slice.begun t.st g G } }

theorem begin_of_record (p : P12) (cut : List Fmt.DeclaredRound) (t : T12)
    (g : Nat) (G : OnBytes.Group) (hg : t.st.groups[g]? = some G) (recordOk : RecordOk t g) :
    H2K.beginRunE g (K12Group.laid p cut t [] []) =
      .ok (input t G, beginState p cut t g G) := by
  change Ground.ok (Ground.beginRunL t.st g) = true at recordOk
  simp [H2K.beginRunE, H2K.opt, Ground.beginRunP, recordOk,
    K12Group.laid, lay, hg, input, beginState, Except.map]

theorem batch_of_spec (t : T12) (g : Nat) (G : OnBytes.Group) (theta : OnBytes.E)
    (xv : Cb.Gl.E) (T : Nat → Cb.Gl.E) (M : Nat → Nat → Cb.Gl.E)
    (outT : Cb.Gl.E) (outD : Nat → Cb.Gl.E)
    (BX1Fits : OwnBatch.Fits (OnBytes.Slice.begun t.st g G) g (input t G))
    (BX1Mask : OwnBatch.MaskOk (OnBytes.Slice.begun t.st g G) (input t G))
    (BX1Ties : OwnBatch.Ties (OnBytes.Slice.begun t.st g G) (input t G) theta xv T M)
    (BX1 : OwnBatch.Spec (input t G).rows.size (OwnBatch.maskLen (input t G)) xv T M outT outD) :
    ∃ row, Own.batch (OnBytes.Slice.begun t.st g G) g (input t G) theta = some row ∧
      OwnBatch.Out (input t G) row outT outD :=
  (OwnBatch.spec_iff BX1Fits BX1Mask BX1Ties).mp BX1

def nextState (p : P12) (t : T12) (g : Nat) (G : OnBytes.Group)
    (out : Switched) (row : GroupRow) : T12 :=
  { t with st := OnBytes.Slice.begun t.st g G, pass := .claim row (input t G).layout, mask := if p.early then out.others[0]? else none }

/-- BX-1's sums, plus the circuited CS debt check, give the *actual* batBehind
transition. No `Own.batch = some row` premise and no begin-check flag cells. -/
theorem guarded_behind_of_spec (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (g : Nat) (G : OnBytes.Group)
    (out : Switched) (theta : OnBytes.E)
    (hp : t.pass = .switched out theta g) (hg : t.st.groups[g]? = some G)
    (recordOk : RecordOk t g) (debt : K12Front.OwedInputs (F P))
    (hb : K12Front.OwedBindings (input t G).rows.size (beginState p cut t g G) debt)
    (hs : K12Front.OwedSpec debt)
    (xv : Cb.Gl.E) (T : Nat → Cb.Gl.E) (M : Nat → Nat → Cb.Gl.E)
    (outT : Cb.Gl.E) (outD : Nat → Cb.Gl.E)
    (BX1Fits : OwnBatch.Fits (OnBytes.Slice.begun t.st g G) g (input t G))
    (BX1Mask : OwnBatch.MaskOk (OnBytes.Slice.begun t.st g G) (input t G))
    (BX1Ties : OwnBatch.Ties (OnBytes.Slice.begun t.st g G) (input t G) theta xv T M)
    (BX1 : OwnBatch.Spec (input t G).rows.size (OwnBatch.maskLen (input t G)) xv T M outT outD) :
    ∃ row, OwnBatch.Out (input t G) row outT outD ∧
      (guardedProximityTestParts.batBehind p j next cut).decide t [] [] =
        .ok (nextState p t g G out row) := by
  obtain ⟨row, hbatch, hout⟩ := batch_of_spec t g G theta xv T M outT outD
    BX1Fits BX1Mask BX1Ties BX1
  have hbegin := begin_of_record p cut t g G hg recordOk
  have hask := K12Front.askOwed_of_spec (input t G).rows.size (beginState p cut t g G) debt hb hs
  have hcs := K12Group.csTest_stub_of_parts out theta g (K12Group.laid p cut t [] [])
    (beginState p cut t g G) { beginState p cut t g G with asked := true }
    (input t G) row hbegin hask hbatch
  refine ⟨row, hout, ?_⟩
  change (behindJ p j next cut).decide t [] [] = _
  simp only [behindJ, hp]
  change (named _ (VerifiableInference.Desc.Test.csTest (K12Group.stubParts out theta)
    _ _ _ _ (K12Group.laid p cut t [] [])) >>= _) = _
  rw [hcs]
  simp [named, back, need, beginState, K12Group.laid, lay, keyed, nextState,
    bind, Except.bind, pure, Except.pure]

/-- Use the proved BX rows directly: the target and mask sums are conclusions
of `OwnBatch.chain_spec`, not supplied arithmetic answers. `Ties.mask` is the
separate K10-C maskSum producer obligation documented by BX-1. -/
theorem guarded_behind_of_chain (p : P12) (j : Nat) (next : Fmt.M1.Stage)
    (cut : List Fmt.DeclaredRound) (t : T12) (g : Nat) (G : OnBytes.Group)
    (out : Switched) (theta : OnBytes.E)
    (hp : t.pass = .switched out theta g) (hg : t.st.groups[g]? = some G)
    (recordOk : RecordOk t g) (debt : K12Front.OwedInputs (F P))
    (hb : K12Front.OwedBindings (input t G).rows.size (beginState p cut t g G) debt)
    (hs : K12Front.OwedSpec debt)
    (xc : Ext (F P)) (A W T : Nat → Ext (F P)) (Dc M : Nat → Nat → Ext (F P))
    (BX1Fits : OwnBatch.Fits (OnBytes.Slice.begun t.st g G) g (input t G))
    (BX1Mask : OwnBatch.MaskOk (OnBytes.Slice.begun t.st g G) (input t G))
    (BX1Ties : OwnBatch.Ties (OnBytes.Slice.begun t.st g G) (input t G) theta
      (toE xc) (fun i => toE (T i)) (fun J i => toE (M J i)))
    (hbat : ∀ i < (input t G).rows.size,
      FlashVerify.Lane.Batch.K10.batSpec ⟨A i, W i, T i, xc⟩ ⟨A (i + 1), W (i + 1)⟩)
    (hA0 : toE (A 0) = 0) (hW0 : toE (W 0) = 1)
    (hmask : ∀ i < (input t G).rows.size, ∀ J < OwnBatch.maskLen (input t G),
      maddSpec ⟨Dc J i, W i, M J i⟩ (Dc J (i + 1)))
    (hD0 : ∀ J < OwnBatch.maskLen (input t G), toE (Dc J 0) = 0) :
    ∃ row, OwnBatch.Out (input t G) row (toE (A (input t G).rows.size))
      (fun J => toE (Dc J (input t G).rows.size)) ∧
      (guardedProximityTestParts.batBehind p j next cut).decide t [] [] =
        .ok (nextState p t g G out row) :=
  guarded_behind_of_spec p j next cut t g G out theta hp hg recordOk debt hb hs
    (toE xc) (fun i => toE (T i)) (fun J i => toE (M J i))
    (toE (A (input t G).rows.size)) (fun J => toE (Dc J (input t G).rows.size))
    BX1Fits BX1Mask BX1Ties (OwnBatch.chain_spec _ _ xc A W T Dc M hbat hA0 hW0 hmask hD0)

end Behind

end FlashVerify.Lane.Prox.K12Switch
