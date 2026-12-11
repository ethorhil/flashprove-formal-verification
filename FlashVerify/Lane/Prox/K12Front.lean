import FlashVerify.Field.E3
import FlashVerify.Lane.Prox.RecordRow
import FlashVerify.Lane.Prox.RecordFrontRows
import Johnson.Desc.K12.JoinGuarded

/-!
# K12-1: the guarded front and the small count checks

The front computes its record checks from the carried PartState data. Public
codes and plan tests are fixed parameters. Every open row uses PX-R's
rowLGeneralCircuit when the public capacities satisfy GeneralRowSize; row
geometry and coefficient values then both come from cells. Larger capacities
retain the original fixed-metadata circuit. The layout still locks the active
group/row schedule, so no active row can escape checking.
The refinement returns the exact unchanged record, and needs no transcript.
-/

namespace FlashVerify.Lane.Prox.K12Front

open FlashVerify.E3
open PartState
open VerifiableInference.Desc
open VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def bit (b : Bool) : F P := if b then 1 else 0

theorem bit_eq_one (b : Bool) : bit b = 1 ↔ b = true := by
  cases b <;> simp [bit]

theorem nat_eq_of_cast_eq {a b : Nat} (ha : a < P) (hb : b < P)
    (h : (a : F P) = (b : F P)) : a = b := by
  have hv := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv

/-- A generic vector of scalar assertions; no count is unrolled in a proof. -/
def valuesMain (n : Nat) (c : F P) (i : Var (ProvableVector field n) (F P)) :
    Circuit (F P) Unit := Circuit.forEach i fun x => x === .const c

instance valuesElaborated (n : Nat) (c : F P) :
    ElaboratedCircuit (F P) (ProvableVector field n) unit (valuesMain n c) := by
  elaborate_circuit

theorem values_soundness (n : Nat) (c : F P) :
    FormalAssertion.Soundness (F P) (valuesMain n c) (fun _ => True)
      (fun i => ∀ k : Fin n, i[k] = c) := by
  circuit_proof_start [valuesMain]
  intro k
  have h := h_holds k
  simpa [← h_input, eval_vector] using h

theorem values_completeness (n : Nat) (c : F P) :
    FormalAssertion.Completeness (F P) (valuesMain n c) (fun _ => True)
      (fun i => ∀ k : Fin n, i[k] = c) := by
  circuit_proof_start [valuesMain]
  intro k
  simpa [← h_input, eval_vector] using h_spec k

def values (n : Nat) (c : F P) : FormalAssertion (F P) (ProvableVector field n) where
  main := valuesMain n c
  Spec i := ∀ k : Fin n, i[k] = c
  soundness := values_soundness n c
  completeness := values_completeness n c

theorem vector_all {n : Nat} (v : Vector (F P) n) (c : F P)
    (h : ∀ k : Fin n, v[k] = c) : ∀ x ∈ v.toList, x = c := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  exact h ⟨k, by simpa using hk⟩

theorem bits_all {bs : List Bool} {n : Nat} (v : Vector (F P) n)
    (hb : v.toList = bs.map bit) (h : ∀ k : Fin n, v[k] = 1) :
    bs.all id = true := by
  apply List.all_eq_true.mpr
  intro b hmem
  apply (bit_eq_one b).mp
  exact vector_all v 1 h (bit b) (hb ▸ List.mem_map.mpr ⟨b, hmem, rfl⟩)

/-- Only the seven shape clauses; the eighth clause is constrained through `padWords`. -/
def rowShapes (S : OnBytes.Statement) (g : Nat) (r : OnBytes.Row) : List Bool :=
  ((Ground.rowL S g r).take 7).map (·.2)

def passNothing : Passing → Bool
  | .nothing => true
  | _ => false

def frontChecks (p : P12) (t : T12) : List Bool :=
  (frontL t.st t.book t.g t.mask).map (·.2) ++
    ((t.st.groups[t.g]?).toList.flatMap fun G =>
      G.rows.toList.flatMap (rowShapes t.st t.g)) ++
    [passNothing t.pass, H2K.Pub.pubOk p t.st.codes]

/-- All three raw words at every pad of every member, for every open claim, including repeats. -/
def rowPadWords (S : OnBytes.Statement) (G : OnBytes.Group) (r : OnBytes.Row) : List UInt64 :=
  G.members.toList.flatMap fun o =>
    (((S.oracles[o]?).map (·.pad)).getD []).flatMap fun q =>
      let a := r.coefficient o q.1 q.2
      [a.c0, a.c1, a.c2]

def padWords (t : T12) : List UInt64 :=
  (t.st.groups[t.g]?).toList.flatMap fun G =>
    G.rows.toList.flatMap (rowPadWords t.st G)

/-- Upstream coefficient accumulation reduces its output coordinates even
when the input row's own coefficient words are noncanonical. -/
theorem coefficient_words_lt (r : OnBytes.Row) (o : Nat) (p : OnBytes.Part) (j : Nat) :
    ∀ w ∈ [(r.coefficient o p j).c0, (r.coefficient o p j).c1,
      (r.coefficient o p j).c2], w.toNat < P := by
  have h := Record.row_coefficient_canonical r o p j
  simp only [Fmt.Fld.okE, Fmt.Fld.ok, Bool.and_eq_true, decide_eq_true_eq,
    OnBytes.Slice.two_p, OnBytes.E.triple] at h
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem padWords_lt (t : T12) : ∀ w ∈ padWords t, w.toNat < P := by
  intro w hw
  obtain ⟨G, _, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨r, _, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨o, _, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨q, _, hw⟩ := List.mem_flatMap.mp hw
  exact coefficient_words_lt r o q.1 q.2 w hw

abbrev Inputs (w : FrontSize) (codes : OnBytes.Codes) := RecordFront.FullInput w codes

theorem planOk_iff (p : P12) :
    (guardedProximityTestParts.front p).planOk = true ↔
      H2K.FixedBefore.fixedOk p = true ∧ H2K.First.cutOk p = true ∧
      p.early = true ∧ p.answers = 1 := by
  simp [guardedProximityTestParts, frontJ, Bool.and_eq_true, and_assoc]

abbrev circuit (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) :=
  (RecordFront.fullFront w p codes h capacity layout).circuit

abbrev Spec (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) := (circuit p w codes h capacity layout).Spec

abbrev main (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) := (circuit p w codes h capacity layout).main

instance frontElaborated (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) :
    ElaboratedCircuit (F P) (Inputs w codes) unit (main p w codes h capacity layout) :=
  (circuit p w codes h capacity layout).elaborated

theorem soundness (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) :
    GeneralFormalCircuit.Soundness (Input := Inputs w codes) (Output := unit) (F P)
      (main p w codes h capacity layout) (fun _ _ => True) (Spec p w codes h capacity layout) :=
  (circuit p w codes h capacity layout).soundness

theorem completeness (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (h : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (layout : FrontCells w (F P)) :
    GeneralFormalCircuit.Completeness (Input := Inputs w codes) (Output := unit) (F P)
      (main p w codes h capacity layout)
      (circuit p w codes h capacity layout).ProverAssumptions (fun _ _ _ => True) :=
  (circuit p w codes h capacity layout).completeness

theorem refuse_of_all (cs : Ground.Clauses) (h : cs.all (·.2) = true) :
    Ground.refuse cs = .ok () := by
  unfold Ground.refuse
  have hf : cs.find? (!·.2) = none := by
    apply List.find?_eq_none.mpr
    intro c hc
    have := List.all_eq_true.mp h c hc
    simp [this]
  rw [hf]

theorem rowL_of_checks (S : OnBytes.Statement) (g : Nat) (G : OnBytes.Group)
    (r : OnBytes.Row) (hg : S.groups[g]? = some G)
    (hs : (rowShapes S g r).all id = true)
    (hz : ∀ w ∈ rowPadWords S G r, w = 0) :
    (Ground.rowL S g r).all (·.2) = true := by
  have hpad : G.members.all (fun o =>
      (((S.oracles[o]?).map (·.pad)).getD []).all fun q =>
        Own.allZero (r.coefficient o q.1 q.2)) = true := by
    apply Array.all_eq_true.mpr
    intro j hj
    let o := G.members[j]
    apply List.all_eq_true.mpr
    intro q hq
    have hw : ∀ w ∈ [ (r.coefficient o q.1 q.2).c0,
        (r.coefficient o q.1 q.2).c1, (r.coefficient o q.1 q.2).c2 ], w = 0 := by
      intro w hw
      apply hz w
      exact List.mem_flatMap.mpr ⟨o, by simp [o],
        List.mem_flatMap.mpr ⟨q, hq, hw⟩⟩
    have h0 := hw _ (List.mem_cons_self ..)
    have h2 : (r.coefficient o q.1 q.2).c2 = 0 := hw _ (by simp)
    change Own.allZero (r.coefficient o q.1 q.2) = true
    simp only [Own.allZero, h0, h2]
    have h1 : (r.coefficient o q.1 q.2).c1 = 0 := hw _ (by simp)
    simp [h1]
  simpa [rowShapes, Ground.rowL, hg, Ground.has, hpad] using hs

theorem openClaims_of_checks (t : T12) (G : OnBytes.Group)
    (hg : t.st.groups[t.g]? = some G)
    (hs : (G.rows.toList.flatMap (rowShapes t.st t.g)).all id = true)
    (hz : ∀ w ∈ padWords t, w = 0) : Ground.openClaimsE t.st t.g = .ok () := by
  have each : ∀ r ∈ G.rows.toList, Ground.refuse (Ground.rowL t.st t.g r) = .ok () := by
    intro r hr
    apply refuse_of_all
    apply rowL_of_checks t.st t.g G r hg
    · exact List.all_eq_true.mp (by simpa only [List.all_flatMap] using hs) r hr
    · intro w hw
      apply hz w
      simp only [padWords, hg, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      exact List.mem_flatMap.mpr ⟨r, hr, hw⟩
  unfold Ground.openClaimsE
  rw [hg]
  change G.rows.toList.forM (fun row => Ground.refuse (Ground.rowL t.st t.g row)) = .ok ()
  clear hs hz
  generalize G.rows.toList = rows at *
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (Ground.refuse (Ground.rowL t.st t.g r) >>= fun _ =>
      rows.forM (fun row => Ground.refuse (Ground.rowL t.st t.g row))) = .ok ()
    rw [each r (by simp)]
    exact ih (fun r hr => each r (by simp [hr]))

theorem guarded_front_of_spec (p : P12) {w : FrontSize} (codes : OnBytes.Codes)
    (bounds : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (codeBounds : RecordFront.RowCodeBounds codes) (layout : FrontCells w (F P))
    (frame : T12) (x : FrontCells w (F P)) (t : T12)
    (state : t = frontAbs codes frame x) (d : ProverData (F P))
    (h : Spec p w codes bounds capacity layout (RecordFront.fullInputOf codes x) () d)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64))) :
    (guardedProximityTestParts.front p).planOk = true ∧
      (guardedProximityTestParts.front p).decide t rs gs = .ok t := by
  subst t
  exact RecordFront.guarded_front_of_fullFront p codes bounds capacity codeBounds layout frame x d h rs gs

theorem guarded_front_of_circuit (p : P12) (w : FrontSize) (codes : OnBytes.Codes)
    (bounds : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (codeBounds : RecordFront.RowCodeBounds codes) (layout : FrontCells w (F P))
    (frame : T12) (x : FrontCells w (F P))
    (t : T12) (state : t = frontAbs codes frame x)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (offset : Nat) (env : Environment (F P)) (iv : Var (Inputs w codes) (F P))
    (hi : eval env iv = RecordFront.fullInputOf codes x)
    (hh : ConstraintsHold.Soundness env ((main p w codes bounds capacity layout iv).operations offset)) :
    (guardedProximityTestParts.front p).planOk = true ∧
      (guardedProximityTestParts.front p).decide t rs gs = .ok t := by
  have hs := (soundness p w codes bounds capacity layout offset env iv (RecordFront.fullInputOf codes x)
    hi trivial hh).1
  exact guarded_front_of_spec p codes bounds capacity codeBounds layout frame x t state env.data hs rs gs

/-! ## The debt check used behind a switch (not part of `frontJ`) -/

structure OwedInputs (F : Type) where
  present : F
  asked : F
  count : F
  rows : F
  inv : F
deriving ProvableStruct

def OwedSpec (i : OwedInputs (F P)) : Prop :=
  i.present = 1 ∧ i.asked = 0 ∧ i.count = i.rows ∧ i.count * i.inv = 1

def owedMain (i : Var OwedInputs (F P)) : Circuit (F P) Unit := do
  i.present === 1
  i.asked === 0
  i.count === i.rows
  i.count * i.inv === 1

instance owedElaborated : ElaboratedCircuit (F P) OwedInputs unit owedMain := by
  elaborate_circuit

theorem owed_soundness :
    FormalAssertion.Soundness (F P) owedMain (fun _ => True) OwedSpec := by
  circuit_proof_start [owedMain]
  exact h_holds

theorem owed_completeness :
    FormalAssertion.Completeness (F P) owedMain (fun _ => True) OwedSpec := by
  circuit_proof_start [owedMain]
  exact h_spec

def owedCircuit : FormalAssertion (F P) OwedInputs where
  main := owedMain
  Spec := OwedSpec
  soundness := owed_soundness
  completeness := owed_completeness

/-- The inverse input always exists for a nonzero debt. -/
theorem owed_witness (count : F P) (h : count ≠ 0) :
    OwedSpec ⟨1, 0, count, count, count⁻¹⟩ := by
  exact ⟨rfl, rfl, rfl, mul_inv_cancel₀ h⟩

structure OwedBindings (rows : Nat) (s : H2K.PS) (i : OwedInputs (F P)) : Prop where
  present : i.present = bit s.last.isSome
  asked : i.asked = bit s.asked
  count : ∀ e, s.last = some e → i.count = (e.rows : F P)
  requested : i.rows = (rows : F P)
  count_lt : ∀ e, s.last = some e → e.rows < P
  rows_lt : rows < P

theorem askOwed_of_spec (rows : Nat) (s : H2K.PS) (i : OwedInputs (F P))
    (hb : OwedBindings rows s i) (h : OwedSpec i) :
    H2K.askOwedE rows s = .ok { s with asked := true } := by
  obtain ⟨hp, ha, he, hn⟩ := h
  have present := (bit_eq_one s.last.isSome).mp (hb.present.symm.trans hp)
  obtain ⟨e, hlast⟩ := Option.isSome_iff_exists.mp present
  have asked : s.asked = false := by
    have hh := hb.asked.symm.trans ha
    cases hs : s.asked <;> simp_all [bit]
  have eqrows : e.rows = rows := nat_eq_of_cast_eq (hb.count_lt e hlast) hb.rows_lt
    ((hb.count e hlast).symm.trans (he.trans hb.requested))
  have ne : e.rows ≠ 0 := by
    intro hz
    rw [hb.count e hlast, hz] at hn
    simp at hn
  have nrows : rows ≠ 0 := eqrows ▸ ne
  simp [H2K.askOwedE, H2K.PS.owed, hlast, asked, eqrows, nrows]

theorem askOwed_of_circuit (rows : Nat) (s : H2K.PS) :
    FormalAssertion.Soundness (F P) owedMain (OwedBindings rows s)
      (fun _ => H2K.askOwedE rows s = .ok { s with asked := true }) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hr⟩ := owed_soundness offset env input_var input hi trivial hh
  exact ⟨askOwed_of_spec rows s input hb hs, hr⟩

/-! ## The three draw counts used by `switchE` -/

def fitsMain (i : Var Pair (F P)) : Circuit (F P) Unit := do
  i.a.c0 === i.b.c0
  i.a.c1 === i.b.c1
  i.a.c2 === i.b.c2

instance fitsElaborated : ElaboratedCircuit (F P) Pair unit fitsMain := by
  elaborate_circuit

def FitsSpec (i : Pair (F P)) : Prop :=
  i.a.c0 = i.b.c0 ∧ i.a.c1 = i.b.c1 ∧ i.a.c2 = i.b.c2

theorem fits_soundness :
    FormalAssertion.Soundness (F P) fitsMain (fun _ => True) FitsSpec := by
  circuit_proof_start [fitsMain]
  exact h_holds

theorem fits_completeness :
    FormalAssertion.Completeness (F P) fitsMain (fun _ => True) FitsSpec := by
  circuit_proof_start [fitsMain]
  exact h_spec

def fitsCircuit : FormalAssertion (F P) Pair where
  main := fitsMain
  Spec := FitsSpec
  soundness := fits_soundness
  completeness := fits_completeness

structure FitsBindings (e : Fmt.Entry) (r : Fmt.RoundView) (i : Pair (F P)) : Prop where
  elems : i.a.c0 = (r.drawn.elems.length : F P)
  poss : i.a.c1 = (r.drawn.poss.length : F P)
  trits : i.a.c2 = (r.drawn.trits.length : F P)
  drawE : i.b.c0 = (e.drawE : F P)
  entryPoss : i.b.c1 = (e.poss : F P)
  entryTrits : i.b.c2 = (e.trits : F P)
  elems_lt : r.drawn.elems.length < P
  poss_lt : r.drawn.poss.length < P
  trits_lt : r.drawn.trits.length < P
  drawE_lt : e.drawE < P
  entryPoss_lt : e.poss < P
  entryTrits_lt : e.trits < P

theorem fitsE_of_spec (e : Fmt.Entry) (r : Fmt.RoundView) (i : Pair (F P))
    (hb : FitsBindings e r i) (h : FitsSpec i) : H2K.fitsE e r = true := by
  have he := nat_eq_of_cast_eq hb.elems_lt hb.drawE_lt
    (hb.elems.symm.trans (h.1.trans hb.drawE))
  have hp := nat_eq_of_cast_eq hb.poss_lt hb.entryPoss_lt
    (hb.poss.symm.trans (h.2.1.trans hb.entryPoss))
  have ht := nat_eq_of_cast_eq hb.trits_lt hb.entryTrits_lt
    (hb.trits.symm.trans (h.2.2.trans hb.entryTrits))
  simp [H2K.fitsE, he, hp, ht]

theorem fitsE_of_circuit (e : Fmt.Entry) (r : Fmt.RoundView) :
    FormalAssertion.Soundness (F P) fitsMain (FitsBindings e r)
      (fun _ => H2K.fitsE e r = true) := by
  intro offset env input_var input hi hb hh
  obtain ⟨hs, hr⟩ := fits_soundness offset env input_var input hi trivial hh
  exact ⟨fitsE_of_spec e r input hb hs, hr⟩

end FlashVerify.Lane.Prox.K12Front
