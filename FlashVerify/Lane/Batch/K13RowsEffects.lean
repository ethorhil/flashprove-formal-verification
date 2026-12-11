import FlashVerify.Lane.Batch.K13Effects

/-!
# K13's statement effects chained into its actual decisions

Each `JoinCheck` contains the clause circuit's cells, their spec and their
binding to the input statement. `RowsChecks` chains them through upstream's
pure statement constructors, then appends the evaluation row. `rows_of_checks`
ends at upstream `K13.rows`, not an uninterpreted statement-effect function.
The remaining circuit duty is to obtain these bindings from a statement
reader on the carried state; the structures here do not replace that reader.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K13RowsEffects

open FlashVerify.E3 (P)
open VerifiableInference.Desc
open FlashVerify.Lane.Batch.K13Effects

def joinAfter (d : K13.St) (g o : Nat) (kept : Bool) (G : OnBytes.Group) : K13.St :=
  { d with st := OnBytes.Slice.withMessageInGroup d.st g o kept G }

structure JoinCheck (g o : Nat) (kept : Bool) (d : K13.St) where
  group : OnBytes.Group
  group_at : d.st.groups[g]? = some group
  cells : Tests 8 (F P)
  checked : TestsSpec cells
  rep : TestsRep cells (Ground.joinL d.st g o kept)

theorem JoinCheck.step {g o : Nat} {kept : Bool} {d : K13.St} (c : JoinCheck g o kept d) :
    Ground.joinP d g o kept = some (joinAfter d g o kept c.group) :=
  join_of_tests d g o kept c.group c.group_at c.cells c.checked c.rep

inductive JoinRun (g : Nat) : List Nat → K13.St → K13.St → Prop
  | nil (d) : JoinRun g [] d d
  | cons {o os d d'} (c : JoinCheck g o false d)
      (tail : JoinRun g os (joinAfter d g o false c.group) d') : JoinRun g (o :: os) d d'

theorem JoinRun.step {g : Nat} {os : List Nat} {d d' : K13.St} (h : JoinRun g os d d') :
    K13.joinAll g os d = .ok d' := by
  induction h with
  | nil => rfl
  | cons c tail ih =>
    rw [K13.joinAll, c.step]
    exact ih

def afterNew (d : K13.St) (S : OnBytes.Params.LinShape) : K13.St :=
  { d with st := Ground.withGroup d.st S.w.code S.ownMaskCode }

def evalRow (d : K13.St) (S : OnBytes.Params.LinShape) (claim : OnBytes.LinClaim)
    (ids : Array Nat) : OnBytes.Row :=
  OnBytes.addLaid { units := claim.masks, target := claim.target } (ids.getD 0 0)
    (OnBytes.linLayW d.st.codes S) [OnBytes.Tensor.eq claim.psi]

/-- Every check is on the state left by the preceding checked update. -/
structure RowsChecks (S : OnBytes.Params.LinShape) (claim : OnBytes.LinClaim)
    (ids : Array Nat) (d : K13.St) where
  localOK : K13Rows.localOk S claim ids
  newCells : Tests 3 (F P)
  newChecked : TestsSpec newCells
  newRep : TestsRep newCells (Ground.newGroupL d.st S.w.code S.ownMaskCode)
  masksState : K13.St
  masks : JoinRun d.st.groups.size (OnBytes.listOfT (claim.masks.toList.map (·.oracle)))
    (afterNew d S) masksState
  wCheck : JoinCheck d.st.groups.size (ids.getD 0 0) false masksState
  splitState : K13.St
  splitCheck :
    if K13.Own.splitNeeded S then
      ∃ c : JoinCheck d.st.groups.size (ids.getD 1 0) false
        (joinAfter masksState d.st.groups.size (ids.getD 0 0) false wCheck.group),
        splitState = joinAfter
          (joinAfter masksState d.st.groups.size (ids.getD 0 0) false wCheck.group)
          d.st.groups.size (ids.getD 1 0) false c.group
    else splitState = joinAfter masksState d.st.groups.size (ids.getD 0 0) false wCheck.group
  outerCells : Tests 2 (F P)
  outerChecked : TestsSpec outerCells
  outerRep : TestsRep outerCells (Ground.rowsL splitState.st d.st.groups.size)
  rowCells : Tests 8 (F P)
  rowChecked : TestsSpec rowCells
  rowRep : TestsRep rowCells (Ground.rowL splitState.st d.st.groups.size
    (evalRow splitState S claim ids))

def RowsChecks.result {S : OnBytes.Params.LinShape} {claim : OnBytes.LinClaim}
    {ids : Array Nat} {d : K13.St} (c : RowsChecks S claim ids d) : OnBytes.LinFirst × K13.St :=
  (⟨ids.getD 0 0, if K13.Own.splitNeeded S then ids.getD 1 0 else OnBytes.noId,
    d.st.groups.size, if S.masksAhead then some (ids.back?.getD 0) else none, claim⟩,
    { c.splitState with
      st := OnBytes.Slice.withRow c.splitState.st d.st.groups.size
        (evalRow c.splitState S claim ids) })

theorem rows_of_checks {S : OnBytes.Params.LinShape} {claim : OnBytes.LinClaim}
    {ids : Array Nat} {d : K13.St} (c : RowsChecks S claim ids d) :
    K13.rows S claim ids d = .ok c.result := by
  have hn := newGroup_of_tests d S.w.code S.ownMaskCode c.newCells c.newChecked c.newRep
  have hw := c.wCheck.step
  have hs : (if K13.Own.splitNeeded S then
      Ground.joinP (joinAfter c.masksState d.st.groups.size (ids.getD 0 0) false c.wCheck.group)
        d.st.groups.size (if K13.Own.splitNeeded S then ids.getD 1 0 else OnBytes.noId) false
    else some (joinAfter c.masksState d.st.groups.size (ids.getD 0 0) false c.wCheck.group)) =
      some c.splitState := by
    cases hb : K13.Own.splitNeeded S
    · have hc := c.splitCheck
      rw [hb] at hc
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact congrArg some hc.symm
    · have hc := c.splitCheck
      rw [hb] at hc
      obtain ⟨j, hj⟩ := hc
      simp only [hb, ↓reduceIte]
      rw [j.step, hj]
  have ha := addRows_one_of_tests c.splitState d.st.groups.size
    (evalRow c.splitState S claim ids) c.outerCells c.rowCells
    c.outerChecked c.outerRep c.rowChecked c.rowRep
  have hm := c.masks.step
  dsimp only [afterNew] at hm
  dsimp only [evalRow] at ha
  rw [K13Rows.rows_eq_ground S claim ids d c.localOK]
  unfold K13Rows.groundRows
  rw [hn]
  simp only [K13.there, bind, Except.bind]
  rw [hm]
  simp only [bind, Except.bind]
  rw [hw]
  simp only [K13.there, bind, Except.bind]
  rw [hs]
  simp only [K13.there, bind, Except.bind]
  rw [ha]
  rfl

/-- The batching now uses a checked allocation trace for its statement effect. -/
theorem batt_of_checks {owed : Johnson.Desc.First.ForkGround.RowsOwed} {kCol n : Nat}
    {pile : List OnBytes.TensorRow} {ledger : Nat} {d d' : K13.St}
    {rs : List Fmt.RoundView} {x : OnBytes.E} {h : OnBytes.Psc.Heard} {ids : List Nat}
    (hl : K13Batt.BattLocal owed kCol n pile rs x h)
    (hm : MaskRun ledger (OnBytes.Batt.masksOf kCol) d ids d') :
    K13.batt owed kCol n pile ledger d rs =
      .ok (OnBytes.Batt.rowOf pile (K13.Own.outOf (OnBytes.Batt.claimOf pile x)
        (OnBytes.Batt.summandOf pile x) (K13Batt.freshOf ledger ids) h), d') := by
  rw [K13Batt.batt_eq hl, takeMasks_of_trace hm]

end FlashVerify.Lane.Batch.K13RowsEffects

