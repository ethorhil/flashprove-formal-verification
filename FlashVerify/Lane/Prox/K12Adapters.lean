import FlashVerify.Lane.Prox.K12Stages
import FlashVerify.Lane.Prox.K12Bat
import FlashVerify.Lane.Prox.K12Group
import FlashVerify.Lane.Prox.K12Fold
import FlashVerify.Lane.Prox.K12BaseValue
import FlashVerify.Lane.Prox.RecordBasePair
import FlashVerify.Lane.Prox.RecordBasePlan
import FlashVerify.Lane.Prox.RecordBaseTree
import FlashVerify.Lane.Prox.RecordFoldPlan
import FlashVerify.Lane.Prox.RecordBatView
import FlashVerify.Lane.Prox.RecordSpend
import FlashVerify.Lane.Prox.RecordFoldChecks
import FlashVerify.Lane.Prox.RecordBatChecks

/-!
K12-8b: circuit-to-whole-part adapters at the frame's actual cuts.

RC-1 owns view/column readiness for parts that draw rounds. The front,
new-group and begin-run records are computed by the PartState/Record circuits.
BASE's record checks use the extended claim and book cells. FOLD and BAT use
fixed metadata circuits with free coefficients, plus raw data readings and
the checked dynamic count/view/receipt circuits. State/input/output
readings remain representation equations.

FoldRound is consumed through K12Fold's proved chain. The front consumes
RecordFront's data circuits, including PX-R's checked fixed-layout rowL circuit.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace FlashVerify.Lane.Prox.K12Adapters

open FlashVerify.E3 FlashVerify.Round
open FlashVerify.Compose
open FlashVerify.Contract (blockStep)
open VerifiableInference.Desc VerifiableInference.Desc.K12

namespace RC
export FlashVerify.Lane.Head.RoundChannel (Fits ColsMatch StepReady groupedCols stepOfReady)
end RC

variable {Cl Cells : Type} {ft : Nat}

/-- Erasing a digest leaves every position used by the range guard unchanged. -/
theorem inRange_noDigest (ds : List Fmt.DeclaredRound) (rs : List Fmt.RoundView) :
    inRange ds (rs.map noDigest) = inRange ds rs := by
  simp only [inRange, List.zip_map_right, List.all_map, Function.comp_def, Prod.map, noDigest]
  rfl

/-- Transport a computed result through the caller's state abstraction. -/
theorem blockStep_of_abs (abs : Cells → T12) (stateIn stateOut : Cells)
    (b : Block T12 Cl) (w : BWit) (out : T12)
    (h : blockStep ft b (abs stateIn) w = some out) (hout : abs stateOut = out) :
    blockStep ft b (abs stateIn) w = some (abs stateOut) := by
  rw [hout]
  exact h

/-- FRONT: the zero-round PartSteps field. The input projection is fixed by
the carried PartState cells. No transcript readiness or verdict binding is
required. Row metadata is locked by constraints; RowCodeBounds describes only
the representation of the fixed public codes. -/
theorem front_step_of_circuit (abs : Cells → T12) (stateIn : Cells)
    (p : P12) (w : PartState.FrontSize) (codes : OnBytes.Codes)
    (bounds : RecordFront.FrontBounds w codes) (capacity : Record.RowCapacity w.row)
    (codeBounds : RecordFront.RowCodeBounds codes) (layout : PartState.FrontCells w (F P))
    (frame : T12)
    (x : PartState.FrontCells w (F P))
    (state : abs stateIn = PartState.frontAbs codes frame x)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Front.Inputs w codes) (F P))
    (hi : eval env iv = RecordFront.fullInputOf codes x)
    (hh : ConstraintsHold.Soundness env
      ((K12Front.main p w codes bounds capacity layout iv).operations offset)) :
    blockStep ft ((guardedProximityTestParts.front p).at "the front" p.place [] : Block T12 Cl)
      (abs stateIn) ([], []) = some (abs stateIn) := by
  have hd := (K12Front.guarded_front_of_circuit p w codes bounds capacity codeBounds layout
    frame x (abs stateIn) state [] [] offset env iv hi hh).2
  apply RC.stepOfReady ft
  · exact ⟨rfl, rfl⟩
  · exact hd

/-- BAT: the PartSteps head field. The result row and every dense mask entry
come from BX-1, not an assumed batch result. `hl` is L6's one-round cut. -/
theorem bat_step_of_circuit (abs : Cells → T12) (stateIn : Cells)
    (stateOut : OnBytes.GroupRow → Cells) (p : P12) (l : Laid)
    (d : Fmt.DeclaredRound) (hl : (l.take 1).map (·.1) = [d])
    (G : OnBytes.Group) (r : Fmt.RoundView) (w : BWit)
    (hv : w.1.map noDigest = [r])
    (ready : RC.StepReady ft [d] w)
    (first : Nat × Nat) (rest : List (Nat × Nat)) (n D : Nat) (hn : n < P)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Bat.Inputs n D) (F P)) (i : K12Bat.Inputs n D (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((K12Bat.main n D iv).operations offset))
    (maskOk : FlashVerify.Lane.Batch.OwnBatch.MaskOk
      (OnBytes.Slice.begun (abs stateIn).st (abs stateIn).g G) (K12Bat.inputFor (abs stateIn) G))
    (recordCells : RecordBatChecks.Witness p (abs stateIn) G n first)
    (recordCodes : OnBytes.Codes) (codeReading : (abs stateIn).st.codes = recordCodes)
    (viewCells : RecordBatView.Inputs (F P)) (viewReading : RecordBatView.Reading viewCells r)
    (viewOffset : Nat) (viewEnv : Environment (F P))
    (viewVar : Var RecordBatView.Inputs (F P)) (viewInput : eval viewEnv viewVar = viewCells)
    (viewHolds : ConstraintsHold.Soundness viewEnv
      ((RecordBatView.main p d recordCodes viewVar).operations viewOffset))
    (bindings : K12Bat.ViewBindings p d (abs stateIn) G r first rest i)
    (ProducerSpec : FlashVerify.Lane.Batch.OwnBatch.Ties
      (OnBytes.Slice.begun (abs stateIn).st (abs stateIn).g G)
      (K12Bat.inputFor (abs stateIn) G) (K12Bat.word i.x) (toE i.x)
      (fun k => toE (K12BatRows.dataAt i k).target)
      (fun J k => toE ((K12BatRows.dataAt i k).mask.getD J ⟨0, 0, 0⟩)))
    (hout : ∀ row, abs (stateOut row) = K12Bat.after p (abs stateIn) G row) :
    ∃ row, blockStep ft (batAt guardedProximityTestParts p l : Block T12 Cl)
      (abs stateIn) w = some (abs (stateOut row)) ∧
      FlashVerify.Lane.Batch.OwnBatch.Out (K12Bat.inputFor (abs stateIn) G) row
        (toE i.states[n].acc) (fun J => toE (i.states[n].mask.getD J ⟨0, 0, 0⟩)) := by
  have facts := RecordBatView.facts_of_circuit p d recordCodes viewCells (abs stateIn).st r
    (RC.groupedCols ft [d] w.1 w.2) codeReading viewReading
    viewOffset viewEnv viewVar viewInput viewHolds
  have recordFacts := RecordBatChecks.facts p (abs stateIn) G n first hn recordCells
  let hr : K12Bat.RecordOk p d (abs stateIn) G r (RC.groupedCols ft [d] w.1 w.2) first i :=
    ⟨recordFacts.group, recordFacts.layout, recordFacts.frame, maskOk, recordFacts.length,
      (fun k hk _ => recordFacts.rows k (by simpa only [recordFacts.length] using hk)),
      facts.plan, facts.codes, recordFacts.begin, facts.heard, facts.noOpen,
      facts.range, recordFacts.post (K12Bat.word i.x)⟩
  obtain ⟨⟨_, row, hd, ho⟩, _⟩ := K12Bat.guarded_bat_of_circuit p d (abs stateIn) G r
    (RC.groupedCols ft [d] w.1 w.2) first rest n D hn offset env iv i hi
      ⟨hr, bindings, ProducerSpec⟩ hh
  refine ⟨row, blockStep_of_abs abs stateIn (stateOut row) _ w _ ?_ (hout row), ho⟩
  apply RC.stepOfReady ft
  · simpa only [batAt, Part.at, hl] using ready
  · simpa only [batAt, Part.at, hl, hv] using hd

/-- Behind-CS: no rounds are dealt to this part. Its remembered two-round cut
is still used to read CS debt. Accepted BX-1 rows compute the batching. -/
theorem behind_step_of_circuit (abs : Cells → T12) (stateIn : Cells)
    (stateOut : OnBytes.GroupRow → Cells) (p : P12) (j : Nat)
    (next : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (out : OnBytes.Switched) (theta : OnBytes.E) (g : Nat) (G : OnBytes.Group)
    (n : Nat)
    (size : PartState.FrontSize) (codes : OnBytes.Codes) (frame : T12)
    (x : PartState.FrontCells size (F P))
    (state : (abs stateIn).st = (PartState.frontAbs codes frame x).st)
    (index : g = x.group.val) (reading : G = RecordGroup.groupValue codes frame x)
    (hgroups : size.groups ≤ P) (hmembers : size.members ≤ P) (horacles : size.oracles ≤ P)
    (recordOffset : Nat) (recordEnv : Environment (F P))
    (recordVar : Var (RecordGroup.Inputs size) (F P))
    (recordInput : eval recordEnv recordVar = RecordGroup.inputOf x)
    (recordHolds : ConstraintsHold.Soundness recordEnv
      ((RecordGroup.main size hgroups hmembers horacles recordVar).operations recordOffset))
    (hp : (abs stateIn).pass = .switched out theta g) (c : K12Group.BatchCells)
    (ctx : K12Group.BatchContext (K12Group.laid p cut (abs stateIn) [] []) g G theta c)
    (rows : K12Group.BatchRows
      (K12Group.runInput (K12Group.laid p cut (abs stateIn) [] []) G).rows.size
      (FlashVerify.Lane.Batch.OwnBatch.maskLen
        (K12Group.runInput (K12Group.laid p cut (abs stateIn) [] []) G)) c)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Group.Inputs n) (F P)) (i : K12Group.Inputs n (F P))
    (hi : eval env iv = i)
    (bindings : K12Group.Bindings p cut (abs stateIn) g G [] [] i)
    (hh : ConstraintsHold.Soundness env ((K12Group.main n iv).operations offset))
    (hout : ∀ row, abs (stateOut row) = K12Group.nextState p (abs stateIn) out g G row) :
    ∃ row, blockStep ft ((guardedProximityTestParts.batBehind p j next cut).at
      "the batching behind the switch" p.place [] : Block T12 Cl)
      (abs stateIn) ([], []) = some (abs (stateOut row)) ∧
      FlashVerify.Lane.Batch.OwnBatch.Out
        (K12Group.runInput (K12Group.laid p cut (abs stateIn) [] []) G) row
        (toE (c.acc (K12Group.runInput (K12Group.laid p cut (abs stateIn) [] []) G).rows.size))
        (fun J => toE (c.mask J (K12Group.runInput
          (K12Group.laid p cut (abs stateIn) [] []) G).rows.size)) := by
  obtain ⟨⟨row, _, _, hd, ho⟩, _⟩ := K12Group.guarded_behind_of_circuit p j next cut
    (abs stateIn) out theta g G [] [] n size codes frame x state index reading
    hgroups hmembers horacles recordOffset recordEnv recordVar recordInput recordHolds
    hp c ctx rows offset env iv i hi bindings hh
  refine ⟨row, blockStep_of_abs abs stateIn (stateOut row) _ ([], []) _ ?_ (hout row), ho⟩
  apply RC.stepOfReady ft
  · exact ⟨rfl, rfl⟩
  · exact hd

namespace Base

/-- Raw record data, separate from the record gadget's proposition. -/
structure Data where
  row : OnBytes.GroupRow
  layout : OnBytes.GroupLayout
  stage : OnBytes.Params.IoppStage
  member : Nat
  star : Nat
  tree : Nat

end Base

/-- Base: all arithmetic comes from K12Base, the record contract is PX-R's,
and RC-1 supplies both Block.step tests and the parsed column positions. -/
theorem base_step_of_circuit {Plan Shape : Type} (M : K12BaseValue.ShapeModel Plan Shape)
    (plan : Plan) (idx : Nat) (abs : Cells → T12) (stateIn stateOut : Cells)
    (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid)
    (dL dB : Fmt.DeclaredRound) (hl : l.map (·.1) = [dL, dB])
    (rL rB : Fmt.RoundView) (g : List (Nat × List UInt64)) (w : BWit)
    (hv : w.1.map noDigest = [rL, rB])
    (hg : RC.groupedCols ft [dL, dB] w.1 w.2 = [g])
    (ready : RC.StepReady ft [dL, dB] w)
    (n width : Nat) (starts : Vector Nat n) (offset : Nat) (env : Environment (F P))
    (iv : Var (K12BaseValue.Inputs cur.C cur.Z cur.t n width) (F P))
    (i : K12BaseValue.Inputs cur.C cur.Z cur.t n width (F P)) (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env
      ((K12BaseValue.main cur.C cur.Z cur.t n width starts iv).operations offset))
    (xs : Vector Nat cur.t) (v : K12Base.ViewBindings (basePar p cur) i.base rL rB g xs)
    (a : Base.Data)
    (recordSize : PartState.FrontSize) (recordCodes : OnBytes.Codes) (recordFrame : T12)
    (recordCells : PartState.FrontCells recordSize (F P)) (memberCell : F P)
    (claimCells : RecordBaseClaim.Data (F P))
    (treeCells : Vector (RecordBaseTree.TreeData (F P)) recordSize.trees)
    (recordState : abs stateIn = RecordBaseTree.abs recordCodes recordFrame recordCells claimCells treeCells)
    (rowReading : a.row = RecordBaseClaim.rowAbs (RecordBaseClaim.claimRow recordFrame) claimCells)
    (layoutReading : a.layout = RecordBaseClaim.layoutAbs claimCells)
    (claimMember : memberCell = claimCells.member)
    (memberReading : a.member = memberCell.val) (starReading : a.star = recordCells.mask.val)
    (treeReading : a.tree =
      (RecordBaseTree.placeRead (RecordBaseTree.inputOf recordCells claimCells treeCells)
        claimCells.member).tree.val)
    (oracleCapacity : recordSize.oracles ≤ P) (membershipCapacity : recordSize.memberships ≤ P)
    (pairOffset : Nat) (pairEnv : Environment (F P))
    (pairVar : Var (RecordBasePair.Inputs recordSize) (F P))
    (pairInput : eval pairEnv pairVar = RecordBasePair.inputOf memberCell recordCells)
    (pairHolds : ConstraintsHold.Soundness pairEnv
      ((RecordBasePair.main recordSize recordCodes a.stage (basePar p cur)
        oracleCapacity membershipCapacity pairVar).operations pairOffset))
    (planOffset : Nat) (planEnv : Environment (F P))
    (planHolds : ConstraintsHold.Soundness planEnv
      (((RecordBasePlan.circuit p j cur [dL, dB] recordCodes a.stage).main ()).operations planOffset))
    (claimOffset : Nat) (claimEnv : Environment (F P))
    (claimVar : Var RecordBaseClaim.Inputs (F P))
    (claimInput : eval claimEnv claimVar = RecordBaseClaim.inputOf recordCells claimCells)
    (claimHolds : ConstraintsHold.Soundness claimEnv
      ((RecordBaseClaim.main claimVar).operations claimOffset))
    (placeCapacity : recordSize.places ≤ P) (treeCapacity : recordSize.trees ≤ P)
    (treeOffset : Nat) (treeEnv : Environment (F P))
    (treeVar : Var (RecordBaseTree.Inputs recordSize.places recordSize.trees) (F P))
    (treeInput : eval treeEnv treeVar = RecordBaseTree.inputOf recordCells claimCells treeCells)
    (treeHolds : ConstraintsHold.Soundness treeEnv
      ((RecordBaseTree.main recordSize.places recordSize.trees (basePar p cur)
        placeCapacity treeCapacity treeVar).operations treeOffset))
    (binding : K12BaseValue.ClaimBindings i.base a.row)
    (link : Fin n → Fin cur.C.l → Cb.Gl.E) (inside : Fin cur.C.l → Cb.Gl.E)
    (settle : ∀ code, (abs stateIn).st.codes.base[a.stage.code]? = some code →
      K12BaseValue.SettleSpec starts i a.row (OnBytes.ceilLog2 code.ell) link inside)
    (shape : ∀ code, (abs stateIn).st.codes.base[a.stage.code]? = some code →
      K12BaseValue.ShapeLemma M plan idx a.row.c (OnBytes.ceilLog2 code.ell))
    (positions : g.map (·.1) = Fmt.listOf rB.drawn.poss)
    (hout : abs stateOut = K12Base.finish (abs stateIn) a.star a.tree) :
    blockStep ft ((guardedProximityTestParts.base p j cur (l.map (·.1))).at
      "the base case" p.place l : Block T12 Cl) (abs stateIn) w = some (abs stateOut) := by
  have hrange : inRange [dL, dB] [rL, rB] = true := by
    have h := K12Stages.inRange_of_roundsFit [dL, dB] w.1 ready.1
    rw [← inRange_noDigest [dL, dB] w.1, hv] at h
    exact h
  have stateSt : (abs stateIn).st = (PartState.frontAbs recordCodes recordFrame recordCells).st := by
    rw [recordState]
    rfl
  have claimFacts := RecordBaseClaim.facts_of_circuit recordCodes recordFrame recordCells claimCells
    claimOffset claimEnv claimVar claimInput claimHolds
  have pass : (abs stateIn).pass = .claim a.row a.layout := by
    rw [recordState, rowReading, layoutReading]
    exact claimFacts.pass
  have noKept : a.row.kept.isEmpty = true := by rw [rowReading]; exact claimFacts.noKept
  have member : lastMember a.layout = some a.member := by
    rw [layoutReading, memberReading, claimMember]
    exact claimFacts.lastMember
  have mask : (abs stateIn).mask = some a.star := by
    rw [recordState, starReading]
    exact claimFacts.mask
  have tree : lastTree (basePar p cur) (abs stateIn).book a.member a.star = some a.tree := by
    rw [recordState, memberReading, claimMember, starReading, treeReading]
    exact RecordBaseTree.lastTree_of_circuit (basePar p cur) recordFrame.book
      (RecordBaseTree.inputOf recordCells claimCells treeCells) placeCapacity treeCapacity
      treeOffset treeEnv treeVar treeInput treeHolds
  have pair : lastPairOk (basePar p cur) (abs stateIn).st a.stage a.member a.star = true := by
    rw [stateSt, memberReading, starReading]
    exact RecordBasePair.lastPairOk_of_circuit recordCodes a.stage (basePar p cur)
      recordFrame recordCells memberCell oracleCapacity membershipCapacity
      pairOffset pairEnv pairVar pairInput pairHolds
  have planFacts := RecordBasePlan.facts_of_circuit p j cur [dL, dB] recordCodes a.stage
    planOffset planEnv planHolds
  let guards : K12Base.Guards p j cur dL dB (abs stateIn) rL rB g :=
    ⟨a.row, a.layout, a.stage, a.member, a.star, a.tree, pass,
      planFacts.stageAt, positions, member,
      mask, pair, tree, hrange, planFacts.plan⟩
  obtain ⟨code, hc⟩ := planFacts.code
  have hcode : (abs stateIn).st.codes.base[a.stage.code]? = some code := by
    simpa only [stateSt, PartState.frontAbs_codes] using hc
  have hd := (K12BaseValue.guarded_base_of_circuit M plan idx p j cur dL dB (abs stateIn)
    n width starts
    offset env iv i hi hh rL rB g xs v guards code hcode planFacts.finalStage noKept
    binding link inside (settle code hcode) (shape code hcode)).2
  apply blockStep_of_abs abs stateIn stateOut _ w _ _ hout
  apply RC.stepOfReady ft
  · simpa only [Part.at, hl] using ready
  · simpa only [Part.at, hl, hv, hg] using hd

namespace Fold

/-- Decoded prefix data and the two explicit intermediate ground states. -/
abbrev Data := RecordFoldChecks.Data

/-- Compatibility with K12-4's interpreter lemma, using derived record facts. -/
def context (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (cut : List Fmt.DeclaredRound)
    (t : T12) (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (next : Nat × Nat) (a : Data) (h : RecordFoldChecks.Facts p cut t rs gs row L stage a)
    (hf : RecordFoldPlan.Facts p j cur cut stage next a.eE a.eR)
    (spendClauses : First.Close.named (Ground.spendAsMaskL a.d1.st a.id) = .ok ())
    (spend : Ground.spendAsMaskP a.d1 a.id = some a.d2) :
    K12Fold.Context (OnBytes.ioppFoldShape stage L) row t.mask (lay p cut none t rs gs) where
  id := a.id
  d1 := a.d1
  d2 := a.d2
  guards := ⟨h.shapeFits, h.arrival, h.maskFits, spendClauses, spend, h.rowFits⟩
  eE := a.eE
  eR := a.eR
  rE := a.rE
  rR := a.rR
  entries := hf.entries
  rounds := h.rounds
  owed := rfl
  noRows := hf.noRows
  sum := a.sum
  eps := a.eps
  draws := a.draws
  heard := h.heard

end Fold

/-- Extract the ground result from the *proved* newGroupE result. -/
theorem newGroupP_of_newGroupE (s s' : H2K.PS) (code maskCode group : Nat)
    (h : H2K.newGroupE code maskCode s = .ok (group, s')) :
    Ground.newGroupP s.d code maskCode = some (group, s'.d) := by
  cases hg : Ground.newGroupP s.d code maskCode with
  | none => simp [H2K.newGroupE, H2K.opt, hg, Except.map] at h
  | some v =>
    simp only [H2K.newGroupE, hg, H2K.opt, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hs⟩
    rw [← hs]

/-- Fold: accepted K12-3/4 arithmetic and K12-5b allocation rows give the
actual foldAt field, including the new group and the full SingleRows recipe. -/
theorem fold_step_of_circuit (abs : Cells → T12) (stateIn : Cells)
    (p : P12) (j : Nat) (cur : Fmt.M1.Stage) (l : Laid) (w : BWit)
    (row : OnBytes.GroupRow) (L : OnBytes.GroupLayout) (stage : OnBytes.Params.IoppStage)
    (next : Nat × Nat) (a : Fold.Data)
    (recordCells : RecordFoldChecks.Witness p ((l.take (1 + cur.k)).map (·.1))
      (abs stateIn) (w.1.map noDigest)
      (RC.groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2) row L stage a)
    (planOffset : Nat) (planEnv : Environment (F P))
    (planHolds : ConstraintsHold.Soundness planEnv
      (((RecordFoldPlan.circuit p j cur ((l.take (1 + cur.k)).map (·.1))
        stage next a.eE a.eR).main ()).operations planOffset))
    (spendSize : PartState.FrontSize) (spendCodes : OnBytes.Codes)
    (spendBounds : RecordFront.FrontBounds spendSize spendCodes) (spendFrame : T12)
    (spendCells : PartState.FrontCells spendSize (F P)) (spendIndex : F P)
    (spendState : a.d1.st = (PartState.frontAbs spendCodes spendFrame spendCells).st)
    (spendIndexReading : a.id = spendIndex.val)
    (spentState : a.d2 = RecordSpend.after a.d1 a.id)
    (spendOffset : Nat) (spendEnv : Environment (F P))
    (spendVar : Var (RecordFront.AtInput spendSize) (F P))
    (spendInput : eval spendEnv spendVar = (⟨1, spendIndex⟩, RecordFront.frontDataOf spendCells))
    (spendHolds : ConstraintsHold.Soundness spendEnv
      ((RecordFront.atMain spendSize false spendCodes spendBounds spendVar).operations spendOffset))
    (ready : RC.StepReady ft ((l.take (1 + cur.k)).map (·.1)) w)
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Fold.Inputs stage.k) (F P)) (i : K12Fold.Inputs stage.k (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((K12Fold.main stage.k iv).operations offset))
    (bindings : K12Fold.RoundBindings i a.eR a.rR a.draws ∧
      toE i.sum = tw a.sum ∧ toE i.eps = tw a.eps ∧ toE i.target = tw row.target)
    (newOffset : Nat) (newEnv : Environment (F P))
    (newVar : Var K12Group.NewInputs (F P)) (newInput : K12Group.NewInputs (F P))
    (newHi : eval newEnv newVar = newInput)
    (newCodes : OnBytes.Codes) (newCodesEq : a.d2.st.codes = newCodes)
    (newBindings : K12Group.NewBindings
      (K12Fold.afterFold (lay p ((l.take (1 + cur.k)).map (·.1)) none (abs stateIn)
        (w.1.map noDigest) (RC.groupedCols ft ((l.take (1 + cur.k)).map (·.1)) w.1 w.2))
        a.d2 (1 + stage.k)) newInput)
    (newHolds : ConstraintsHold.Soundness newEnv
      ((K12Group.newRecordMain newCodes next.1 next.2 newVar).operations newOffset))
    (stateOut : OnBytes.E → Cells)
    (hout : ∀ claim, abs (stateOut claim) = K12Fold.afterJoin (abs stateIn)
      { a.d2 with st := Ground.withGroup a.d2.st next.1 next.2 }
      (OnBytes.foldOutput a.d2.st (OnBytes.ioppFoldShape stage L) row a.id a.eps
        (List.ofFn fun k : Fin stage.k => a.draws k) claim) a.d2.st.groups.size) :
    ∃ claim, blockStep ft (foldAt guardedProximityTestParts p j cur l : Block T12 Cl)
      (abs stateIn) w = some (abs (stateOut claim)) ∧ toE i.claims[stage.k] = tw claim := by
  let cut := (l.take (1 + cur.k)).map (·.1)
  let rs := w.1.map noDigest
  let gs := RC.groupedCols ft cut w.1 w.2
  let s := lay p cut none (abs stateIn) rs gs
  have recordFacts := RecordFoldChecks.facts p cut (abs stateIn) rs gs row L stage a recordCells
  have planFacts := RecordFoldPlan.facts_of_circuit p j cur cut stage next a.eE a.eR
    planOffset planEnv planHolds
  have spendFacts := RecordSpend.spend_of_circuit spendCodes spendBounds spendFrame spendCells
    spendIndex a.d1 spendState spendOffset spendEnv spendVar spendInput spendHolds
  have spendClauses : First.Close.named (Ground.spendAsMaskL a.d1.st a.id) = .ok () := by
    simpa only [spendIndexReading] using spendFacts.1
  have spend : Ground.spendAsMaskP a.d1 a.id = some a.d2 := by
    simpa only [spendIndexReading, spentState] using spendFacts.2
  let c := Fold.context p j cur cut (abs stateIn) rs gs row L stage next a recordFacts planFacts
    spendClauses spend
  let s1 := K12Fold.afterFold s a.d2 (1 + stage.k)
  obtain ⟨⟨claim, hf, hc⟩, _⟩ := K12Fold.foldE_of_circuit
    (OnBytes.ioppFoldShape stage L) row (abs stateIn).mask s c
    offset env iv i hi bindings hh
  obtain ⟨⟨hnewE, _, _⟩, _⟩ := K12Group.newGroupE_of_circuit s1 newCodes next.1 next.2
    newCodesEq newOffset newEnv newVar newInput newHi newBindings newHolds
  have hnew := newGroupP_of_newGroupE _ _ _ _ _ hnewE
  have hrange : inRange cut rs = true := by
    have h := K12Stages.inRange_of_roundsFit cut w.1 ready.1
    simpa only [rs, inRange_noDigest] using h
  obtain ⟨_, hd⟩ := K12Fold.guarded_fold_of_foldE p j cur cut (abs stateIn) rs gs
    row L stage next recordFacts.pass planFacts.stageAt planFacts.nextIdx
    (K12Fold.resultRows c claim) s1 hf _ _ hnew planFacts.entriesDone recordFacts.roundsDone
    recordFacts.opened planFacts.noStored planFacts.logN hrange
  refine ⟨claim, blockStep_of_abs abs stateIn (stateOut claim) _ w _ ?_ (hout claim), hc⟩
  apply RC.stepOfReady ft
  · exact ready
  · exact hd

end FlashVerify.Lane.Prox.K12Adapters
