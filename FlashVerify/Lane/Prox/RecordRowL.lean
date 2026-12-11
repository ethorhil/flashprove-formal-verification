import FlashVerify.Lane.Prox.RecordRowPad
import FlashVerify.Lane.Prox.RecordMemberRow
import FlashVerify.Lane.Prox.RecordRead
import FlashVerify.Lane.Prox.RecordGatedRange
import FlashVerify.Lane.Prox.RecordDensePair
import FlashVerify.Lane.Prox.RecordDistinct
import FlashVerify.Lane.Prox.RecordContext
import FlashVerify.Lane.Prox.RecordTensorPairs
import FlashVerify.Lane.Prox.RecordAssembly

/-! Full rowL assembly for a fixed metadata layout. Numeric metadata is
checked against the layout by equality constraints; coefficients remain
cells, and dense-variable pairs and member pads are checked from those cells.
This circuit family does not accept arbitrary runtime shape changes under
one layout. The layout carries no assumed predicate and need not be valid:
an invalid layout makes the shape assertion unsatisfiable. -/

namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rowLayoutGood {w : RowContextSize} {r : RowSize} (layout : RowInput w r (F P)) : Bool :=
  rowShapeTest (rowStatementAbs layout.1) layout.1.group.val (rowAbs (rowShapeCells layout.2))

theorem rowL_of_components {w : RowContextSize} {r : RowSize}
    (layout input : RowInput w r (F P)) (group : RowGroupCells w.members (F P))
    (hshape : shapeInput input = shapeInput layout ∧ rowLayoutGood layout = true)
    (hpairs : rowPairsGood input.2)
    (hgroup : (rowStatementAbs input.1).groups[input.1.group.val]? = some (rowGroupAbs group))
    (hpad : rowMemberClause (contextMemberInput 1 input.1 group input.2)) :
    Ground.ok (Ground.rowL (rowStatementAbs input.1) input.1.group.val (rowAbs input.2)) = true := by
  have hc := congrArg (fun i : RowInput w r (F P) => i.1) hshape.1
  have hr := congrArg (fun i : RowInput w r (F P) => i.2) hshape.1
  change input.1 = layout.1 at hc
  change rowShapeCells input.2 = rowShapeCells layout.2 at hr
  have hs : rowShapeTest (rowStatementAbs input.1) input.1.group.val (rowAbs input.2) = true := by
    rw [rowShapeCells_test _ _ _ hpairs, hc, hr]
    exact hshape.2
  obtain ⟨G, hG, hinRun, hkind, hterms, hunits, hruns, hforms⟩ :=
    (rowShapeTest_iff _ _ _).mp hs
  have hsame : G = rowGroupAbs group := Option.some.inj (hG.symm.trans hgroup)
  subst G
  exact (rowL_iff _ _ _).mpr ⟨rowGroupAbs group, hgroup, hinRun, hkind,
    hterms, hunits, hruns, hforms, contextMember_clause input.1 group input.2 hpad⟩

theorem contextMemberInput_eval {w : RowContextSize} {r : RowSize}
    (env : Environment (F P)) (en : Expression (F P))
    (context : RowContextCells w (Expression (F P)))
    (group : RowGroupCells w.members (Expression (F P))) (row : RowCells r (Expression (F P))) :
    ProvableStruct.eval env (contextMemberInput en context group row) =
      contextMemberInput (env en) (ProvableStruct.eval env context)
        (ProvableStruct.eval env group) (ProvableStruct.eval env row) := by
  cases context
  cases group
  simp only [contextMemberInput, circuit_norm]

def rowShapeLock (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P)) :
    GeneralFormalCircuit (F P) (RowInput w r) unit :=
  projectedLock (I := RowInput w r) (J := RowInput w r)
    (fun vars => shapeInput vars) (fun values => shapeInput values)
    shapeInput_eval (shapeInput layout) (rowLayoutGood layout)

@[implicit_reducible] def rowMemberConstant (w : RowContextSize) (r : RowSize)
    (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P) (hw : RowCapacity r) :
    Circuit.ConstantLength (fun x : Var (MemberPadInput w.oracles w.pads w.members (RowCells r)) (F P) =>
      rowMember w.oracles w.pads w.members r ho hp hm hw x) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  simp only [rowMember, memberPad, circuit_norm]

def rowLCircuit (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P))
    (hg : w.groups ≤ P) (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P)
    (hw : RowCapacity r) (i : Var (RowInput w r) (F P)) : Circuit (F P) Unit := by
  letI := rowMemberConstant w r ho hp hm hw
  exact assemblyMain (rowShapeLock w r layout)
    (rowPairs r hw.terms hw.forms hw.tensors hw.pairs hw.dense)
    (selectedGroup w hg) (rowMember w.oracles w.pads w.members r ho hp hm hw)
    (fun c g row => contextMemberInput 1 c g row) i

instance rowLElaborated (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P))
    (hg : w.groups ≤ P) (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P)
    (hw : RowCapacity r) :
    ElaboratedCircuit (F P) (RowInput w r) unit (rowLCircuit w r layout hg ho hp hm hw) := by
  letI := rowMemberConstant w r ho hp hm hw
  exact assemblyElaborated (rowShapeLock w r layout)
    (rowPairs r hw.terms hw.forms hw.tensors hw.pairs hw.dense)
    (selectedGroup w hg) (rowMember w.oracles w.pads w.members r ho hp hm hw)
    (fun c g row => contextMemberInput 1 c g row)

theorem rowL_soundness (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P))
    (hg : w.groups ≤ P) (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P)
    (hw : RowCapacity r) :
    GeneralFormalCircuit.Soundness (Input := RowInput w r) (Output := unit) (F P)
      (rowLCircuit w r layout hg ho hp hm hw) (fun _ _ => True)
      (fun i _ _ => Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true) := by
  intro offset env vars input hi ha hh
  let S := rowShapeLock w r layout
  let T := rowPairs r hw.terms hw.forms hw.tensors hw.pairs hw.dense
  let U := selectedGroup w hg
  let V := rowMember w.oracles w.pads w.members r ho hp hm hw
  letI := rowMemberConstant w r ho hp hm hw
  have h := assembly_soundness (S := S) (T := T) (U := U) (V := V)
    (packVars := fun c g row => contextMemberInput 1 c g row)
    (packValues := fun c g row => contextMemberInput 1 c g row)
    (pack_eval := fun env c g row => contextMemberInput_eval env 1 c g row)
    (hS := fun _ _ => trivial) (hT := fun _ _ => trivial)
    (hU := fun _ _ => trivial) (hV := fun _ _ => trivial)
    offset env vars input hi trivial hh
  obtain ⟨group, hs, ht, hu, hv⟩ := h.1
  exact ⟨rowL_of_components layout input group hs ht hu hv, h.2⟩

/-- Honest-prover domain for this fixed-layout family. The final conjunct is
the existing scan's explicit coefficient-size/zero domain. None of these are
soundness assumptions. -/
@[irreducible] def rowLHonest {w : RowContextSize} {r : RowSize}
    (layout i : RowInput w r (F P))
    (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P) (hw : RowCapacity r)
    (d : ProverData (F P)) (hint : ProverHint (F P)) : Prop :=
  (shapeInput i = shapeInput layout ∧ rowLayoutGood layout = true) ∧
  rowPairsGood i.2 ∧
  (i.1.group.val < i.1.groupCount.val ∧ i.1.group.val < w.groups) ∧
  (∀ group : RowGroupCells w.members (F P),
    (rowStatementAbs i.1).groups[i.1.group.val]? = some (rowGroupAbs group) →
    (rowMember w.oracles w.pads w.members r ho hp hm hw).ProverAssumptions
      (contextMemberInput 1 i.1 group i.2) d hint)

theorem rowL_completeness (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P))
    (hg : w.groups ≤ P) (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P)
    (hw : RowCapacity r) :
    GeneralFormalCircuit.Completeness (Input := RowInput w r) (Output := unit) (F P)
      (rowLCircuit w r layout hg ho hp hm hw)
      (fun i d hint => rowLHonest layout i ho hp hm hw d hint) (fun _ _ _ => True) := by

  intro offset env vars henv input hi ha
  let S := rowShapeLock w r layout
  let T := rowPairs r hw.terms hw.forms hw.tensors hw.pairs hw.dense
  let U := selectedGroup w hg
  let V := rowMember w.oracles w.pads w.members r ho hp hm hw
  letI := rowMemberConstant w r ho hp hm hw
  have honest : assemblyHonest S T U V
      (fun c g row => contextMemberInput 1 c g row) input env.data env.hint := by
    unfold rowLHonest at ha
    exact ha
  exact assembly_completeness (S := S) (T := T) (U := U) (V := V)
    (packVars := fun c g row => contextMemberInput 1 c g row)
    (packValues := fun c g row => contextMemberInput 1 c g row)
    (pack_eval := fun env c g row => contextMemberInput_eval env 1 c g row)
    (hS := fun _ _ => trivial) (hT := fun _ _ => trivial)
    (hU := fun _ _ => trivial) (hV := fun _ _ => trivial)
    offset env vars henv input hi honest

def rowL (w : RowContextSize) (r : RowSize) (layout : RowInput w r (F P))
    (hg : w.groups ≤ P) (ho : w.oracles ≤ P) (hp : w.pads ≤ P) (hm : w.members ≤ P)
    (hw : RowCapacity r) : GeneralFormalCircuit (F P) (RowInput w r) unit where
  main := rowLCircuit w r layout hg ho hp hm hw
  Spec i _ _ := Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true
  ProverAssumptions i d hint := rowLHonest layout i ho hp hm hw d hint
  soundness := rowL_soundness w r layout hg ho hp hm hw
  completeness := rowL_completeness w r layout hg ho hp hm hw

end FlashVerify.Lane.Prox.Record
