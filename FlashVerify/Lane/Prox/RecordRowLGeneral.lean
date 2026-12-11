import FlashVerify.Lane.Prox.RecordRowShape
import FlashVerify.Lane.Prox.RecordMemberRow
import FlashVerify.Lane.Prox.RecordContext
import FlashVerify.Lane.Prox.RecordRowFrame

/-! RowL without a metadata template. The selected group, all shape clauses
and every member pad are checked from the same carried cells. The earlier
fixed-layout family retains its interface in RecordRowL. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

abbrev GeneralGroupInput (w : RowContextSize) (r : RowSize) :=
  ProvablePair (RowInput w r) (RowGroupCells w.members)

def generalContextView {w : RowContextSize} {r : RowSize} {F : Type} (i : RowInput w r F) :
    RowContextCells w F := i.1
def generalGroupRecordView {w : RowContextSize} {r : RowSize} {F : Type} (i : RowInput w r F) :
    RecordReadInput w.groups (RowGroupCells w.members) F :=
  (i.1.groupCount, (i.1.group, i.1.groups))
def generalShapeView {w : RowContextSize} {r : RowSize} {F : Type} (i : GeneralGroupInput w r F) :
    GroupRowInput w r F := ((i.1.1, i.2), i.1.2)
def generalMemberView {w : RowContextSize} {r : RowSize} {F : Type} [One F]
    (i : GeneralGroupInput w r F) : MemberPadInput w.oracles w.pads w.members (RowCells r) F :=
  contextMemberInput 1 i.1.1 i.2 i.1.2

def generalMemberPack {R : TypeMap} {w : RowContextSize} {F : Type} [One F]
    (c : RowContextCells w F) (g : RowGroupCells w.members F) (row : R F) :
    MemberPadInput w.oracles w.pads w.members R F :=
  ⟨1, g.memberCount, g.member, c.oracleCount, c.oracles, row⟩

theorem generalMemberPack_eval {R : TypeMap} [ProvableType R] {w : RowContextSize}
    (env : Environment (F P)) (c : RowContextCells w (Expression (F P)))
    (g : RowGroupCells w.members (Expression (F P))) (row : R (Expression (F P))) :
    eval env (generalMemberPack c g row) =
      generalMemberPack (eval env c) (eval env g) (eval env row) := by
  cases c
  cases g
  simp only [generalMemberPack, circuit_norm]

theorem generalContextView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : RowInput w r (Expression (F P))) :
    eval env (generalContextView i) = generalContextView (eval env i) := by
  rcases i with ⟨c, row⟩
  simp only [generalContextView, eval_pair]
theorem generalGroupRecordView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : RowInput w r (Expression (F P))) :
    eval env (generalGroupRecordView i) = generalGroupRecordView (eval env i) := by
  rcases i with ⟨c, row⟩
  simp only [generalGroupRecordView, eval_pair]
  cases c
  simp only [generalGroupRecordView, circuit_norm]
theorem generalShapeView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GeneralGroupInput w r (Expression (F P))) :
    eval env (generalShapeView i) = generalShapeView (eval env i) := by
  rcases i with ⟨⟨c, row⟩, g⟩
  have hsrc := eval_pair (α := RowInput w r) (β := RowGroupCells w.members) env (c, row) g
  have hcr := eval_pair (α := RowContextCells w) (β := RowCells r) env c row
  have hdst := eval_pair (α := RowShapeState w) (β := RowCells r) env (c, g) row
  have hcg := eval_pair (α := RowContextCells w) (β := RowGroupCells w.members) env c g
  dsimp only [generalShapeView]
  rw [hdst, hcg, hsrc, hcr]
theorem generalMemberView_eval {w : RowContextSize} {r : RowSize} (env : Environment (F P))
    (i : GeneralGroupInput w r (Expression (F P))) :
    eval env (generalMemberView i) = generalMemberView (eval env i) := by
  rcases i with ⟨⟨c, row⟩, g⟩
  have hsrc := eval_pair (α := RowInput w r) (β := RowGroupCells w.members) env (c, row) g
  have hcr := eval_pair (α := RowContextCells w) (β := RowCells r) env c row
  dsimp only [generalMemberView]
  rw [hsrc, hcr]
  change eval env (generalMemberPack c g row) =
    generalMemberPack (eval env c) (eval env g) (eval env row)
  exact generalMemberPack_eval env c g row

def generalGroupRead (w : RowContextSize) (r : RowSize) (hg : w.groups ≤ P) :=
  project (recordAt w.groups hg) generalGroupRecordView generalGroupRecordView generalGroupRecordView_eval
    (fun _ _ => trivial) (I := RowInput w r)

def generalRowBody (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r) (hp : w.pads ≤ P) :=
  both
    (project (rowShape w r q) generalShapeView generalShapeView generalShapeView_eval (fun _ _ => trivial))
    (project (rowMember w.oracles w.pads w.members r q.oracles hp q.members q.row)
      generalMemberView generalMemberView generalMemberView_eval (fun _ _ => trivial))
    (fun _ _ => trivial) (fun _ _ => trivial)
    (I := GeneralGroupInput w r)

@[implicit_reducible] def generalRowBodyConstant (w : RowContextSize) (r : RowSize)
    (q : RowShapeConfig w r) (hp : w.pads ≤ P) :
    Circuit.ConstantLength (fun i : Var (GeneralGroupInput w r) (F P) => generalRowBody w r q hp i) := by
  apply Circuit.ConstantLength.fromConstantLength
  intro i n
  have ht := fun x => (termShapeConstant w r q).localLength_eq x 0
  have hs := fun x => (singleShapeConstant w r q).localLength_eq x 0
  have hr := fun x => (runShapeConstant w r q).localLength_eq x 0
  have hf := fun x => (mainFormShapeConstant w r q).localLength_eq x 0
  simp only [circuit_norm, FormalCircuitBase.localLength] at ht hs hr hf
  simp only [generalRowBody, both, project, rowShape, rowShapeChecked, rowTermChecks, rowSingleChecks,
    rowRunChecks, rowMainFormChecks, gatedScan, rowTags, rowMember, memberPad, circuit_norm, ht, hs, hr, hf]

def generalRowChecked (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) : GeneralFormalCircuit (F P) (RowInput w r) unit := by
  letI := generalRowBodyConstant w r q hp
  exact withResult (generalGroupRead w r hg) (generalRowBody w r q hp)
    (fun _ _ => trivial) (fun _ _ => trivial)

theorem generalRowL_of_spec (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) (i : RowInput w r (F P)) (data : ProverData (F P))
    (h : (generalRowChecked w r q hg hp).Spec i () data) :
    Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true := by
  obtain ⟨group, hgroup, hshape, hpads⟩ := h
  change recordAtSpec (i.1.groupCount, (i.1.group, i.1.groups)) group at hgroup
  have hgroupAbs := selectedGroup_value i.1 group hgroup
  change rowShapeSpec ((i.1, group), i.2) at hshape
  change rowMemberClause (contextMemberInput 1 i.1 group i.2) at hpads
  obtain ⟨hrun, hkind, hterms, hunits, hruns, hforms⟩ := hshape
  exact (rowL_iff _ _ _).mpr ⟨rowGroupAbs group, hgroupAbs, hrun, hkind, hterms,
    hunits, hruns, hforms, contextMember_clause i.1 group i.2 hpads⟩

def rowLGeneralCircuit (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) := (generalRowChecked w r q hg hp).main

instance rowLGeneralElaborated (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) :
    ElaboratedCircuit (F P) (RowInput w r) unit (rowLGeneralCircuit w r q hg hp) :=
  (generalRowChecked w r q hg hp).elaborated

theorem rowLGeneral_soundness (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) :
    GeneralFormalCircuit.Soundness (Input := RowInput w r) (Output := unit) (F P)
      (rowLGeneralCircuit w r q hg hp) (fun _ _ => True)
      (fun i _ _ => Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true) := by
  intro offset env vars input hi ha hh
  have h := (generalRowChecked w r q hg hp).soundness offset env vars input hi trivial hh
  exact ⟨generalRowL_of_spec w r q hg hp input env.data h.1, h.2⟩

def rowLGeneralHonest (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) := (generalRowChecked w r q hg hp).ProverAssumptions

theorem rowLGeneralHonest_of_parts (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) (i : RowInput w r (F P))
    (data : ProverData (F P)) (hint : ProverHint (F P))
    (hbound : i.1.group.val < i.1.groupCount.val ∧ i.1.group.val < w.groups)
    (hshape : (rowShape w r q).ProverAssumptions
      ((i.1, i.1.groups[i.1.group.val]'(hbound.2)), i.2) data hint)
    (hpads : (rowMember w.oracles w.pads w.members r q.oracles hp q.members q.row).ProverAssumptions
      (contextMemberInput 1 i.1 (i.1.groups[i.1.group.val]'(hbound.2)) i.2) data hint) :
    rowLGeneralHonest w r q hg hp i data hint := by
  change (i.1.group.val < i.1.groupCount.val ∧ i.1.group.val < w.groups) ∧
    (∀ group, recordAtSpec (i.1.groupCount, (i.1.group, i.1.groups)) group →
      (rowShape w r q).ProverAssumptions ((i.1, group), i.2) data hint ∧
      (rowMember w.oracles w.pads w.members r q.oracles hp q.members q.row).ProverAssumptions
        (contextMemberInput 1 i.1 group i.2) data hint)
  refine ⟨hbound, ?_⟩
  intro group hread
  obtain ⟨hn, hc, he⟩ := hread
  subst group
  exact ⟨hshape, hpads⟩

theorem rowLGeneral_completeness (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) :
    GeneralFormalCircuit.Completeness (Input := RowInput w r) (Output := unit) (F P)
      (rowLGeneralCircuit w r q hg hp) (rowLGeneralHonest w r q hg hp) (fun _ _ _ => True) :=
  (generalRowChecked w r q hg hp).completeness

def rowLGeneral (w : RowContextSize) (r : RowSize) (q : RowShapeConfig w r)
    (hg : w.groups ≤ P) (hp : w.pads ≤ P) : GeneralFormalCircuit (F P) (RowInput w r) unit where
  main := rowLGeneralCircuit w r q hg hp
  elaborated := (generalRowChecked w r q hg hp).elaborated
  channelsWithRequirements := (generalRowChecked w r q hg hp).channelsWithRequirements
  requirementsChannelsLawful := (generalRowChecked w r q hg hp).requirementsChannelsLawful
  Spec i _ _ := Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true
  ProverAssumptions := rowLGeneralHonest w r q hg hp
  soundness := rowLGeneral_soundness w r q hg hp
  completeness := rowLGeneral_completeness w r q hg hp

end FlashVerify.Lane.Prox.Record
