import FlashVerify.Lane.Prox.RecordRead
import FlashVerify.Lane.Prox.RecordMemberRow

/-! Selection of the actual carried group and transport of its member-pad
clause to the carried Statement. No group-lookup success is assumed. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def selectedGroupMain (w : RowContextSize) (hg : w.groups ≤ P)
    (i : Var (RowContextCells w) (F P)) :
    Circuit (F P) (Var (RowGroupCells w.members) (F P)) :=
  recordAt w.groups hg (i.groupCount, (i.group, i.groups))

instance selectedGroupElaborated (w : RowContextSize) (hg : w.groups ≤ P) :
    ElaboratedCircuit (F P) (RowContextCells w) (RowGroupCells w.members)
      (selectedGroupMain w hg) := by
  elaborate_circuit

theorem selectedGroup_value {w : RowContextSize} (i : RowContextCells w (F P))
    (g : RowGroupCells w.members (F P))
    (h : recordAtSpec (i.groupCount, (i.group, i.groups)) g) :
    (rowStatementAbs i).groups[i.group.val]? = some (rowGroupAbs g) := by
  obtain ⟨hn, hc, rfl⟩ := h
  simp only [rowStatementAbs, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_take, hc, ↓reduceIte, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hn, Option.map_some]

theorem selectedGroup_soundness (w : RowContextSize) (hg : w.groups ≤ P) :
    GeneralFormalCircuit.Soundness (Input := RowContextCells w)
      (Output := RowGroupCells w.members) (F P) (selectedGroupMain w hg)
      (fun _ _ => True)
      (fun i g _ => (rowStatementAbs i).groups[i.group.val]? = some (rowGroupAbs g)) := by
  circuit_proof_start [selectedGroupMain, recordAt]
  exact selectedGroup_value
    (⟨input_baseCodeCount, input_maskCodeCount, input_oracleCount, input_groupCount,
      input_baseCodes, input_maskCodes, input_oracles, input_groups,
      input_group⟩ : RowContextCells w (F P)) _ h_holds

theorem selectedGroup_completeness (w : RowContextSize) (hg : w.groups ≤ P) :
    GeneralFormalCircuit.Completeness (Input := RowContextCells w)
      (Output := RowGroupCells w.members) (F P) (selectedGroupMain w hg)
      (fun i _ _ => i.group.val < i.groupCount.val ∧ i.group.val < w.groups)
      (fun _ _ _ => True) := by
  circuit_proof_start [selectedGroupMain, recordAt]
  exact h_assumptions

def selectedGroup (w : RowContextSize) (hg : w.groups ≤ P) :
    GeneralFormalCircuit (F P) (RowContextCells w) (RowGroupCells w.members) where
  main := selectedGroupMain w hg
  Assumptions _ _ := True
  Spec i g _ := (rowStatementAbs i).groups[i.group.val]? = some (rowGroupAbs g)
  ProverAssumptions i _ _ := i.group.val < i.groupCount.val ∧ i.group.val < w.groups
  soundness := selectedGroup_soundness w hg
  completeness := selectedGroup_completeness w hg

def contextMemberInput {w : RowContextSize} {r : RowSize} {F : Type}
    (enabled : F) (i : RowContextCells w F) (g : RowGroupCells w.members F)
    (row : RowCells r F) : MemberPadInput w.oracles w.pads w.members (RowCells r) F :=
  ⟨enabled, g.memberCount, g.member, i.oracleCount, i.oracles, row⟩

theorem contextMember_clause {w : RowContextSize} {r : RowSize}
    (i : RowContextCells w (F P)) (g : RowGroupCells w.members (F P))
    (row : RowCells r (F P))
    (h : rowMemberClause (contextMemberInput 1 i g row)) :
    ∀ j (hj : j < (rowGroupAbs g).members.size),
      ∀ q ∈ (((rowStatementAbs i).oracles[(rowGroupAbs g).members[j]]?).map (·.pad)).getD [],
        rowValue (rowAbs row) (rowGroupAbs g).members[j] q.1 q.2 = 0 := by
  exact h rfl

end FlashVerify.Lane.Prox.Record
