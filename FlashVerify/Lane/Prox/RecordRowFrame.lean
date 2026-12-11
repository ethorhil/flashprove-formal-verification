import FlashVerify.Lane.Prox.RecordRowPad

/-! The structural view needed to apply rowL gadgets to a live Statement.
Unused fields are framed out, rather than requiring the live record itself
to equal the minimal record reconstructed by PartState. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def rowCodeFrame (c : OnBytes.Code) : OnBytes.Code := ⟨0, c.ell, 0⟩
def rowOracleFrame (o : OnBytes.Oracle) : OnBytes.Oracle where
  shape := {
    code := o.shape.code
    maskCode := o.shape.maskCode
    mainRows := o.shape.mainRows
    maskRows := o.shape.maskRows
  }
  pad := o.pad
def rowGroupFrame (g : OnBytes.Group) : OnBytes.Group where
  code := 0
  inRun := g.inRun
  members := g.members
def rowStatementFrame (S : OnBytes.Statement) : OnBytes.Statement where
  codes := ⟨S.codes.base.map rowCodeFrame, S.codes.mask.map rowCodeFrame⟩
  oracles := S.oracles.map rowOracleFrame
  groups := S.groups.map rowGroupFrame

theorem rowCodeFrame_logEll (codes : Array OnBytes.Code) (k : Nat) :
    (((codes[k]?).map rowCodeFrame).getD default).logEll = ((codes[k]?).getD default).logEll := by
  cases h : codes[k]? <;> rfl

theorem rowStatementFrame_tableBits (S : OnBytes.Statement) (o : Nat) (p : OnBytes.Part) :
    (rowStatementFrame S).tableBits o p = S.tableBits o p := by
  unfold OnBytes.Statement.tableBits OnBytes.Statement.rowBits OnBytes.Statement.placeBits
  simp only [rowStatementFrame, Array.getElem?_map]
  cases h : S.oracles[o]? with
  | none => rfl
  | some oracle =>
    cases p <;>
      simp [rowOracleFrame, OnBytes.OracleShape.rows, rowCodeFrame_logEll]

theorem rowStatementFrame_tableThere (S : OnBytes.Statement) (o : Nat) (p : OnBytes.Part) :
    Own.tableThere (rowStatementFrame S) o p = Own.tableThere S o p := by
  unfold Own.tableThere
  simp only [rowStatementFrame, Array.getElem?_map]
  cases h : S.oracles[o]? with
  | none => rfl
  | some oracle => cases p <;> rfl

theorem rowStatementFrame_placeFits (S : OnBytes.Statement) (G : OnBytes.Group)
    (o : Nat) (p : OnBytes.Part) (vars index : Nat) :
    Own.placeFits (rowStatementFrame S) (rowGroupFrame G) o p vars index =
      Own.placeFits S G o p vars index := by
  simp only [Own.placeFits, rowStatementFrame_tableThere, rowStatementFrame_tableBits, rowGroupFrame]

theorem rowStatementFrame_pads (S : OnBytes.Statement) (o : Nat) :
    (((rowStatementFrame S).oracles[o]?).map (·.pad)).getD [] =
      ((S.oracles[o]?).map (·.pad)).getD [] := by
  simp only [rowStatementFrame, Array.getElem?_map]
  cases h : S.oracles[o]? <;> rfl

theorem rowStatementFrame_groups (S : OnBytes.Statement) :
    (rowStatementFrame S).groups = S.groups.map rowGroupFrame := rfl

theorem rowStatementFrame_rowL (S : OnBytes.Statement) (g : Nat) (row : OnBytes.Row) :
    Ground.rowL (rowStatementFrame S) g row = Ground.rowL S g row := by
  simp only [Ground.rowL, Ground.has, rowStatementFrame_groups, Array.getElem?_map]
  cases h : S.groups[g]? with
  | none => rfl
  | some G =>
    simp only [Option.map_some, Option.getD_some, Option.isSome_some]
    simp_rw [rowStatementFrame_placeFits, rowStatementFrame_tableBits, rowStatementFrame_pads]
    rfl

/-- Only a structural view binding remains when applying the circuit result
to a live record. This is not a row predicate or coefficient-evaluation
hypothesis. The target is framed out because rowL never reads it. -/
theorem rowL_of_read_view {w : RowContextSize} {r : RowSize}
    (i : RowInput w r (F P)) (S : OnBytes.Statement) (g : Nat) (row : OnBytes.Row)
    (hcontext : rowStatementFrame S = rowStatementFrame (rowStatementAbs i.1))
    (hgroup : g = i.1.group.val)
    (hrow : { row with target := OnBytes.zeroE } = rowAbs i.2)
    (hchecked : Ground.ok (Ground.rowL (rowStatementAbs i.1) i.1.group.val (rowAbs i.2)) = true) :
    Ground.ok (Ground.rowL S g row) = true := by
  rw [← rowStatementFrame_rowL S g row, hcontext, rowStatementFrame_rowL, hgroup]
  rw [← rowL_target_frame (rowStatementAbs i.1) i.1.group.val row OnBytes.zeroE, hrow]
  exact hchecked

end FlashVerify.Lane.Prox.Record
