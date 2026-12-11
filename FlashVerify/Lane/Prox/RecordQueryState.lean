import FlashVerify.Lane.Prox.PartState

/-! Keep query transport parametric in the row representation.  The generic
evaluation lemma is instantiated without unfolding a concrete row's cells. -/
namespace FlashVerify.Lane.Prox.Record
open FlashVerify.E3 PartState
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure RowQueryInput (R : TypeMap) (F : Type) where
  oracle : F
  part : F
  index : F
  row : R F
deriving ProvableStruct

def padQuery {R : TypeMap} {F : Type} (oracle : F) (p : PadCells F) (row : R F) :
    RowQueryInput R F := ⟨oracle, p.part, p.index, row⟩

theorem padQuery_eval {R : TypeMap} [ProvableType R] (env : Environment (F P))
    (oracle : Expression (F P)) (p : PadCells (Expression (F P))) (row : R (Expression (F P))) :
    eval env (padQuery oracle p row) = padQuery (env oracle) (eval env p) (eval env row) := by
  cases p
  simp only [padQuery, circuit_norm]

end FlashVerify.Lane.Prox.Record
