import FlashVerify.Lane.Prox.RecordStorage

/-! A storage diagnostic, not a claim about reached stored executions.
Even valid rows with one short run need producer provenance to bound the
backing buffer in the current exact carrier. -/
namespace FlashVerify.Lane.Prox.PartState
open FlashVerify.E3 VerifiableInference.Desc
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def storageTestStatement (codes : OnBytes.Codes) : OnBytes.Statement where
  codes := codes
  oracles := #[{ shape := { code := 0, mainRows := 1 } }]
  groups := #[{ code := 0, members := #[0] }]

def storageTestRow (capacity : Nat) : OnBytes.Row where
  runs := #[⟨0, .main, 0, 1,
    .stretch (Array.replicate (capacity + 1) 0) 0 1⟩]

theorem storageTestRow_rowL (codes : OnBytes.Codes) (capacity : Nat) :
    Ground.ok (Ground.rowL (storageTestStatement codes) 0 (storageTestRow capacity)) = true := by
  simp [Ground.rowL, Ground.ok, Ground.has, storageTestStatement, storageTestRow,
    Own.coeffsInside, Own.placeFits, Own.tableThere, OnBytes.Coeffs.size, OnBytes.OracleShape.rows]

theorem storageTestRow_not_storage (w : RowSize) :
    ¬ RowStorage w (storageTestRow w.stretch) := by
  intro h
  have hr := h.run ⟨0, .main, 0, 1,
    .stretch (Array.replicate (w.stretch + 1) 0) 0 1⟩ (by simp [storageTestRow])
  simp only [CoeffStorage, Array.size_replicate] at hr
  omega

theorem rowL_does_not_bound_storage (codes : OnBytes.Codes) (w : RowSize) :
    ∃ r : OnBytes.Row,
      Ground.ok (Ground.rowL (storageTestStatement codes) 0 r) = true ∧
      ¬ ∃ x : RowCells w (F P), { r with target := OnBytes.zeroE } = rowAbs x := by
  refine ⟨storageTestRow w.stretch, storageTestRow_rowL codes w.stretch, ?_⟩
  rintro ⟨x, hx⟩
  exact storageTestRow_not_storage w (rowStorage_of_cells x hx)

end FlashVerify.Lane.Prox.PartState
