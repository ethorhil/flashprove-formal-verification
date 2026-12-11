import FlashVerify.Lane.Prox.RecordFoldShape
import FlashVerify.Lane.Prox.RecordTensorPairs
import FlashVerify.Lane.Prox.RecordFrontCompose

/-! FOLD's group-row shape check at a fixed metadata layout. Scalar, pair,
dense and single-entry coefficients remain cells. All dense-variable factors
that formFits reads are checked by the existing formPairs/rowPairs circuits.
The main/mask/kept form metadata is locked, including every prefix count. -/
namespace FlashVerify.Lane.Prox.RecordFoldRow
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def passMain (tag : Expression (F P)) : Circuit (F P) Unit := tag === 1

instance passElaborated : ElaboratedCircuit (F P) field unit passMain := by elaborate_circuit

theorem pass_soundness : FormalAssertion.Soundness (Input := field) (F P) passMain
    (fun _ => True) (fun tag => tag = 1) := by
  circuit_proof_start [passMain]
  exact h_holds

theorem pass_completeness : FormalAssertion.Completeness (Input := field) (F P) passMain
    (fun _ => True) (fun tag => tag = 1) := by
  circuit_proof_start [passMain]
  exact h_spec

def passCircuit : FormalAssertion (F P) field where
  main := passMain
  Spec tag := tag = 1
  soundness := pass_soundness
  completeness := pass_completeness

abbrev Form (w : RowSize) := FormCells w.tensors w.entries w.pairs w.dense w.values
abbrev Inputs (w : RowSize) := ProvablePair (Form w) (ProvablePair field (RowCells w))

def metadata {w : RowSize} {K : Type} [Zero K] [One K] (i : Inputs w K) : Inputs w K :=
  (formShapeCells i.1, (i.2.1, rowShapeCells i.2.2))

theorem input_eval {w : RowSize} (env : Environment (F P)) (i : Var (Inputs w) (F P)) :
    eval env i = (ProvableStruct.eval env i.1,
      (Expression.eval env i.2.1, ProvableStruct.eval env i.2.2)) := by
  rw [CircuitType.eval_var_provablePair (M := Form w) (N := ProvablePair field (RowCells w)) env i,
    CircuitType.eval_var_provablePair (M := field) (N := RowCells w) env i.2]
  simp only [ProvableStruct.eval_eq_eval, CircuitType.eval_var_field]

theorem metadata_eval {w : RowSize} (env : Environment (F P)) (i : Var (Inputs w) (F P)) :
    eval env (metadata i) = metadata (eval env i) := by
  rw [input_eval env (metadata i), input_eval env i]
  simp only [metadata, formShapeCells_eval, rowShapeCells_eval]

def row {w : RowSize} (frame : OnBytes.GroupRow) (i : Inputs w (F P)) : OnBytes.GroupRow :=
  { frame with
    c := formAbs i.1
    d := Array.ofFn fun k : Fin i.2.1.val => frame.d.getD k.val OnBytes.zeroE
    kept := ((i.2.2.forms.toList.take i.2.2.formCount.val).map fun f =>
      ({ oracle := f.oracle.val, c := formAbs f.form } : OnBytes.KeptForm)).toArray }

theorem row_frame {w : RowSize} (S : OnBytes.Statement) (shape : OnBytes.FoldShape)
    (frame : OnBytes.GroupRow) (i : Inputs w (F P)) :
    Own.foldRowFits S shape (row frame i) = Own.foldRowFits S shape (row default i) := by
  simp only [Own.foldRowFits, row, Array.size_ofFn]

theorem row_metadata {w : RowSize} (S : OnBytes.Statement) (shape : OnBytes.FoldShape)
    (i : Inputs w (F P)) (hf : formPairsGood i.1) (hk : rowPairsGood i.2.2) :
    Own.foldRowFits S shape (row default i) = Own.foldRowFits S shape (row default (metadata i)) := by
  simp only [Own.foldRowFits, row, Array.size_ofFn]
  rw [formShapeCells_fits i.1 hf]
  simp only [metadata, rowShapeCells, Array.size_ofFn, ← Array.all_toList,
    List.toList_toArray, Vector.toList_map, ← List.map_take, List.all_map]
  congr 1
  apply list_all_congr_mem
  intro f hmem
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hmem
  have hmin : j < min i.2.2.formCount.val w.forms := by simpa using hj
  rw [List.getElem_take, Vector.getElem_toList] at hfj
  subst f
  have hcap : j < w.forms := by omega
  have hcnt : j < i.2.2.formCount.val := by omega
  have hp : formPairsGood i.2.2.forms[j].form := by
    simpa only [Fin.getElem_fin] using hk.2 (⟨j, hcap⟩ : Fin w.forms) hcnt
  dsimp only [Function.comp_def, mainFormShapeCells]
  rw [formShapeCells_fits _ hp]

def lockCheck (w : RowSize) (S : OnBytes.Statement) (shape : OnBytes.FoldShape)
    (expected : Inputs w (F P)) : Checked (Inputs w) :=
  ⟨projectedLock metadata metadata metadata_eval (metadata expected)
    (Own.foldRowFits S shape (row default (metadata expected))), fun _ _ => trivial⟩

def pairsInput {w : RowSize} {K : Type} [One K] (i : Inputs w K) :
    FormPairsInput w.tensors w.entries w.pairs w.dense w.values K := ⟨1, i.1⟩

theorem formPair_eval {t e p d v : Nat} (env : Environment (F P))
    (f : FormCells t e p d v (Expression (F P))) :
    ProvableStruct.eval env (⟨1, f⟩ : FormPairsInput t e p d v (Expression (F P))) =
      ⟨1, ProvableStruct.eval env f⟩ := by
  cases f
  simp only [circuit_norm]

theorem pairsInput_eval {w : RowSize} (env : Environment (F P)) (i : Var (Inputs w) (F P)) :
    eval env (pairsInput i) = pairsInput (eval env i) := by
  rw [ProvableStruct.eval_eq_eval (α := FormPairsInput w.tensors w.entries w.pairs w.dense w.values),
    input_eval env i]
  exact formPair_eval env i.1

def mainPairs (w : RowSize) (cap : RowCapacity w) : Checked (Inputs w) :=
  project pairsInput pairsInput pairsInput_eval
    ⟨formPairs w.tensors w.entries w.pairs w.dense w.values
      cap.tensors cap.pairs cap.dense, fun _ _ => trivial⟩

def keptPairs (w : RowSize) (cap : RowCapacity w) : Checked (Inputs w) :=
  right (right ⟨rowPairs w cap.terms cap.forms cap.tensors cap.pairs cap.dense,
    fun _ _ => trivial⟩)

def checked (w : RowSize) (cap : RowCapacity w) (S : OnBytes.Statement)
    (shape : OnBytes.FoldShape) (expected : Inputs w (F P)) : Checked (Inputs w) :=
  both (lockCheck w S shape expected) (both (mainPairs w cap) (keptPairs w cap))

theorem rowFits_of_spec (w : RowSize) (cap : RowCapacity w) (S : OnBytes.Statement)
    (shape : OnBytes.FoldShape) (expected i : Inputs w (F P)) (frame : OnBytes.GroupRow)
    (d : ProverData (F P)) (h : (checked w cap S shape expected).circuit.Spec i () d) :
    Own.foldRowFits S shape (row frame i) = true := by
  obtain ⟨⟨heq, hgood⟩, hp, hk⟩ := h
  have hp' : formPairsGood i.1 := hp rfl
  change metadata i = metadata expected at heq
  change rowPairsGood i.2.2 at hk
  change Own.foldRowFits S shape (row default (metadata expected)) = true at hgood
  rw [row_frame, row_metadata S shape i hp' hk, heq]
  exact hgood

end FlashVerify.Lane.Prox.RecordFoldRow
