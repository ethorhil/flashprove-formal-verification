import FlashVerify.Lane.Prox.RecordTensor
import FlashVerify.Lane.Prox.RecordDense

/-!
# Tensor evaluation with cell-valued geometry

The query index in this module is a layout parameter. Counts, dense variable
positions, offset and coefficient data are cells. A cell-valued query still
needs a separate bit-decomposition assembly before the member-pad scan can
use this evaluator.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def tensorCellsSmall {pairs dense values : Nat}
    (i : TensorCells pairs dense values (F P)) : Prop :=
  denseSliceSmall (⟨i.denseCount, i.denseVars, i.first, i.valueCount, i.data⟩ :
    DenseSliceInput dense values (F P))

def tensorCellsMain (pairs dense values : Nat) (hp : pairs ≤ P) (hd : dense ≤ P)
    (hv : values ≤ P) (hc : dense ≤ 31) (j : Nat) (hj : j < 2 ^ 64)
    (i : Var (TensorCells pairs dense values) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let prod ← tensorProduct pairs hp j ⟨i.scalar, i.pairCount, i.factors⟩
  let tail ← denseSlice dense values hc hd hv j hj
    ⟨i.denseCount, i.denseVars, i.first, i.valueCount, i.data⟩
  E3.Mul ⟨prod, tail⟩

instance tensorCellsElaborated (pairs dense values : Nat) (hp : pairs ≤ P) (hd : dense ≤ P)
    (hv : values ≤ P) (hc : dense ≤ 31) (j : Nat) (hj : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (TensorCells pairs dense values) Ext
      (tensorCellsMain pairs dense values hp hd hv hc j hj) := by
  elaborate_circuit

def tensorCellsSpec {pairs dense values : Nat} (j : Nat)
    (i : TensorCells pairs dense values (F P)) (o : Ext (F P)) : Prop :=
  element o = (tensorAbs i).entry j

theorem tensorCells_value {pairs dense values : Nat} (j : Nat)
    (i : TensorCells pairs dense values (F P)) (prod tail o : Ext (F P))
    (hp : tensorProductSpec j ⟨i.scalar, i.pairCount, i.factors⟩ prod)
    (hd : denseSliceSpec j ⟨i.denseCount, i.denseVars, i.first, i.valueCount, i.data⟩ tail)
    (ho : toE o = toE prod * toE tail) : tensorCellsSpec j i o := by
  change enc (toE o) = _
  rw [ho, enc_mul]
  change OnBytes.mulE (element prod) (element tail) = _
  change element prod = _ at hp
  rw [hp]
  unfold denseSliceSpec at hd
  rw [hd]
  unfold OnBytes.Tensor.entry tensorAbs
  split
  · rw [← hp]
    change OnBytes.mulE (enc (toE prod)) (enc 1) = enc (toE prod)
    rw [← enc_mul, mul_one]
  · rfl

theorem tensorCells_soundness (pairs dense values : Nat) (hp : pairs ≤ P) (hd : dense ≤ P)
    (hv : values ≤ P) (hc : dense ≤ 31) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P) (tensorCellsMain pairs dense values hp hd hv hc j hj)
      (fun _ _ => True) (fun i o _ => tensorCellsSpec j i o) := by
  circuit_proof_start [tensorCellsMain, tensorProduct, denseSlice, E3.Mul, mulSpec]
  obtain ⟨hs, hpc, hdc, hvc, hf, hdv, hfirst, hdata⟩ := h_input
  obtain ⟨hprod, htail, hout⟩ := h_holds
  exact tensorCells_value j _ _ _ _ hprod htail hout

theorem tensorCells_completeness (pairs dense values : Nat) (hp : pairs ≤ P) (hd : dense ≤ P)
    (hv : values ≤ P) (hc : dense ≤ 31) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P) (tensorCellsMain pairs dense values hp hd hv hc j hj)
      (fun i _ _ => tensorCellsSmall i) (fun _ _ _ => True) := by
  circuit_proof_start [tensorCellsMain, tensorProduct, denseSlice, E3.Mul]
  exact h_assumptions

def tensorCells (pairs dense values : Nat) (hp : pairs ≤ P) (hd : dense ≤ P)
    (hv : values ≤ P) (hc : dense ≤ 31) (j : Nat) (hj : j < 2 ^ 64) :
    GeneralFormalCircuit (F P) (TensorCells pairs dense values) Ext where
  main := tensorCellsMain pairs dense values hp hd hv hc j hj
  Assumptions _ _ := True
  Spec i o _ := tensorCellsSpec j i o
  ProverAssumptions i _ _ := tensorCellsSmall i
  soundness := tensorCells_soundness pairs dense values hp hd hv hc j hj
  completeness := tensorCells_completeness pairs dense values hp hd hv hc j hj

end FlashVerify.Lane.Prox.Record
