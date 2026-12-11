import FlashVerify.Lane.Batch.K9PhysicalSources

/-! A physical update row with its source reader wired into updateC. The old vector,
address and coefficient cannot be replaced between the reader and the arithmetic row.
The source layout uses K9SourceViews' full-state authenticated view; its producer is required.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9SourceUpdate

open FlashVerify.Contract FlashVerify.Serial
open VerifiableInference.Desc.First (S)
open VerifiableInference.Desc.K9 (atS)
open K9WordRows

variable (CC : TypeMap) [ProvableType CC] (absCore : CC (F P) → FirstCore)

abbrev Input (n : Nat) := ProvablePair (K9Carry.Cells CC absCore)
  (ProvablePair (UpdateIn n) RestCut)

def main (n : Nat) [NeZero n] (x : Var (Input CC absCore n) (F P)) :
    Circuit (F P) (Var (ProvableVector E3.Ext n) (F P)) := do
  let input ← K9SourceViews.readC CC absCore (UpdateIn n) x
  updateC n input

instance elaborated (n : Nat) [NeZero n] :
    ElaboratedCircuit (F P) (Input CC absCore n) (ProvableVector E3.Ext n)
      (main CC absCore n) := by elaborate_circuit

theorem soundness (n : Nat) [NeZero n] :
    GeneralFormalCircuit.Soundness (F P) (main CC absCore n)
      (fun _ _ => True) (fun x o _ => UpdateSpec x.2.1 o) := by
  circuit_proof_start [main, K9SourceViews.readC, updateC]
  exact h_holds.1 ▸ h_holds.2

theorem completeness (n : Nat) [NeZero n] :
    GeneralFormalCircuit.Completeness (F P) (main CC absCore n)
      (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [main, K9SourceViews.readC, updateC]

def circuit (n : Nat) [NeZero n] : GeneralFormalCircuit (F P) (Input CC absCore n)
    (ProvableVector E3.Ext n) where
  main := main CC absCore n
  elaborated := elaborated CC absCore n
  Spec x o _ := UpdateSpec x.2.1 o
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := soundness CC absCore n
  completeness := completeness CC absCore n

theorem exact (n : Nat) [NeZero n] (hn : n ≤ P)
    {view : OnBytes.Model.Fork → Option K9PhysicalSources.Source}
    {x : (K9PhysicalSources.rel CC absCore n view).Cells (F P)}
    {s : S} {p : K9Seq.Part} {output : Vector (E3.Ext (F P)) n} {d : ProverData (F P)}
    {old : Array OnBytes.E} {address : Nat} {coefficient weight : OnBytes.E}
    (hr : (K9PhysicalSources.rel CC absCore n view).Rel x s)
    (hp : atS.get? s = some p) (hv : view p.F = some (old,address,coefficient))
    (hw : K9Batch.eOf x.2.1.weight = weight)
    (hs : (circuit CC absCore n).Spec x output d) :
    words output = old.modify address
      (fun v => OnBytes.addE v (OnBytes.mulE weight coefficient)) :=
  K9PhysicalSources.update_of_read CC absCore hn (d := d) hr hp rfl hv hw hs

theorem localLength (n : Nat) [NeZero n] (x : Var (Input CC absCore n) (F P)) :
    (circuit CC absCore n).localLength x = 5 * n := by
  simp [circuit, main, K9SourceViews.readC, K9SourceViews.readMain, updateC, updateMain,
    cellC, cellMain, selectC, selectMain, E3.MAdd, E3.maddMain, E3.witnessEq,
    circuit_norm, Nat.mul_comm]

end FlashVerify.Lane.Batch.K9SourceUpdate
