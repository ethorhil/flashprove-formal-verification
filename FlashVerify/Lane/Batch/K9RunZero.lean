import FlashVerify.Lane.Batch.K9WordEffects

/-! A computed exact-zero flag for canonical run-source words. The three scalar selectors
are constrained, including when the coefficient is nonzero in only its last coordinate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9RunZero

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext toE)

def main (x : Var Ext (F P)) : Circuit (F P) (Expression (F P)) := do
  let a ← K9WordRows.selectC x.c0
  let b ← K9WordRows.selectC x.c1
  let c ← K9WordRows.selectC x.c2
  let ab <== a * b
  let abc <== ab * c
  return abc

instance elaborated : ElaboratedCircuit (F P) Ext field main := by elaborate_circuit

def Spec (x : Ext (F P)) (b : F P) : Prop :=
  b = if x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 then 1 else 0

theorem soundness : GeneralFormalCircuit.Soundness (Input := Ext) (Output := field) (F P) main
    (fun _ _ => True) (fun x b _ => Spec x b) := by
  circuit_proof_all [main, K9WordRows.selectC, Spec]

theorem completeness : GeneralFormalCircuit.Completeness (Input := Ext) (Output := field) (F P) main
    (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_all [main, K9WordRows.selectC]

def circuit : GeneralFormalCircuit (F P) Ext field where
  main := main
  elaborated := elaborated
  Spec x b _ := Spec x b
  ProverAssumptions _ _ _ := True
  ProverSpec _ _ _ := True
  soundness := soundness
  completeness := completeness

theorem word_zero_iff (x : Ext (F P)) :
    OnBytes.isZeroE (K9Batch.eOf x) = true ↔ x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 := by
  rw [OnBytes.Slice.isZeroE_iff _ (K9Sums.okE_of_canonE (K9WordRows.canon_eOf x)),
    K9WordRows.read_eOf]
  change (⟨x.c0, x.c1, x.c2⟩ : Cb.Gl.E) = 0 ↔ _
  constructor
  · intro h
    exact ⟨congrArg Code.Cubic.c0 h, congrArg Code.Cubic.c1 h, congrArg Code.Cubic.c2 h⟩
  · rintro ⟨h0, h1, h2⟩
    exact Code.Cubic.ext h0 h1 h2

theorem flag {x : Ext (F P)} {b : F P} (hs : Spec x b) :
    b = K9Batch.bitOf (OnBytes.isZeroE (K9Batch.eOf x)) := by
  unfold Spec at hs
  by_cases h : x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0
  · rw [if_pos h] at hs
    rw [(word_zero_iff x).2 h]
    exact hs
  · have hz : OnBytes.isZeroE (K9Batch.eOf x) = false := by
      cases he : OnBytes.isZeroE (K9Batch.eOf x)
      · rfl
      · exact False.elim (h ((word_zero_iff x).1 he))
    rw [if_neg h] at hs
    rw [hz]
    exact hs

theorem localLength (x : Var Ext (F P)) : circuit.localLength x = 8 := by
  simp [circuit, main, K9WordRows.selectC, K9WordRows.selectMain, circuit_norm]

def BranchSpec (expected : Bool) (x : Ext (F P)) : Prop :=
  (if x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0 then (1 : F P) else 0) =
    K9Batch.bitOf expected

def branchMain (expected : Bool) (x : Var Ext (F P)) : Circuit (F P) Unit := do
  let b ← circuit x
  b === if expected then 1 else 0

instance branchElaborated (expected : Bool) : ElaboratedCircuit (F P) Ext unit
    (branchMain expected) := by elaborate_circuit

theorem branch_soundness (expected : Bool) : GeneralFormalCircuit.Soundness
    (Input := Ext) (Output := unit) (F P) (branchMain expected)
    (fun _ _ => True) (fun x _ _ => BranchSpec expected x) := by
  circuit_proof_start [branchMain, circuit, Spec, BranchSpec]
  have h := h_holds.1.symm.trans h_holds.2
  cases expected <;> simpa [K9Batch.bitOf, circuit_norm] using h

theorem branch_completeness (expected : Bool) : GeneralFormalCircuit.Completeness
    (Input := Ext) (Output := unit) (F P) (branchMain expected)
    (fun x _ _ => BranchSpec expected x) (fun _ _ _ => True) := by
  circuit_proof_start [branchMain, circuit, Spec, BranchSpec]
  cases expected <;> simp_all [K9Batch.bitOf, circuit_norm]

def branchC (expected : Bool) : GeneralFormalCircuit (F P) Ext unit where
  main := branchMain expected
  elaborated := branchElaborated expected
  Spec x _ _ := BranchSpec expected x
  ProverAssumptions x _ _ := BranchSpec expected x
  ProverSpec _ _ _ := True
  soundness := branch_soundness expected
  completeness := branch_completeness expected

theorem branch_word {expected : Bool} {x : Ext (F P)} (hs : BranchSpec expected x) :
    OnBytes.isZeroE (K9Batch.eOf x) = expected := by
  have h := flag (x := x) (b := K9Batch.bitOf expected) hs.symm
  cases he : OnBytes.isZeroE (K9Batch.eOf x) <;> cases expected <;>
    simp_all [K9Batch.bitOf]

structure Checked (e : OnBytes.E) (expected : Bool) where
  input : Ext (F P)
  source : K9Batch.eOf input = e
  spec : BranchSpec expected input

theorem Checked.exact {e : OnBytes.E} {expected : Bool} (r : Checked e expected) :
    OnBytes.isZeroE e = expected := by
  rw [← r.source]
  exact branch_word r.spec

theorem branch_length (expected : Bool) (x : Var Ext (F P)) :
    (branchC expected).localLength x = 8 := by
  simp [branchC, branchMain, circuit, main, K9WordRows.selectC, K9WordRows.selectMain,
    circuit_norm]

end FlashVerify.Lane.Batch.K9RunZero
