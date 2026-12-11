import FlashVerify.Lane.Batch.K9Batch
import FlashVerify.Lane.Batch.K9Sums

/-! Construction of K9's two successful draw flags. The moments row compares the actual two
counts. The empty-ledger row checks every entry, slot coefficient and constant in the exact
flattening `ledgerWords`; it does not accept a supplied empty-ledger success bit. `MomentTie`
and `LedgerTie` are source-binding obligations of the enclosing core layout, named here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9DrawChecks

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext)
open OnBytes.Model

structure MomentCells (F : Type) where
  actual : F
  expected : F
deriving ProvableStruct

def momentMain (x : Var MomentCells (F P)) : Circuit (F P) (Expression (F P)) := do
  x.actual === x.expected
  return 1

instance momentElaborated : ElaboratedCircuit (F P) MomentCells field momentMain := by
  elaborate_circuit

theorem moment_soundness : GeneralFormalCircuit.Soundness (Input := MomentCells) (Output := field)
    (F P) momentMain (fun _ _ => True) (fun x o _ => x.actual = x.expected ∧ o = 1) := by
  circuit_proof_start [momentMain]
  exact h_holds

theorem moment_completeness : GeneralFormalCircuit.Completeness (Input := MomentCells) (Output := field)
    (F P) momentMain (fun x _ _ => x.actual = x.expected)
    (fun x o _ => x.actual = x.expected ∧ o = 1) := by
  circuit_proof_start [momentMain]
  exact h_assumptions

def momentC : GeneralFormalCircuit (F P) MomentCells field where
  main := momentMain
  elaborated := momentElaborated
  Spec x o _ := x.actual = x.expected ∧ o = 1
  ProverAssumptions x _ _ := x.actual = x.expected
  ProverSpec x o _ := x.actual = x.expected ∧ o = 1
  soundness := moment_soundness
  completeness := moment_completeness

def MomentTie (x : MomentCells (F P)) (L : LinkCtx) : Prop :=
  x.actual.val = L.moments ∧ x.expected.val = L.check.momentsOf L.link

theorem moment_flag {x : MomentCells (F P)} {o : F P} {L : LinkCtx}
    (ht : MomentTie x L) (hs : x.actual = x.expected ∧ o = 1) :
    o = K9Batch.bitOf (K9Batch.momentsOk L) := by
  have he : L.moments = L.check.momentsOf L.link :=
    ht.1.symm.trans ((congrArg ZMod.val hs.1).trans ht.2)
  simp [K9Batch.momentsOk, he, K9Batch.bitOf, hs.2]

def ledgerWords (f : Fork) : List OnBytes.E :=
  f.trees.toList.flatMap (fun X => X.rows.toList.flatMap fun r => r.L.toList) ++
    f.LS.toList ++ [f.c0]

theorem ledgerWords_empty_iff (f : Fork) :
    (∀ e ∈ ledgerWords f, OnBytes.isZeroE e = true) ↔
      VerifiableInference.Desc.K9.ledgerEmpty f = true := by
  simp only [ledgerWords, List.mem_append, List.mem_flatMap, List.mem_singleton,
    forall_eq, forall_exists_index, or_imp, forall_and, Array.mem_toList_iff,
    VerifiableInference.Desc.K9.ledgerEmpty, Bool.and_eq_true, Array.all_eq_true']
  constructor
  · rintro ⟨⟨ht, hs⟩, hc⟩
    refine ⟨⟨?_, hs⟩, hc⟩
    intro X hX r hr e he
    exact ht e X ⟨hX, r, hr, he⟩
  · rintro ⟨⟨ht, hs⟩, hc⟩
    refine ⟨⟨?_, hs⟩, hc⟩
    intro e X h
    obtain ⟨hX, r, hr, he⟩ := h
    exact ht X hX r hr e he

def zeroMain (x : Var Ext (F P)) : Circuit (F P) Unit := do
  x.c0 === 0
  x.c1 === 0
  x.c2 === 0

def ZeroSpec (x : Ext (F P)) : Prop := x.c0 = 0 ∧ x.c1 = 0 ∧ x.c2 = 0

def ledgerMain (n : ℕ) (x : Var (ProvableVector Ext n) (F P)) :
    Circuit (F P) (Expression (F P)) := do
  Circuit.forEach x zeroMain
  return 1

instance ledgerElaborated (n : ℕ) :
    ElaboratedCircuit (F P) (ProvableVector Ext n) field (ledgerMain n) := by
  elaborate_circuit

def LedgerSpec {n : ℕ} (x : Vector (Ext (F P)) n) (o : F P) : Prop :=
  (∀ j : Fin n, ZeroSpec x[j]) ∧ o = 1

theorem ledger_soundness (n : ℕ) :
    GeneralFormalCircuit.Soundness (Input := ProvableVector Ext n) (Output := field)
      (F P) (ledgerMain n) (fun _ _ => True) (fun x o _ => LedgerSpec x o) := by
  circuit_proof_start [ledgerMain, zeroMain, LedgerSpec, ZeroSpec]
  intro j
  have hj : ProvableStruct.eval env input_var[j.val] = input[j.val] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
    exact congrArg (fun v : Vector (Ext (F P)) n => v[j.val]) h_input
  rw [← hj]
  exact h_holds j

theorem ledger_completeness (n : ℕ) :
    GeneralFormalCircuit.Completeness (Input := ProvableVector Ext n) (Output := field)
      (F P) (ledgerMain n) (fun x _ _ => ∀ j : Fin n, ZeroSpec x[j])
      (fun x o _ => LedgerSpec x o) := by
  circuit_proof_start [ledgerMain, zeroMain, LedgerSpec, ZeroSpec]
  refine ⟨?_, h_assumptions⟩
  intro j
  have hj : ProvableStruct.eval env.toEnvironment input_var[j.val] = input[j.val] := by
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector]
    exact congrArg (fun v : Vector (Ext (F P)) n => v[j.val]) h_input
  rw [hj]
  exact h_assumptions j

def ledgerC (n : ℕ) : GeneralFormalCircuit (F P) (ProvableVector Ext n) field where
  main := ledgerMain n
  elaborated := ledgerElaborated n
  Spec x o _ := LedgerSpec x o
  ProverAssumptions x _ _ := ∀ j : Fin n, ZeroSpec x[j]
  ProverSpec x o _ := LedgerSpec x o
  soundness := ledger_soundness n
  completeness := ledger_completeness n

/-- Exact word equality (not only equality after reduction modulo P) rules out a noncanonical
word P posing as zero. The reader/source binding must establish this equality. -/
def LedgerTie {n : ℕ} (x : Vector (Ext (F P)) n) (f : Fork) : Prop :=
  x.toList.map K9Batch.eOf = ledgerWords f

theorem zero_word {x : Ext (F P)} (h : ZeroSpec x) :
    OnBytes.isZeroE (K9Batch.eOf x) = true := by
  rcases x with ⟨a, b, c⟩
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem ledger_flag {n : ℕ} {x : Vector (Ext (F P)) n} {o : F P} {f : Fork}
    (ht : LedgerTie x f) (hs : LedgerSpec x o) :
    o = K9Batch.bitOf (VerifiableInference.Desc.K9.ledgerEmpty f) := by
  have he : VerifiableInference.Desc.K9.ledgerEmpty f = true := by
    apply (ledgerWords_empty_iff f).1
    intro e he
    rw [← ht] at he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
    exact zero_word (hs.1 ⟨j, by simpa using hj⟩)
  simp [he, K9Batch.bitOf, hs.2]

theorem moment_length (x : Var MomentCells (F P)) : momentC.localLength x = 0 := by
  simp [momentC, momentMain, circuit_norm]

theorem ledger_length (n : ℕ) (x : Var (ProvableVector Ext n) (F P)) :
    (ledgerC n).localLength x = 0 := by
  simp [ledgerC, ledgerMain, zeroMain, circuit_norm]

end FlashVerify.Lane.Batch.K9DrawChecks
