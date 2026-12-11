import FlashVerify.Lane.Batch.K9DrawChecks

/-! The batching draw with both upstream tests computed by check rows. The two flag fields of
the supplied draw view are overwritten with the check outputs. The source ties, which must come
from the enclosing state layout, bind the moment counts and every flattened ledger word.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9CheckedDraw

open FlashVerify.Contract (P)
open FlashVerify.E3 (Ext)
open K9DrawChecks

structure Input (n : ℕ) (F : Type) where
  draw : K9Batch.DrawIn F
  moments : MomentCells F
  ledger : Vector (Ext F) n
deriving ProvableStruct

def checked (i : K9Batch.DrawIn (F P)) : K9Batch.DrawIn (F P) :=
  ⟨{ i.st with momentsOk := 1, ledgerEmpty := 1 }, i.chi⟩

def Spec {n : ℕ} (rows : ℕ) (i : Input n (F P)) (o : K9Batch.DrawCells (F P)) : Prop :=
  i.moments.actual = i.moments.expected ∧ (∀ j : Fin n, ZeroSpec i.ledger[j]) ∧
    K9Batch.Spec rows (checked i.draw) o

def Pre {n : ℕ} (i : Input n (F P)) : Prop :=
  i.moments.actual = i.moments.expected ∧ (∀ j : Fin n, ZeroSpec i.ledger[j]) ∧
    K9Batch.Guards (checked i.draw).st

def main (rows n : ℕ) (i : Var (Input n) (F P)) :
    Circuit (F P) (Var K9Batch.DrawCells (F P)) := do
  let m ← momentC i.moments
  let e ← ledgerC n i.ledger
  K9Batch.circuit rows ⟨{ i.draw.st with momentsOk := m, ledgerEmpty := e }, i.draw.chi⟩

instance elaborated (rows n : ℕ) :
    ElaboratedCircuit (F P) (Input n) K9Batch.DrawCells (main rows n) := by
  elaborate_circuit

theorem soundness (rows n : ℕ) :
    GeneralFormalCircuit.Soundness (Input := Input n) (Output := K9Batch.DrawCells)
      (F P) (main rows n) (fun _ _ => True) (fun i o _ => Spec rows i o) := by
  circuit_proof_start [main, momentC, ledgerC, K9Batch.circuit, Spec, LedgerSpec, checked]
  exact ⟨h_holds.1, h_holds.2.1, h_holds.2.2⟩

theorem completeness (rows n : ℕ) :
    GeneralFormalCircuit.Completeness (Input := Input n) (Output := K9Batch.DrawCells)
      (F P) (main rows n) (fun i _ _ => Pre i) (fun i o _ => Spec rows i o) := by
  circuit_proof_start [main, momentC, ledgerC, K9Batch.circuit, Spec, Pre, LedgerSpec, checked]
  obtain ⟨hm, he, hd⟩ := h_assumptions
  exact ⟨⟨hm, he, hd⟩, hm, he, hd, rfl⟩

def circuit (rows n : ℕ) : GeneralFormalCircuit (F P) (Input n) K9Batch.DrawCells where
  main := main rows n
  elaborated := elaborated rows n
  Spec i o _ := Spec rows i o
  ProverAssumptions i _ _ := Pre i
  ProverSpec i o _ := Spec rows i o
  soundness := soundness rows n
  completeness := completeness rows n

theorem rel_checked {n : ℕ} {i : Input n (F P)} {s : K9Batch.Part}
    (hr : K9Batch.Rel i.draw.st s) (hm : MomentTie i.moments s.L) (he : LedgerTie i.ledger s.F)
    {rows : ℕ} {o : K9Batch.DrawCells (F P)} (hs : Spec rows i o) :
    K9Batch.Rel (checked i.draw).st s := by
  have hmf := moment_flag hm ⟨hs.1, rfl⟩
  have hef := ledger_flag he ⟨hs.2.1, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11, h12, -, h14⟩ := hr
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hmf, h9, h10, h11, h12, hef, h14⟩

/-- Checked moments and zero ledger, tied to the actual part, supply the full upstream draw
decision. No draw-guard success is a soundness assumption. -/
theorem draw_sound {T Cl : Type} (X : VerifiableInference.Desc.K9.Lens T)
    (p : VerifiableInference.Desc.K9.Where) (hp : p.rows + 1 < P) (ft : ℕ)
    {t : T} {s : K9Batch.Part} (ht : X.get? t = some s)
    {n : ℕ} {i : Input n (F P)} {o : K9Batch.DrawCells (F P)}
    (hr : K9Batch.Rel i.draw.st s) (hm : MomentTie i.moments s.L) (he : LedgerTie i.ledger s.F)
    (hs : Spec p.rows i o) :
    FlashVerify.Contract.blockStep ft (VerifiableInference.Desc.K9.drawAlone (Cl := Cl) X p)
      t ([K9Batch.viewOf i.draw.chi], []) =
      some (X.set t (K9Batch.drawPart p.rows (K9Batch.eOf i.draw.chi) s)) ∧
      K9Batch.Rel o (K9Batch.drawPart p.rows (K9Batch.eOf i.draw.chi) s) := by
  exact K9Batch.draw_step (i := checked i.draw) X p hp ft ht (rel_checked hr hm he hs) hs.2.2

theorem localLength (rows n : ℕ) (i : Var (Input n) (F P)) :
    (circuit rows n).localLength i = 1 := by
  simp [circuit, main, momentC, ledgerC, K9Batch.circuit, circuit_norm]

end FlashVerify.Lane.Batch.K9CheckedDraw
