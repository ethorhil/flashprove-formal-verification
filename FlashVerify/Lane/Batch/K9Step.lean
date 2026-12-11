import FlashVerify.Lane.Batch.K9Seq

/-!
# K9-C: the context projection of the shut row

Upstream `K9.shut` has no numeric guards: it requires an open link, then overwrites these three
flags. The enclosing chunk's relation must supply the open link and preserve all other fields.
This small circuit is a component of chunk D; it is not a full `ChunkVm` step row yet.

The draw, addition guards, equation, asRow, addRowP and clear circuits remain unimplemented.
The whole-state shut row is developed separately in K9ShutStep.lean; this file retains the
smaller projection interface. See ../out/REPORT.md for the validation status.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9Step

open FlashVerify.Contract (P blockStep)
open VerifiableInference.Desc (Claim)
open VerifiableInference.Desc.First (S)

structure ShutCells (F : Type) where
  inLink : F
  walked : F
  done : F
deriving ProvableStruct

/-- A projection of the link context, not a whole-state relation. -/
def ShutRel (c : ShutCells (F P)) (L : OnBytes.Model.LinkCtx) : Prop :=
  c.inLink = K9Batch.bitOf L.check.inLink ∧ c.walked = K9Batch.bitOf L.list.walked ∧
    c.done = K9Batch.bitOf L.done

def shutPost : ShutCells (F P) := ⟨0, 1, 1⟩

def shutMain (_ : Var ShutCells (F P)) : Circuit (F P) (Var ShutCells (F P)) :=
  pure ⟨0, 1, 1⟩

instance shutElaborated : ElaboratedCircuit (F P) ShutCells ShutCells shutMain := by
  elaborate_circuit

theorem shut_soundness :
    GeneralFormalCircuit.Soundness (F P) shutMain (fun _ _ => True)
      (fun _ o _ => o = shutPost) := by
  circuit_proof_start [shutMain, shutPost]

theorem shut_completeness :
    GeneralFormalCircuit.Completeness (F P) shutMain (fun _ _ _ => True)
      (fun _ o _ => o = shutPost) := by
  circuit_proof_start [shutMain, shutPost]

/-- No witnesses and no constraints: all three assignments are constants. -/
def shutCircuit : GeneralFormalCircuit (F P) ShutCells ShutCells where
  main := shutMain
  elaborated := shutElaborated
  Spec _ o _ := o = shutPost
  ProverSpec _ o _ := o = shutPost
  soundness := shut_soundness
  completeness := shut_completeness

theorem shut_localLength (i : Var ShutCells (F P)) : shutCircuit.localLength i = 0 := by
  simp [shutCircuit, circuit_norm]

theorem shutPost_rel (L : OnBytes.Model.LinkCtx) (f : OnBytes.ReqFrame) :
    ShutRel shutPost (VerifiableInference.Desc.K9.closed L f) := by
  exact ⟨rfl, rfl, rfl⟩

/-- The row's output projection agrees with the actual shut block. Open-link presence is an
explicit enclosing-relation obligation, not an independently witnessed flag. -/
theorem shut_step (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    (s : S) (L : OnBytes.Model.LinkCtx) (hL : s.link? = some L)
    (o : ShutCells (F P)) (h : o = shutPost) :
    blockStep ft (VerifiableInference.Desc.K9.shut (Cl := Claim) p piece) s ([], []) =
        some (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) ∧
      ShutRel o (VerifiableInference.Desc.K9.closed L L.check.frame) := by
  refine ⟨K9Seq.shut_blockStep ft p piece s L hL, ?_⟩
  rw [h]
  exact shutPost_rel L L.check.frame

end FlashVerify.Lane.Batch.K9Step

