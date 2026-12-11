import FlashVerify.Lane.Batch.K13Chunk
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
# Export transport for the conditional K13 VM assembly

This exports a supplied sound VM ensemble after declaring its private hint
layout. It does not construct the missing K13 pair-row or side tables. The
soundness statement is conditional on the same ensemble/verifier and component
assumptions as `K13Chunk.chunkSoundR`; declaring hint tables changes none of
those circuits. No concrete proof/key export is claimed by this adapter.
-/

set_option autoImplicit false

namespace FlashVerify.Lane.Batch.K13Export

open FlashVerify.Contract FlashVerify.Pilot.ChunkVm
open Air.Flat

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

variable {nP nO : Nat}

def exported (ens : Ensemble (F P) (ChunkPub nP nO))
    (Input : TypeMap) [ProvableType Input] (hints : List HintTable) :
    Ensemble (F P) (ChunkPub nP nO) := ens.withProverInput Input hints

def exportX (ens : Ensemble (F P) (ChunkPub nP nO))
    (Input : TypeMap) [ProvableType Input] (hints : List HintTable)
    (path : System.FilePath) : IO Unit := do
  match Backends.lower (exported ens Input hints) 4000000000 with
  | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"K13 lowering failed: {e}")

theorem exported_soundness {Q : SeqSpec} {R : StateRelR Q.σ} {N L : Nat}
    {cuts : Cuts Q N} {sb : StateBytes R.Cells L}
    {Start Finish : PubIn nP nO (F P) → R.Cells (F P) → Prop} {i : Fin N}
    {C : TypeMap} [ProvableType C] {RC : C (F P) → Q.σ → Prop} {w n : Nat} {name : String}
    (K : Kind nP nO R cuts sb Start Finish i C RC w n name)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data)
    (Input : TypeMap) [ProvableType Input] (hints : List HintTable) :
    (exported ens.ensemble Input hints).Soundness balance (fun _ _ => True)
      (ChunkSpecR R cuts sb Start Finish i) := by
  rintro pi hs _ ⟨hfit, witness, h₁, h₂, h₃, h₄⟩
  exact K13Chunk.chunkSoundR K ens hv hA pi hs trivial
    ⟨hfit, { witness with }, h₁, h₂, h₃, h₄⟩

end FlashVerify.Lane.Batch.K13Export

