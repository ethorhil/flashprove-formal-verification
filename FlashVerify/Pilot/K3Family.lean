import FlashVerify.Pilot.K3Ensemble
import FlashVerify.Pilot.K3Chunk0

/-!
# Step 4.5 pilot: the K3 two-chunk family

Chunk 0 (`K3Chunk0.ensemble`, the empty start segment) and chunk 1 (`K3Ensemble.ensemble`, the
tie's three rounds) of `K3Chunk.cuts3` together meet `Ledger.ChunkSoundR` (`Start`/`Finish` left
open, `True`).
-/

namespace FlashVerify.Pilot.K3Family

open FlashVerify.Pilot

theorem chunkSoundR (lab nP nO : ℕ) (hlab : lab < 2 ^ 48) :
    Contract.Ledger.ChunkSoundR K3S.k3LogState.rel
      (fun i : Fin 2 => if i.val = 0 then K3Chunk0.ensemble lab nP nO
        else K3Ensemble.ensemble lab nP nO hlab) (K3Chunk.cuts3 lab) K3Chunk.sb3
      (fun _ _ => True) (fun _ _ => True) :=
  K3Ensemble.chunkSoundR lab nP nO hlab (K3Chunk0.ensemble lab nP nO)
    (fun b => K3Chunk0.ensemble_soundness lab nP nO b)

end FlashVerify.Pilot.K3Family
