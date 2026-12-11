import FlashVerify.Pilot.K7Ensemble
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
The K7 export: `exportK7 lab r nP nO path` writes the Rust AIR and witness program of the K7 chunk ensemble
(`Pilot.K7Ensemble.ensemble`: the K7 chunk row, the `REPLY` round-fact row, `blake2b_f`,
`blake2b_g`, `xor64`, `bytes`, `byte_xor`; the verifier pulls one chunk fact) at `V = 202048`
(`nb = 18`) over Goldilocks, through CLean's lowering and Plonky3 printer. The prover's private
input is the chunk row's 29 hint cells (hint table `k7chunk`, one row): the entry cells, the
chain value, the round's message words and nonce, the next chain value
(`K7Ensemble.chunkInputOf`). `withProverInput` only declares them; tables, channels and verifier
are the proved ensemble's. Not an exe: upstream's `OnBytes.Main` (imported through the K7 step)
already declares `main`; run it with `lake env lean` on a file that `#eval`s `exportK7` (e.g.
`tools/k7_fixture.lean`, which also writes the fixture).
-/

open FlashVerify.Pilot.K7Ensemble

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

theorem hp18 : 2 ^ (18 + 1) < FlashVerify.Draw.P := by rw [FlashVerify.Draw.P_eq]; norm_num

def exportK7 (lab r nP nO : ℕ) (path : System.FilePath) : IO Unit := do
  if hlab : lab < 2 ^ 48 then
    if hr : r < 2 ^ 48 then
      let ens := (ensemble lab r 18 202048 nP nO (by norm_num) (by norm_num) hp18 hlab hr).withProverInput
        (fields 29) [⟨"k7chunk", 29, 0, 1⟩]
      match Backends.lower ens 4000000000 with
      | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
      | .error e => throw (IO.userError s!"lowering failed: {e}")
    else throw (IO.userError "r ≥ 2^48")
  else throw (IO.userError "lab ≥ 2^48")

/-- **The exported ensemble is the proved one**: declaring the prover input (`withProverInput`)
changes neither tables, channels nor verifier, so `ensemble_soundness` holds of what is printed. -/
theorem exported_soundness (lab r nP nO : ℕ) (hlab : lab < 2 ^ 48) (hr : r < 2 ^ 48)
    (balance : Balance (F FlashVerify.Draw.P)) :
    ((ensemble lab r 18 202048 nP nO (by norm_num) (by norm_num) hp18 hlab hr).withProverInput
      (fields 29) [⟨"k7chunk", 29, 0, 1⟩]).Soundness balance (fun _ _ => True)
      (fun input => FlashVerify.Contract.ChunkSpecR FlashVerify.Pilot.K7Chunk.R7.toR
        (FlashVerify.Pilot.K7Chunk.cuts7 lab r 202048) FlashVerify.Pilot.K7Chunk.sb7
        (fun _ _ => True) (fun _ _ => True) 0 input) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab r 18 202048 nP nO _ _ hp18 hlab hr balance pi hs trivial
    ⟨hfit, { w with }, h1, h2, h3, h4⟩
