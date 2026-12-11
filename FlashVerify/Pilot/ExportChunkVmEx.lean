import FlashVerify.Pilot.ChunkVmEx
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
The G2 worked-example export: `exportCnt n nP nO path` writes the Rust AIR and witness program of
the counter chunk ensemble (`Pilot.ChunkVmEx.ensemble`: the chunk's VM tables `cnt:entry`,
`cnt:step` (one row per step), `cnt:exit` on the chain channel `cnt`, then the hash chips
`blake2b_f`, `xor64`, `blake2b_g`, `byte_xor`, `bytes`; the verifier pushes the begin message at
`digIn` and pulls the end message at `digOut`) over Goldilocks, through CLean's lowering and
Plonky3 printer, at the LogUp balance (`Balance.logUp`, what the Plonky3 backend checks). The
prover's private input is the entry row's 2 hint cells (hint table `cnt`, one row: the chunk's
first cut cells `(v, z)`). `withProverInput` only declares them; tables, channels and verifier are
the proved ensemble's. Not an exe (upstream's `OnBytes.Main` declares `main`); run it with
`lake env lean tools/cnt_fixture.lean`, which also writes the fixture.
-/

namespace FlashVerify.Pilot.ExportChunkVmEx

open FlashVerify.Pilot.ChunkVmEx

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

/-- The balance of the export: LogUp. -/
abbrev bal : Balance (F FlashVerify.Draw.P) := Balance.logUp

/-- **The exported ensemble**: the proved one, with the entry row's two hint cells declared. -/
def exported (n nP nO : ℕ) (hn : n + 2 < FlashVerify.Draw.P) :=
  (ensemble n nP nO hn bal).ensemble.withProverInput (fields 2) [⟨"cnt", 2, 0, 1⟩]

def exportCnt (n nP nO : ℕ) (path : System.FilePath) : IO Unit := do
  if hn : n + 2 < FlashVerify.Draw.P then
    match Backends.lower (exported n nP nO hn) 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "n + 2 ≥ P")

/-- The ensemble's tables, channels and verifier do not depend on the balance. -/
theorem ensemble_balance (n nP nO : ℕ) (hn : n + 2 < FlashVerify.Draw.P)
    (b b' : Balance (F FlashVerify.Draw.P)) :
    (ensemble n nP nO hn b).ensemble = (ensemble n nP nO hn b').ensemble := rfl

/-- **The exported ensemble is the proved one**: declaring the prover input (`withProverInput`)
changes neither tables, channels nor verifier, and the ensemble does not depend on the balance, so
`ensemble_soundness` holds of what is printed, at every balance check. -/
theorem exported_soundness (n nP nO : ℕ) (hn : n + 2 < FlashVerify.Draw.P)
    (balance : Balance (F FlashVerify.Draw.P)) :
    (exported n nP nO hn).Soundness balance (fun _ _ => True)
      (FlashVerify.Contract.ChunkSpecR (FlashVerify.Pilot.ChunkVmEx.R n)
        (FlashVerify.Pilot.ChunkVmEx.cuts n) FlashVerify.Pilot.ChunkVmEx.sb
        (fun _ _ => True) (fun _ _ => True) 0) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness n nP nO hn balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

end FlashVerify.Pilot.ExportChunkVmEx
