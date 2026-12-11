import FlashVerify.Pilot.K3Ensemble
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
The K3 export: `exportK3 lab path` writes the Rust AIR and witness program of the K3 chunk ensemble
(`Pilot.K3Ensemble.ensemble`: the K3 chunk row, the round-fact rows for "PSC epsilon", "PSC Y" and
"PSC values", `blake2b_f`, `blake2b_g`, `xor64`, `bytes`, `byte_xor`; the verifier pulls one chunk
fact) at `nP = nO = 1` over Goldilocks, through CLean's lowering and Plonky3 printer. The prover's
private input is the chunk row's 138 hint cells (hint table `k3chunk`, one row): the cut-in cells,
the three rounds' message words, nonces and next chain values, ε and β
(`K3Ensemble.chunkInputOf`). `withProverInput` only declares them; tables, channels and verifier
are the proved ensemble's. Not an exe: upstream's `OnBytes.Main` already declares `main`; run it
with `lake env lean tools/k3_export.lean`.
-/

open FlashVerify.Pilot.K3Ensemble

namespace FlashVerify.Pilot.ExportK3

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

def exportK3 (lab : ℕ) (path : System.FilePath) : IO Unit := do
  if hlab : lab < 2 ^ 48 then
    unless padOk lab do throw (IO.userError "the dummy tie (padding row) is refused at this label")
    let ens := (ensemble lab 1 1 hlab).withProverInput (fields 138) [⟨"k3chunk", 138, 0, 1⟩]
    match Backends.lower ens 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "lab ≥ 2^48")

/-- **The exported ensemble is the proved one**: declaring the prover input (`withProverInput`)
changes neither tables, channels nor verifier, so `ensemble_soundness` holds of what is printed. -/
theorem exported_soundness (lab : ℕ) (hlab : lab < 2 ^ 48) (balance : Balance (F FlashVerify.Draw.P)) :
    ((ensemble lab 1 1 hlab).withProverInput (fields 138) [⟨"k3chunk", 138, 0, 1⟩]).Soundness balance
      (fun _ _ => True) (Spec1 lab 1 1) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab 1 1 hlab balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

end FlashVerify.Pilot.ExportK3
