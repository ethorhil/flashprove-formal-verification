import FlashVerify.Lane.Layers.K4ChunkEnsemble
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
# K4-C: the export of the K4 PSC-round chunk ensemble

`exportK4` writes the Rust AIR and witness program of `K4C.ensemble` at the "PSC round" entry
(`RoundFactD.K3.ePSC`), equality weights (`atPt = true`), over Goldilocks, at the LogUp balance,
through CLean's lowering and Plonky3 printer. Tables: `chain:k4:entry`, `chain:k4:step` (one row
per round), `chain:k4:exit` on the chain `chain:k4`; the "PSC round" round-fact row; the hash chips.
The prover's private input is two hint tables: `k4in` (one row, the chunk's first cut cells) and
`k4step` (`n + 1` rows; row `k` holds round `k`'s message words, nonce, next chain value and drawn
element; row 0 is unused). `withProverInput` only declares them, so `exported_soundness` is
`ensemble_soundness`. Driven by `slice-k4/k4_fixture.lean` (`lake env lean`).
-/

namespace FlashVerify.Lane.Layers.K4C.Export

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn)
open FlashVerify.Lane.Layers.K4C
open Air.Flat (HintTable)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

abbrev bal : Balance (F FlashVerify.Draw.P) := Balance.logUp

abbrev ePSC : Fmt.Entry := RoundFactD.K3.ePSC

theorem hE : ePSC.drawE = 1 := rfl

/-- The prover input's width: the cut cells, then `n + 1` rows of step hints. -/
abbrev proverW (n m : ℕ) : ℕ := cutW m + (n + 1) * shW ePSC

def hints (n m : ℕ) : List HintTable := [⟨"k4in", cutW m, 0, 1⟩, ⟨"k4step", shW ePSC, cutW m, n + 1⟩]

variable (lab r0 Kb n m nP nO : ℕ) (hm : 0 < m) (hlab : lab < 2 ^ 48) (hr : r0 + n < P)
  (hn : n + 2 < P) (hmL : m < 2 ^ 32) (hK : 3 ≤ 4 * Kb)
  (stepPad : StepIn (K4Cut m) (SH ePSC) (F P)) (entryPad : EnIn (K4Cut m) (F P))
  (exitPad : ExIn (K4Cut m) unit (F P))

/-- **The exported ensemble**: the proved one, with the two hint tables declared. -/
def exported :=
  (ensemble lab r0 ePSC Kb true n m hm hE hlab hr hn stepPad entryPad exitPad hmL rfl rfl rfl hK
    (nP := nP) (nO := nO) bal).ensemble.withProverInput (fields (proverW n m)) (hints n m)

/-- **The exported ensemble is the proved one**: declaring the prover input changes neither tables,
channels nor verifier, and the ensemble does not depend on the balance, so `ensemble_soundness`
holds of what is printed, at every balance check. -/
theorem exported_soundness (balance : Balance (F FlashVerify.Draw.P)) :
    (exported lab r0 Kb n m nP nO hm hlab hr hn hmL hK stepPad entryPad exitPad).Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (R4 m).toR (cuts4 lab r0 ePSC Kb true n) (sb4 m)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab r0 ePSC Kb true n m hm hE hlab hr hn stepPad entryPad exitPad hmL
    rfl rfl rfl hK balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

/-- Cells from numbers (missing ones 0). -/
def cellsOf (T : TypeMap) [ProvableType T] (l : List ℕ) : T (F P) :=
  ProvableType.fromElements (Vector.ofFn fun j => ((l.getD j.val 0 : ℕ) : F P))

/-- **Write the Rust file.** `padStep`: the step padding row's input cells (`StepIn`: en 0, k, the
cut cells, the hint cells), which must be a valid round (its round fact is pulled like any other). -/
def exportK4 (padStep : List ℕ) (path : System.FilePath) : IO Unit := do
  if h : 0 < m ∧ lab < 2 ^ 48 ∧ r0 + n < P ∧ n + 2 < P ∧ m < 2 ^ 32 ∧ 3 ≤ 4 * Kb then
    let ens := exported lab r0 Kb n m nP nO h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      (cellsOf (StepIn (K4Cut m) (SH ePSC)) padStep) (cellsOf (EnIn (K4Cut m)) [])
      (cellsOf (ExIn (K4Cut m) unit) [])
    match Backends.lower ens 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "a size condition fails (m > 0, lab < 2^48, r0 + n < P, n + 2 < P, m < 2^32, 3 ≤ 4 Kb)")

end FlashVerify.Lane.Layers.K4C.Export
