import FlashVerify.Lane.Layers.K5RunEnsemble
import Clean.Backends.Plonky3.Print
import Code.Field

/-!
# K5-C: the export of the K5 PSC-round chunk ensemble

`exportK5` writes the Rust AIR and witness program of `K5C.ensemble` at K5's "PSC round" entry
(`e5 = MaskedSum.entry "PSC round" 3 1 0`: three sent elements, one drawn; the declared entry of
`(.plain 4)` variables, `MaskedSum.entries`), over Goldilocks, at the LogUp balance, through CLean's
lowering and Plonky3 printer. Tables: `chain:k5:entry`, `chain:k5:step` (one row per round),
`chain:k5:exit` on the chain `chain:k5`; the "PSC round" round-fact row; the hash chips. The
prover's private input is two hint tables: `k5in` (one row, the chunk's first cut cells) and
`k5step` (`n + 1` rows; row `k` holds round `k`'s message words, nonce, next chain value and drawn
element; row 0 is unused). `withProverInput` only declares them, so `exported_soundness` is
`ensemble_soundness`. Driven by `slice-k5/k5_fixture.lean` (`lake env lean`). Same layout as
K4-C's `K4ChunkExport`.
-/

namespace FlashVerify.Lane.Layers.K5C.Export

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn)
open FlashVerify.Lane.Layers.K5C

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

abbrev bal : Balance (F FlashVerify.Draw.P) := Balance.logUp

/-- K5's "PSC round" entry: three sent elements (72 bytes), one element drawn. -/
abbrev e5 : Fmt.Entry := VerifiableInference.Desc.Part.MaskedSum.entry "PSC round" 3 1 0

theorem hE : e5.drawE = 1 := rfl

/-- The prover input's width: the cut cells, then `n + 1` rows of step hints. -/
abbrev proverW (n m : ℕ) : ℕ := cutW m + (n + 1) * shW e5

def hints (n m : ℕ) : List Air.Flat.HintTable := [⟨"k5in", cutW m, 0, 1⟩, ⟨"k5step", shW e5, cutW m, n + 1⟩]

variable (lab r0 Kb n m nP nO : ℕ) (hm : 0 < m) (hlab : lab < 2 ^ 48) (hr : r0 + n < P)
  (hn : n + 2 < P) (hmL : m < 2 ^ 32) (hK : 3 ≤ 4 * Kb)
  (stepPad : StepIn (K5Cut m) (SH e5) (F P)) (entryPad : EnIn (K5Cut m) (F P))
  (exitPad : ExIn (K5Cut m) unit (F P))

/-- **The exported ensemble**: the proved one, with the two hint tables declared. -/
def exported :=
  (ensemble lab r0 e5 Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL rfl rfl rfl hK
    (nP := nP) (nO := nO) bal).ensemble.withProverInput (fields (proverW n m)) (hints n m)

/-- **The exported ensemble is the proved one**: declaring the prover input changes neither tables,
channels nor verifier, and the ensemble does not depend on the balance, so `ensemble_soundness`
holds of what is printed, at every balance check. -/
theorem exported_soundness (balance : Balance (F FlashVerify.Draw.P)) :
    (exported lab r0 Kb n m nP nO hm hlab hr hn hmL hK stepPad entryPad exitPad).Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (R5 m).toR (cuts5 lab r0 e5 Kb n) (sb5 m)
        (fun _ _ => True) (fun _ _ => True) (0 : Fin 1)) := by
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab r0 e5 Kb n m hm hE hlab hr hn stepPad entryPad exitPad hmL
    rfl rfl rfl hK balance pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

/-- Cells from numbers (missing ones 0). -/
def cellsOf (T : TypeMap) [ProvableType T] (l : List ℕ) : T (F P) :=
  ProvableType.fromElements (Vector.ofFn fun j => ((l.getD j.val 0 : ℕ) : F P))

/-- **Write the Rust file.** `padStep`: the step padding row's input cells (`StepIn`: en 0, k, the
cut cells, the hint cells), which must be a valid round (its round fact is pulled like any other). -/
def exportK5 (padStep : List ℕ) (path : System.FilePath) : IO Unit := do
  if h : 0 < m ∧ lab < 2 ^ 48 ∧ r0 + n < P ∧ n + 2 < P ∧ m < 2 ^ 32 ∧ 3 ≤ 4 * Kb then
    let ens := exported lab r0 Kb n m nP nO h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
      (cellsOf (StepIn (K5Cut m) (SH e5)) padStep) (cellsOf (EnIn (K5Cut m)) [])
      (cellsOf (ExIn (K5Cut m) unit) [])
    match Backends.lower ens 4000000000 with
    | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
    | .error e => throw (IO.userError s!"lowering failed: {e}")
  else throw (IO.userError "a size condition fails (m > 0, lab < 2^48, r0 + n < P, n + 2 < P, m < 2^32, 3 ≤ 4 Kb)")

end FlashVerify.Lane.Layers.K5C.Export
