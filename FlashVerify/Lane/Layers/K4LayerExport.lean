import FlashVerify.Lane.Layers.K4LayerEnsemble
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K4-C (whole layer step): the export of the layer-step ensemble

`exportK4L` writes the Rust AIR and witness program of `K4L.ensemble` over Goldilocks at the LogUp
balance (CLean's lowering and Plonky3 printer). Tables: `chain:k4l:entry`, 21 step tables
`chain:k4l:step:<tag>`, `chain:k4l:exit` on the chain `chain:k4l`; 21 round-fact tables; the plan
table `k4l:plan`; the hash chips. Prover input: hint table `k4lin` (one row, the chunk's first cut
cells), then per shape `k4l:<tag>` (171 rows; row `k` holds round `k`'s message words, nonce, next
chain value and drawn cells where the plan puts that shape there; other rows unused).
`withProverInput` only declares them, so `exported_soundness` is `ensemble_soundness`.
-/

namespace FlashVerify.Lane.Layers.K4L.Export

open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Lane.Layers.K4L
open OnBytes.Desc.First.K4 (Rd)
open Air.Flat (HintTable)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

abbrev bal : Balance (F FlashVerify.Draw.P) := Balance.logUp

/-- The hint tables' widths and offsets: `k4lin`, then the shapes' tables (171 rows each). -/
def offs : ℕ → ℕ
  | 0 => 8
  | j + 1 => offs j + 171 * hW (Fin.ofNat mS j)

def hints : List HintTable :=
  ⟨"k4lin", 8, 0, 1⟩ :: (List.finRange mS).map fun s => ⟨"k4l:" ++ tagF s, hW s, offs s.val, 171⟩

/-- The prover input's width. -/
def proverW : ℕ := offs mS

variable (lab r0 nP nO : ℕ) (ds : List Rd) (hs : shapesFrom 49 0 ds = planF.map shapeF)
  (hlab : lab < 2 ^ 48) (hr : r0 + 171 < P) (hlen : ds.length = 170)

/-- **The exported ensemble**: the proved one, with the hint tables declared. -/
def exported :=
  (ensemble lab hlab r0 ds hs hr hlen nP nO bal).ensemble.withProverInput (fields proverW) hints

/-- **The exported ensemble is the proved one** (at every balance check). -/
theorem exported_soundness (balance : Balance (F FlashVerify.Draw.P)) :
    (exported lab r0 nP nO ds hs hlab hr hlen).Soundness balance (fun _ _ => True)
      (ChunkSpecR RL (cutsL lab r0 ds) sbL (fun _ _ => True) (fun _ _ => True) 0) := by
  rintro pi hs' _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact ensemble_soundness lab hlab r0 ds hs hr hlen nP nO balance pi hs' trivial
    ⟨hfit, { w with }, h1, h2, h3, h4⟩

/-- **Write the Rust file** for the table `ds` (with its shape facts). -/
def exportK4L (path : System.FilePath) : IO Unit := do
  match Backends.lower (exported lab r0 nP nO ds hs hlab hr hlen) 4000000000 with
  | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")

end FlashVerify.Lane.Layers.K4L.Export
