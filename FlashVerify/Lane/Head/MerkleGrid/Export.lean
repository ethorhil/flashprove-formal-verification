import FlashVerify.Lane.Head.MerkleGrid.Harness
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2W (4): the grid harness export (depth 13, route-B reader)

`exportGrid N H R path` writes the Rust AIR and witness program of `ens13R N R` (`ensR` at depth 13:
`sh13`, 2 salt words, key 0, 13 drawn-position bits, `N` slots per read, `R` reader rows): tables
`mgReader` (`R` rows from the prover), `mgRow` (the grid, one slot per row), `vertex`, the hash chips;
over Goldilocks at the LogUp balance, through CLean's lowering and Plonky3 printer. The prover's
private input is three hint tables: `hintN 13 1 13` (1 cell: the grid hint row count),
`hintRow 13 1 13` (`H` rows of `rowW 13 = 417` cells: key, 13 parents), `readerKey` (`R` rows, every
reader cell). `withProverInput` only declares them; tables, channels and verifier are the proved
ensemble's (`exported_opened`). Driven by `tools/rc2_fixture.lean`.
-/

namespace FlashVerify.Lane.Head.MerkleGrid.Export

open Air.Flat
open FlashVerify.Contract
open FlashVerify.Lane.Head.MerkleGrid
open FlashVerify.Lane.Head.RoundChannel (SlotsOK TreeOpened)

instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

/-- The balance of the export: LogUp (what the Plonky3 backend checks). -/
abbrev bal : Balance (F P) := Balance.logUp

/-- The fixture's start words (the reader's leaf-hash start). -/
def sw0 : Vector UInt64 4 := #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1]

/-- The fixture's configuration digest bytes. -/
def cv0 : Vector UInt8 32 := Vector.ofFn fun i => UInt8.ofNat (37 * i.val + 11)

/-- **The harness ensemble at depth 13**: `N` slots per read, `R` reader rows. -/
def ens13R (N R : ℕ) [NeZero N] (balance : Balance (F P)) : SoundEnsemble (F P) unit balance :=
  ensR sh13 2 0 13 N sw0 cv0 (by decide) (by decide) (by decide) pow13 R balance

/-- The ensemble's tables, channels and verifier do not depend on the balance. -/
theorem ensemble_balance (N R : ℕ) [NeZero N] (b b' : Balance (F P)) :
    (ens13R N R b).ensemble = (ens13R N R b').ensemble := rfl

/-- The prover's input cells: the row count, `H` grid hint rows, `R` reader rows. -/
def proverSize (N H R : ℕ) : ℕ := 1 + H * rowW 13 + R * readerW sh13 2 13 N

/-- The hint tables, as views of the prover's input. -/
def hints (N H R : ℕ) : List HintTable :=
  [⟨hintN 13 1 13, 1, 0, 1⟩, ⟨hintRow 13 1 13, rowW 13, 1, H⟩,
    ⟨readerKey, readerW sh13 2 13 N, 1 + H * rowW 13, R⟩]

/-- **The exported ensemble**: the proved one, with the hint tables declared. -/
def exported (N H R : ℕ) [NeZero N] :=
  (ens13R N R bal).ensemble.withProverInput (fields (proverSize N H R)) (hints N H R)

def exportGrid (N H R : ℕ) [NeZero N] (path : System.FilePath) : IO Unit := do
  match Backends.lower (exported N H R) 4000000000 with
  | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
  | .error e => throw (IO.userError s!"lowering failed: {e}")

/-- **The exported ensemble is the proved one** (`ensR_opened`): declaring the prover input changes
neither tables, channels nor verifier, and the ensemble does not depend on the balance. In every
witness it accepts, every reader row opens its tree (`SlotsOK ∧ TreeOpened`, real Merkle openings
backed by the grid rows' hashes) or there is a `Blake2bCollision`. -/
theorem exported_opened {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision) (N H R : ℕ) [NeZero N]
    (hN : N < P) (balance : Balance (F P)) (witness : EnsembleWitness (exported N H R))
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance) (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerGen sh13 2 0 13 N sw0 cv0 (by decide) (by decide) (by decide) R)
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh13 2 0 13 N sw0 cv0 Blake2bCollision
      ((readerGen sh13 2 0 13 N sw0 cv0 (by decide) (by decide) (by decide) R).rowInput
        (table.environment row)) :=
  ensR_opened sh13 2 0 13 N sw0 cv0 _ _ _ pow13 R balance hB hN le_rfl pow13
    (by rw [RoundChannel.P_eq]; simp only [sh13]; norm_num) (by rw [RoundChannel.P_eq]; norm_num)
    { witness with } hcon hfit hbal table ht hcomp row hrow

end FlashVerify.Lane.Head.MerkleGrid.Export
