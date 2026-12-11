import FlashVerify.Lane.Head.MerkleGrid.Ensemble

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2W (3): a reader table whose rows come from the prover, and its ensemble

Card RC-2W (Head lane). `ens`'s reader table (`readerComp`) answers no demand: its rows come from
the consumer's chunk, and `ens` alone has an empty verifier, so an honest witness of it is empty.
To run the grid's witness generation end to end, this file gives the route-B reader (`treeBC`, the
same circuit) **rows from the prover**: `readerGen … R` is a preallocated table of `R` rows (a power
of two, at least the prover's minimum height), row `i` read from hint table `readerKey` row `i`
(every cell of `JIn`). Generation then runs as in a consumer: the reader rows' pulls of 1-slot
openings are answered by grid rows (`gridInput`, parents from the grid hint), whose vertex pulls are
answered by the vertex table, whose byte/XOR lookups and the reader's leaf-hash pulls by the chips.

A preallocated table needs exactly one multiplicity cell; the reader has no push, so the cell is
slot 0's first difference bit `dl[0][0]` (unconstrained but for being a bit: slot 0's order gate is
off), which stays 0 because no row answers demand (`rowOf` is past the height).

* `ensR … R` (a `SoundEnsemble`): chips, vertex table, grid table, `readerGen`. Same tables as `ens`
  except the reader's generation.
* **`ensR_opened`**: as `ens_opened`, every accepted reader row gives `SlotsOK ∧ TreeOpened` (real
  Merkle openings) or a `Blake2bCollision`.
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open Air.Flat
open Air.Flat.WitnessGeneration (Cell)
open FlashVerify.Contract
open FlashVerify.Narrow
open FlashVerify.Pilot
open FlashVerify.Lane.Head.RoundChannel (TIn SlotsOK TreeOpened baOf cfgF omsg)
open FlashVerify.Transcript.Call (wordsBA)

/-! ## The reader table, rows from the prover -/

/-- The reader rows' hint table. -/
def readerKey : String := "mgReader"

section Gen
variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)

/-- A reader row's width (every `JIn` cell). -/
abbrev readerW : ℕ := ProvableType.size (JIn sh.W s8 sh.a nb N)

/-- The column of the multiplicity cell: `dl[0][0]`, the first cell after `TIn`. -/
abbrev readerMult : ℕ := ProvableType.size (TIn sh.W s8 sh.a nb N)

/-- Reader row `i`'s cells: hint row `i`, but the multiplicity cell. -/
def readerInput (i : Witgen.U64Expr (F P)) : Witgen.M (F P) (JIn sh.W s8 sh.a nb N (Cell (F P))) :=
  pure (ProvableType.fromElements (Vector.ofFn fun c : Fin (readerW sh s8 nb N) =>
    if c.val = readerMult sh s8 nb N then .multiplicity
    else .witness (.hintGet readerKey (readerW sh s8 nb N) i c)))

/-- **The route-B reader with rows from the prover**: `R` rows (a power of two). -/
def readerGen (R : ℕ) : Component (F P) where
  circuit := treeBC sh s8 key nb N sw cv h4 h64 ha
  generation := .preallocated {
    channel := slotChannelOf sh.a 1 sh.a
    trigger := .push
    height := UInt64.ofNat R
    input i := readerInput sh s8 nb N i
    rowOf _ := .const (UInt64.ofNat R)
  }

theorem readerGen_circuit (R : ℕ) :
    (readerGen sh s8 key nb N sw cv h4 h64 ha R).circuit =
      (readerComp sh s8 key nb N sw cv h4 h64 ha).circuit := rfl

end Gen

/-! ## The ensemble -/

section EnsR
variable (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4) (cv : Vector UInt8 32)
  (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64) (ha : sh.a < 32)
  (hpa : 2 ^ sh.a < P) (R : ℕ) (balance : Balance (F P))

/-- **The harness ensemble**: chips, vertex table, grid table, and the reader with prover rows. -/
def ensR : SoundEnsemble (F P) unit balance :=
  ensG balance sh.a hpa
  |>.addTable (readerGen sh s8 key nb N sw cv h4 h64 ha R)
    (fun c hc => by
      show c ∈ (ensG balance sh.a hpa).finished
      rw [ensG_finished, ensV_finished, ChipBase.base_finished]
      rcases reader_guar sh s8 key nb N sw cv h4 h64 ha c hc with h | h | h | h | h | h <;>
        rw [h] <;> simp)
    (fun c hc => by
      rw [readerGen_circuit, reader_req] at hc; simp at hc)
    (by
      show _ ∉ (ensG balance sh.a hpa).tables.map _
      rw [ensG_tables, ensV_tables]
      simp [ChipBase.base, circuit_norm, ChipBase.gName, ChipBase.xName, ChipBase.fName,
        Slice.vertexComponent, Slice.row, bytes, byteXor, gridComp, gridCompT, rowC, readerGen,
        treeBC])

theorem ensR_tables : (ensR sh s8 key nb N sw cv h4 h64 ha hpa R balance).tables =
    [readerGen sh s8 key nb N sw cv h4 h64 ha R, gridComp sh.a hpa, Slice.vertexComponent,
      fComponent, xComponent, gComponent, byteXor.component, bytes.component] := rfl

/-- **Soundness of the harness ensemble** (as `ens_opened`): in every accepted witness, every
reader row gives `SlotsOK ∧ TreeOpened` for its joined opening, or a `Blake2bCollision`. -/
theorem ensR_opened {Blake2bCollision : Prop}
    (hB : ∀ c : ByteArray, VertexCollision c → Blake2bCollision) (hN : N < P) (han : sh.a ≤ nb)
    (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P) (hkey : key < P)
    (witness : EnsembleWitness (ensR sh s8 key nb N sw cv h4 h64 ha hpa R balance).ensemble)
    (hcon : witness.Constraints) (hfit : witness.InteractionsFit balance)
    (hbal : witness.Balanced balance)
    (table : Table (F P)) (ht : table ∈ witness.tables)
    (hcomp : table.component = readerGen sh s8 key nb N sw cv h4 h64 ha R)
    (row : Array (F P)) (hrow : row ∈ table.table) :
    Opened sh s8 key nb N sw cv Blake2bCollision
      ((readerGen sh s8 key nb N sw cv h4 h64 ha R).rowInput (table.environment row)) := by
  have hts := Ensemble.tableSoundness_of_soundChannels (balance := balance)
    ⟨_, (ensR sh s8 key nb N sw cv h4 h64 ha hpa R balance).finished_subset,
      (ensR sh s8 key nb N sw cv h4 h64 ha hpa R balance).soundChannels⟩
  have hasm : witness.Assumptions := by
    refine Ensemble.assumptions_of_assumptionsConsistency (Assumptions := fun _ _ => True)
      (fun _ _ _ comp hc _ _ => ?_) witness trivial
    have hc' : comp ∈ (ensR sh s8 key nb N sw cv h4 h64 ha hpa R balance).tables := hc
    rw [ensR_tables] at hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hspec := (hts witness hasm hcon hfit hbal).2 table ht row hrow
  rw [hcomp] at hspec
  exact treeB_sound hB hN han hnb hA hkey _ hspec

end EnsR

end FlashVerify.Lane.Head.MerkleGrid
