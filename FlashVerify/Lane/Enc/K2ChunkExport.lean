import FlashVerify.Lane.Enc.K2Chunk
import FlashVerify.Lane.Enc.K2RecordSplit
import Clean.Backends.Plonky3.Print
import Code.Field

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-C export: chunk A's position chunks (`proof:c1:l1:p1`)

`exportK2 n prv path` writes the Rust AIR and witness program of `K2Chunk.Unbound.ensemble` (the hash chips
and the kind's entry/step/exit tables on `k2a`) at `Lc = 319` cells per position and `T = 3` forest
roots, for a chunk of `n` positions, over Goldilocks. **The leaf gadget is `LeafG.none`** (no forest
pull: RC-2's grid witness generation is not built), so the printed step row checks the cut stage, the log
bytes, the column log (`gl`), the roots handle `Gr(R) = frH` (`gr 3`) and copies the record handle
and `frH`; it does not check that the logged columns open under `R`.

The prover's private input is two hint tables: `k2a_in` (one row of 97 cells: the chunk's first cut)
and `k2a` (`n + 1` rows of `Lc + 32 T = 415` cells: row `k` is position `k`'s cells and the roots;
row 0 is never read, the step counter starts at 1). `tools/k2_fixture.lean` writes them.

* `printed`: the ensemble with its prover input, for any record forms and any `Place`.
* **`exported_soundness`**: the printed ensemble is `K2Chunk.Unbound.chunkSoundR`'s.
* **`exported_capCuts`**: for every position chunk `i` (`1 ≤ i ≤ c`) of the cap schedule `capCuts`,
  the printed ensemble at that chunk's length is sound to `ChunkSpecR` for chunk `i`.

The rounds chunk (`i = 0`) and the close chunk (`i = c + 1`) are not in this export (see
docs/lane-notes/K2-C.md, "K2-C export").
-/

namespace FlashVerify.Lane.Enc.K2Chunk.Export

open VerifiableInference.Desc
open FlashVerify.Contract
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkStep
open VerifiableInference.Desc.First.K2 (codeSwitchKind)

instance : Fact (Code.pGold > 2^16 + 2^8) := ⟨by rw [Code.pGold_eq]; norm_num⟩
instance : Fact (Code.pGold > 2^32) := ⟨by rw [Code.pGold_eq]; norm_num⟩

/-- Cells per position at the stored instance (three groups: widths 124, 3, 31). -/
abbrev LcK : ℕ := 319
/-- Opened trees (forest roots) at the stored instance. -/
abbrev TK : ℕ := 3

instance : NeZero TK := ⟨by decide⟩
theorem hTK : TK < 2 ^ 50 := by decide
theorem hLcK : LcK < 2 ^ 32 := by decide

/-- Width of a row of the hint table `k2a`. -/
abbrev hintW : ℕ := LcK + 32 * TK

section Printed

variable {S Cl : Type} {ft : ℕ} {b : Block S Cl} {lay : List Slot} {m : ℕ}
  (encS' : S → ByteArray) (encO' : S × List Fmt.RoundView → ByteArray) (fr' : S → ByteArray)
  (hS' : Binds stateHashI encS') (hO' : Binds stateHashI encO')
  {nP nO N : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
  (cuts : Cuts (seq ft b lay m) N) (i : Fin N) (n : ℕ) (pl : Place cuts m n i)
  (sPad : StepIn Cut (SH LcK TK unit) (F P))

/-- The printed ensemble (any balance; the tables do not depend on it). -/
def printed (bal : Balance (F P)) :=
  (Unbound.ensemble LcK TK hTK hLcK encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal).withProverInput
    (fields (97 + (n + 1) * hintW)) [⟨"k2a_in", 97, 0, 1⟩, ⟨"k2a", hintW, 97, n + 1⟩]

theorem ensemble_indep (bal bal' : Balance (F P)) :
    (Unbound.ensemble LcK TK hTK hLcK encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal).ensemble =
      (Unbound.ensemble LcK TK hTK hLcK encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal').ensemble := rfl

/-- The legacy printed ensemble is sound at `LeafG.none` (`Unbound.chunkSoundR`). The new
leaf-bound position theorem is separate until RC-2 grid witness generation exists. -/
theorem exported_soundness (bal balance : Balance (F P)) :
    (printed encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (rel stateHashI encS' encO' fr' stateHashI_inStatement hS' hO') cuts K2Chunk.sb
        Start Finish i) := by
  show ((Unbound.ensemble LcK TK hTK hLcK encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal).ensemble.withProverInput
    (fields (97 + (n + 1) * hintW)) [⟨"k2a_in", 97, 0, 1⟩, ⟨"k2a", hintW, 97, n + 1⟩]).Soundness balance _ _
  rw [ensemble_indep encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad bal balance]
  rintro pi hs _ ⟨hfit, w, h1, h2, h3, h4⟩
  exact Unbound.chunkSoundR LcK TK hTK hLcK encS' encO' fr' hS' hO' Start Finish cuts i n pl sPad balance
    pi hs trivial ⟨hfit, { w with }, h1, h2, h3, h4⟩

end Printed

section CapCuts

variable {S Cl : Type} (ft : ℕ) (b : Block S Cl) (lay : List Slot)
  (encS' : S → ByteArray) (encO' : S × List Fmt.RoundView → ByteArray) (fr' : S → ByteArray)
  (hS' : Binds stateHashI encS') (hO' : Binds stateHashI encO')
  {nP nO : ℕ} (Start Finish : PubIn nP nO (F P) → Cut (F P) → Prop)
  (sPad : StepIn Cut (SH LcK TK unit) (F P))

/-- **K2-C export over the cap schedule.** For a K2 block with `m` opening positions split at cap
`cap` into `c` position chunks (`capCuts`), every position chunk `i` (`1 ≤ i ≤ c`) is exported as
`printed` at its own length `capPos (i+1) - capPos i`, and that printed ensemble is sound to
`ChunkSpecR` for chunk `i` of `capCuts` at every balance check. (Chunk 0, the rounds, and chunk
`c + 1`, the close, are separate kinds: `K2ChunkRoundsEns` / `K2ChunkCloseRow.kindClose`.) -/
theorem exported_capCuts (m cap c : ℕ) (hc : m ≤ c * cap) (hmP : m + 3 < P) (i : Fin (c + 2))
    (h1 : 1 ≤ i.val) (h2 : i.val ≤ c) (bal balance : Balance (F P)) :
    (printed encS' encO' fr' hS' hO' Start Finish (capCuts ft b lay m cap c hc) i
        (capPos m cap c (i.val + 1) - capPos m cap c i.val)
        (place_cap ft b lay m cap c hc hmP i h1 h2) sPad bal).ensemble.Soundness balance
      (fun _ _ => True)
      (ChunkSpecR (rel stateHashI encS' encO' fr' stateHashI_inStatement hS' hO')
        (capCuts ft b lay m cap c hc) K2Chunk.sb Start Finish i) :=
  exported_soundness encS' encO' fr' hS' hO' Start Finish _ i _ _ sPad bal balance

end CapCuts

/-! ## The printer -/

/-- The record form used for printing: `First.S` through its strict serializer (the printed tables
do not depend on the record form). -/
def serForm : RecForm stateHashI First.S := RecForm.ofBlob stateHashI (K2RecordSplit.serBlob First.S)

/-- The step's padding row from the chunk's first step: `en = 0`, `k = 1`, the cut-in cells and
the first position's hint row (it passes every constraint of the step row). -/
def padOf (cutIn hint1 : List ℕ) : StepIn Cut (SH LcK TK unit) (F P) :=
  ProvableType.fromElements (Vector.ofFn fun j =>
    ((([0, 1] ++ cutIn ++ hint1).getD j.val 0 : ℕ) : F P))

/-- The stored K2 block (`A0:1`, `proof:c1:l1:p1`). -/
abbrev blkA : Block First.S Unit := codeSwitchKind (Cl := Unit) K2RecordInst.pA

/-- Write the Rust AIR of position chunk `i` (`1 ≤ i ≤ c`) of `capCuts` for the stored block
(`m` positions, cap `cap`); the step pad is `padOf cutIn hint1`. -/
def exportK2 (m cap c i : ℕ) (cutIn hint1 : List ℕ) (path : System.FilePath) : IO Unit := do
  if hc : m ≤ c * cap then
   if hmP : m + 3 < P then
    if hi : 1 ≤ i ∧ i ≤ c then
      let ii : Fin (c + 2) := ⟨i, by omega⟩
      match Backends.lower (printed (K2ChunkRounds.encS serForm) (K2ChunkRounds.encO serForm 0 0 0 0)
          (fun _ => ByteArray.empty) (K2ChunkRounds.encS_binds serForm) (K2ChunkRounds.encO_binds serForm)
          (nP := 1) (nO := 1) (fun _ _ => True) (fun _ _ => True) (capCuts 0 blkA [] m cap c hc) ii _
          (place_cap 0 blkA [] m cap c hc hmP ii hi.1 hi.2) (padOf cutIn hint1)
          Balance.multiset).ensemble 4000000000 with
      | .ok program => IO.FS.writeFile path (Backends.Plonky3.Print.programToRustFile program)
      | .error e => throw (IO.userError s!"lowering failed: {e}")
    else throw (IO.userError "chunk index not a position chunk")
   else throw (IO.userError "m + 3 ≥ P")
  else throw (IO.userError "m > c * cap")

end FlashVerify.Lane.Enc.K2Chunk.Export
