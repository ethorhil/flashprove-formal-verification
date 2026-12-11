import FlashVerify.Lane.Enc.K2RecordInst
import FlashVerify.Lane.Enc.SwitchState
import FlashVerify.Lane.Head.MerkleGrid.VertexBlake

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K2-Cp: the concrete split of K2's record (`Contract.Parts stateHashI First.S`)

The record the rounds and close chunks carry, as SW-0b/0c lay it out:
* **`d[0]`**: one blob in Batch's byte form (`d0Blob : Ledger.BlobFor CanonD`; `CanonD` is the same
  term as Batch's `MaskCarry.CanonArr`, BX-3 M1 on lane/batch 691e3d6, not on this branch, so
  `d0Blob` is a parameter with Batch's name); the record's `d[0]` is
  `s.check.frame.rows.d[0]` (`d0OfS`, made canonical by `toCanon`, else empty);
* **the generator rows**: one blob per row, **without the stretch tail** (`stripTail`), at SW-0e's
  numbers: group `nSeg`, rows `nCarried …` (`nPosRows` = 657 of them);
* **the rest of the record**: one blob (`erase`d: `d[0]` emptied, the generator rows blanked), put
  back by `rebuild` (`d[0]`, each row with its tail from the recipe `tailOf`, SW-0e's
  `Recipes.tail`, a parameter). A record that `rebuild` does not give back is carried whole in the
  rest blob instead (`ofSplit`'s escape), so the split is one to one on every record with no lens
  law (`ofSplit`'s `inj`), and an honest record pays only for what it needs;
* **the core cells**: `K2Record.get`'s six fields (roots, rows owed, the frame's group, link,
  moment, the chain check's moments), the cells the rounds row reads.

Sizes (by `decide`/`rfl` on the stored numbers, nothing unrolled): **`LrK` = 5,374 cells** (two
handles, 657 row handles, 8 limb cells each, 102 core cells including roots: `cells_lengthK`); the rounds row's cells
**`iRK`/`iSK`/`iGK`** = 5,272 / 5,273 / 5,274 (`cell_iRK` …: the record's roots, rows owed,
group). `rounds_ensemble_soundnessK` / `rounds_chunkSoundRK` preserve the rounds results.
**`ensemble_soundnessK`**, **`chunkSoundRK`** are now the leaf-bound position results at this split.
-/

namespace FlashVerify.Lane.Enc.K2RecordSplit

open FlashVerify.Contract
open FlashVerify.Pilot (Ser)
open FlashVerify.Lane.Enc.SwitchState (CanonD stripTail setTail)
open FlashVerify.Lane.Enc.SwitchSizes (nSeg nCarried nPosRows nPosRows_eq)

/-! ## A split with an escape: one to one with no lens law -/

/-- A `Ser` type's cells as a blob. -/
def serBlob (α : Type) [Ser α] : Ledger.BlobFor α := ⟨Serial.cellsOf, Serial.cellsOf_inj⟩

section Split

variable {T : Type} [Ser T] {A G : Type} {nG : ℕ} (d0Of : T → A) (genOf : T → Fin nG → G)
  (erase : T → T) (rebuild : T → A → (Fin nG → G) → T)

/-- The record is given back by `rebuild` from its erased rest, `d[0]` and rows. -/
def canonOf (s : T) : Bool := Ser.enc (rebuild (erase s) (d0Of s) (genOf s)) == Ser.enc s

theorem canonOf_eq {s : T} (h : canonOf d0Of genOf erase rebuild s = true) :
    rebuild (erase s) (d0Of s) (genOf s) = s :=
  Ser.enc_inj (beq_iff_eq.mp h)

/-- **The split**: `d[0]` and the rows as blobs, the rest as a blob (erased, or the whole record
where `rebuild` does not give it back), the core cells. -/
def ofSplit (H : CutHashI) (core : T → List (F P)) (d0Blob : Ledger.BlobFor A)
    (genBlob : Ledger.BlobFor G) : Parts H T where
  CanonArr := A
  d0Blob := d0Blob
  nG := nG
  Gen := G
  genBlob := genBlob
  Rest := T ⊕ T
  restBlob := serBlob (T ⊕ T)
  coreOf := core
  d0Of := d0Of
  restOf s := if canonOf d0Of genOf erase rebuild s then .inl (erase s) else .inr s
  genOf := genOf
  inj s s' _ hd hr hg := by
    by_cases ha : canonOf d0Of genOf erase rebuild s = true <;>
      by_cases hb : canonOf d0Of genOf erase rebuild s' = true
    · rw [if_pos ha, if_pos hb] at hr
      rw [← canonOf_eq d0Of genOf erase rebuild ha, ← canonOf_eq d0Of genOf erase rebuild hb,
        Sum.inl.inj hr, hd, hg]
    · rw [if_pos ha, if_neg hb] at hr
      exact absurd hr (by simp)
    · rw [if_neg ha, if_pos hb] at hr
      exact absurd hr (by simp)
    · rw [if_neg ha, if_neg hb] at hr
      exact Sum.inr.inj hr

end Split

/-! ## K2's record -/

section K2

open VerifiableInference.Desc.First (S)

/-- An array of elements as Batch's `d[0]` value (canonical, else empty). -/
def toCanon (a : Array OnBytes.E) : CanonD :=
  if h : ∀ e ∈ a.toList, FlashVerify.Log.canonE e then ⟨a, h⟩ else ⟨#[], by simp⟩

/-- The record's `d[0]`: the frame's last closing's. -/
def d0OfS (s : S) : CanonD := toCanon (s.check.frame.rows.d.getD 0 #[])

/-- Row `j` of group `gi`. -/
def rowG (gi : ℕ) (s : S) (j : ℕ) : Option OnBytes.Row := (s.st.groups[gi]?).bind fun G => G.rows[j]?

/-- Generator row `j` (rows `off …` of group `gi`), without its stretch tail. -/
def genOfS (gi off nG : ℕ) (s : S) (j : Fin nG) : Option OnBytes.Row :=
  (rowG gi s (off + j.val)).map stripTail

/-- The record with `d[0]` set. -/
def setD0 (s : S) (d : Array OnBytes.E) : S :=
  { s with check := { s.check with frame := { s.check.frame with
    rows := { s.check.frame.rows with d := s.check.frame.rows.d.setIfInBounds 0 d } } } }

/-- The record with group `gi`'s rows changed by `f`. -/
def mapRows (gi : ℕ) (s : S) (f : Array OnBytes.Row → Array OnBytes.Row) : S :=
  { s with st := { s.st with groups := s.st.groups.modify gi fun G => { G with rows := f G.rows } } }

/-- **The rest**: `d[0]` emptied, the generator rows blanked. -/
def eraseS (gi off nG : ℕ) (s : S) : S :=
  mapRows gi (setD0 s #[]) fun rs =>
    (List.range nG).foldl (fun rs j => rs.setIfInBounds (off + j) default) rs

/-- **Put back**: `d[0]`, and each generator row with its tail from the recipe `tailOf`. -/
def rebuildS (gi off nG : ℕ) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F) (r : S) (d : CanonD)
    (g : Fin nG → Option OnBytes.Row) : S :=
  mapRows gi (setD0 r d.1) fun rs =>
    (List.finRange nG).foldl (fun rs j => match g j with
      | some row => rs.setIfInBounds (off + j.val) (setTail (tailOf r (off + j.val) row) row)
      | none => rs) rs

/-! ### The opened trees' roots (K2-Cr)

FlashProve's root of an opened tree is where its `src` says (`Fmt.readOpens`): a tree taken over
from an earlier chain (`TreeBook.goesOn`, so every old tree K2 opens) carries `.given root start`;
an own tree's root (`.own n`) is the chain's `n`-th sent root, which the state does not hold (read
here as empty). The record carries the roots of the `3` trees `ts` (the plan's opened trees, public)
as `3 × 32` byte cells after the six fields. -/

/-- The root a tree's source names, as far as the state holds it. -/
def srcRoot : Fmt.Src → ByteArray
  | .own _ => ByteArray.empty
  | .given r _ => r

/-- **The root of tree `t`** of the state's book (FlashProve's `Tree.src`). -/
def treeRoot (s : S) (t : ℕ) : ByteArray :=
  ((s.book.trees[t]?).map fun tr => srcRoot tr.src).getD ByteArray.empty

/-- A root's 32 byte cells (a shorter array reads zeros). -/
def rootByte (s : S) (t j : ℕ) : F P := (((treeRoot s t).data.getD j 0).toNat : F P)

/-- **The opened trees' roots as the step's root cells.** -/
def rootsK (ts : Fin 3 → ℕ) (s : S) : ProvableVector (fields 32) 3 (F P) :=
  Vector.ofFn fun t => Vector.ofFn fun j => rootByte s (ts t) j.val

/-- The roots' 96 cells, root after root. -/
def rootCellsK (ts : Fin 3 → ℕ) (s : S) : List (F P) :=
  List.ofFn fun k : Fin 96 => rootByte s (ts ⟨k.val / 32, by omega⟩) (k.val % 32)

/-- The core cells: `K2Record.get`'s six fields, then the opened trees' roots. -/
def coreK (ts : Fin 3 → ℕ) (s : S) : List (F P) :=
  ((K2Record.get s).map fun n => ((n : ℕ) : F P)).toList ++ rootCellsK ts s

theorem coreK_length (ts : Fin 3 → ℕ) (s : S) : (coreK ts s).length = 102 := by
  rw [coreK, List.length_append, rootCellsK, List.length_ofFn, Vector.length_toList]

/-- **K2's record split** (SW-0e's numbers; Batch's `d0Blob`, the tail recipe `tailOf`). -/
def k2Parts (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
    (ts : Fin 3 → ℕ) : Parts stateHashI S :=
  ofSplit (d0OfS) (genOfS nSeg nCarried nPosRows) (eraseS nSeg nCarried nPosRows)
    (rebuildS nSeg nCarried nPosRows tailOf) stateHashI (coreK ts) d0Blob (serBlob (Option OnBytes.Row))

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ)

theorem nG_k2 : (k2Parts d0Blob tailOf ts).nG = 657 := nPosRows_eq

/-- The record's number of cells. -/
abbrev LrK : ℕ := 5374

/-- **Every record has `LrK` cells.** -/
theorem cells_lengthK (s : S) : ((k2Parts d0Blob tailOf ts).cells s).length = LrK := by
  rw [Parts.cells_length, nG_k2]
  show 16 + 8 * 657 + (coreK ts s).length = 5374
  rw [coreK_length]

/-- The core's first cell. -/
abbrev offK : ℕ := 8 + 8 + 8 * 657

theorem offK_eq : offK = 5272 := rfl

theorem cells_drop (s : S) : ((k2Parts d0Blob tailOf ts).cells s).drop offK = coreK ts s := by
  have := Parts.cells_core (k2Parts d0Blob tailOf ts) s
  rw [nG_k2] at this
  exact this

/-- The record's cell `offK + k` is core cell `k`. -/
theorem cell_core (s : S) (k : ℕ) :
    ((k2Parts d0Blob tailOf ts).cells s).getD (offK + k) 0 = (coreK ts s).getD k 0 := by
  rw [← cells_drop d0Blob tailOf ts s]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- The rounds row's cells: roots, rows owed (S4), group (G35). -/
abbrev iRK : Fin LrK := ⟨5272, by decide⟩
/-- The first root cell (`K2ChunkRounds.rcRoots`' offset). -/
abbrev iFK : ℕ := offK + 6
abbrev iSK : Fin LrK := ⟨5273, by decide⟩
abbrev iGK : Fin LrK := ⟨5274, by decide⟩

theorem cell_iRK (s : S) :
    ((k2Parts d0Blob tailOf ts).cells s).getD iRK.val 0 = ((s.roots : ℕ) : F P) := by
  rw [show iRK.val = offK + 0 from rfl, cell_core]
  simp [coreK, K2Record.get, List.getD_eq_getElem?_getD]

theorem cell_iSK (s : S) :
    ((k2Parts d0Blob tailOf ts).cells s).getD iSK.val 0 = ((K2Record.optEnc s.rowsOwed : ℕ) : F P) := by
  rw [show iSK.val = offK + 1 from rfl, cell_core]
  simp [coreK, K2Record.get, List.getD_eq_getElem?_getD]

theorem cell_iGK (s : S) :
    ((k2Parts d0Blob tailOf ts).cells s).getD iGK.val 0 = ((s.check.frame.group : ℕ) : F P) := by
  rw [show iGK.val = offK + 2 from rfl, cell_core]
  simp [coreK, K2Record.get, List.getD_eq_getElem?_getD]

/-- **The record's root cells are the opened trees' roots** (`K2ChunkRounds.rcRoots` at `iFK`). -/
theorem rcRoots_k2 (s : S) :
    K2ChunkRounds.rcRoots 3 iFK ((k2Parts d0Blob tailOf ts).cells s) = rootsK ts s := by
  apply Vector.ext; intro t ht; apply Vector.ext; intro j hj
  simp only [K2ChunkRounds.rcRoots, rootsK, Vector.getElem_ofFn]
  rw [show iFK + 32 * t + j = offK + (6 + (32 * t + j)) by simp only [iFK]; omega, cell_core, coreK,
    List.getD_append_right _ _ _ _ (by rw [Vector.length_toList, show K2Record.nRec = 6 from rfl]; omega)]
  rw [Vector.length_toList, show K2Record.nRec = 6 from rfl, rootCellsK, show 6 + (32 * t + j) - 6 = 32 * t + j by omega,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  congr 2
  · apply Fin.ext; show (32 * t + j) / 32 = t; omega
  · show (32 * t + j) % 32 = j; omega

/-- **K2-Cr: the record's forest-roots handle is the handle of the opened trees' roots.** -/
theorem frS_k2 (s : S) :
    K2ChunkRounds.frS (k2Parts d0Blob tailOf ts).form 3 iFK s =
      (Ledger.BlobFor.ofProvable (ProvableVector (fields 32) 3)).handle stateHashI (rootsK ts s) := by
  unfold K2ChunkRounds.frS
  rw [Parts.form_cells, rcRoots_k2]

/-- A 32-byte array's byte cells read back as the array. -/
theorem digestOf_bytes (b : ByteArray) (hs : b.size = 32) :
    digestOf (Vector.ofFn fun j : Fin 32 => (((b.data.getD j.val 0).toNat : ℕ) : F P)) = b := by
  show FlashVerify.Bytes.toBA _ = b
  unfold FlashVerify.Bytes.toBA
  apply ByteArray.ext
  simp only
  apply Array.ext
  · simp only [Vector.size_toArray]
    exact hs.symm
  · intro j h1 h2
    simp only [Vector.toArray_map, Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
    have hj : j < b.data.size := h2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
    have hb : (b.data[j]).toNat < 256 := UInt8.toNat_lt _
    have hv : ((((b.data[j]).toNat : ℕ) : F P)).val = (b.data[j]).toNat :=
      ZMod.val_cast_of_lt (by have := K2ChunkCells.p32; omega)
    apply UInt8.toNat_inj.1
    rw [FlashVerify.Bytes.u8_toNat (by rw [hv]; exact hb), hv]

/-- **A root's cells spell the tree's root** (FlashProve asks a given root to have 32 bytes,
`Fmt.roundsOk`). -/
theorem digestOf_rootsK (s : S) (t : Fin 3) (hs : (treeRoot s (ts t)).size = 32) :
    digestOf (rootsK ts s)[t.val] = treeRoot s (ts t) := by
  simp only [rootsK, Vector.getElem_ofFn]
  exact digestOf_bytes _ hs

/-! ## The size facts and the instance -/

open FlashVerify.Lane.Enc.K2ChunkRounds (OpenIn)
open FlashVerify.Lane.Enc.K2RecordInst (plK2 e2A)

theorem size_fieldsK : ProvableType.size (fields LrK) = 5374 := rfl
theorem size_openK : ProvableType.size (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) = 5798 := rfl

instance : NeZero (ProvableType.size (fields LrK)) := ⟨by rw [size_fieldsK]; decide⟩
instance : NeZero (ProvableType.size (OpenIn LrK plK2.sd plK2.need 0 e2A.poss)) :=
  ⟨by rw [size_openK]; decide⟩

theorem h21K : 2 ≤ ProvableType.size (fields LrK) := by rw [size_fieldsK]; decide
theorem hL1K : 8 * (ProvableType.size (fields LrK) + 2) < 2 ^ 64 := by rw [size_fieldsK]; norm_num
theorem h22K : 2 ≤ ProvableType.size (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) := by
  rw [size_openK]; decide
theorem hL2K : 8 * (ProvableType.size (OpenIn LrK plK2.sd plK2.need 0 e2A.poss) + 2) < 2 ^ 64 := by
  rw [size_openK]; norm_num

end K2

open VerifiableInference.Desc.First (S)
open FlashVerify.Pilot
open FlashVerify.Pilot.ChunkVm (StepIn EnIn ExIn Msg)
open FlashVerify.Lane.Enc.K2ChunkSeq
open FlashVerify.Lane.Enc.K2ChunkCells
open FlashVerify.Lane.Enc.K2ChunkRoundsInst (TH E0)
open FlashVerify.Lane.Enc.K2Chunk (sb)
open FlashVerify.Lane.Enc.K2RecordInst (pA plK2 e1A e2A nRA ensembleA relA)
open Air.Flat.WitnessGeneration (Cell)

variable (d0Blob : Ledger.BlobFor CanonD) (tailOf : S → ℕ → OnBytes.Row → Array OnBytes.F)
  (ts : Fin 3 → ℕ) {nP nO N : ℕ} {Cl : Type} {ft : ℕ} {lay : List Slot}
  (cuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (i : Fin N) (h0 : cuts.pos i.val = 0)
  (hlen : cuts.pos (i.val + 1) = cuts.pos i.val + 1 * 1) (hi : i.val ≠ 0)
  (stepHint : Var (Msg Cut) (F P) → TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A (Cell (F P)))
  (entryHint : Var (Msg Cut) (F P) → E0 LrK (Cell (F P)))
  (stepPad : StepIn Cut (TH LrK plK2.sd nRA (3 * (plK2.need + 0)) e1A e2A) (F P))
  (entryPad : EnIn (E0 LrK) (F P)) (exitPad : ExIn Cut unit (F P))

/-- **K2-Cp: the rounds chunk at A0:1 on K2's record split is sound** (forward clause, chunk `i`
after the run's first): `ChunkSpecR` at every balance check, the record being `d[0]` (Batch's
blob), the rest, the 657 generator rows without tails (a blob each) and the six core cells. -/
theorem rounds_ensemble_soundnessK (balance : Balance (F P)) :
    (ensembleA (k2Parts d0Blob tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i h0 hlen hi
      stepHint entryHint stepPad entryPad exitPad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (relA (k2Parts d0Blob tailOf ts) 3 iFK) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  K2RecordInst.ensemble_soundnessA (k2Parts d0Blob tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts
    i h0 hlen hi stepHint entryHint stepPad entryPad exitPad balance

/-- **The rounds chunk's `ChunkSoundR` entry at A0:1 on K2's record split.** -/
theorem rounds_chunkSoundRK (b : Balance (F P)) : ∀ balance' : Balance (F P),
    (ensembleA (k2Parts d0Blob tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i h0 hlen hi
      stepHint entryHint stepPad entryPad exitPad b (nP := nP) (nO := nO)).ensemble.Soundness
      balance' (fun _ _ => True)
      (ChunkSpecR (relA (k2Parts d0Blob tailOf ts) 3 iFK) cuts sb (fun _ _ => True) (fun _ _ => True) i) :=
  K2RecordInst.chunkSoundRA (k2Parts d0Blob tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts
    i h0 hlen hi stepHint entryHint stepPad entryPad exitPad b

/-- **K2-Cr: on K2's record the position step's roots are the opened trees' roots** (forward
clause): a passing position step on the cells of an opened state whose `frH` is the record's
(`Rel` at `frS` of K2's split) has the hint's roots `R = rootsK ts s`, or BLAKE2b collides; and the
leaf gadget's `Bound` holds under `R` (`K2ChunkLeafG3.step_binds3`: each group's leaf opens). -/
theorem step_roots_k2 (Lc : ℕ) (Lh : TypeMap) [ProvableType Lh]
    (G : CutDigest.Gadget stateHashI (K2ChunkStep.LogIn Lc))
    (Gr : CutDigest.Gadget stateHashI (ProvableVector (fields 32) 3)) (L : K2ChunkStep.LeafG Lc 3 Lh)
    (encS : S → ByteArray) (encO : S × List Fmt.RoundView → ByteArray)
    (a : ChunkVm.KX Cut (K2ChunkStep.SH Lc 3 Lh) (F P)) (o : Cut (F P)) (d : ProverData (F P))
    (h : (K2ChunkStep.step Lc 3 Lh G Gr L).Spec a o d) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P)))
    (hs : Rel stateHashI encS encO (K2ChunkRounds.frS (k2Parts d0Blob tailOf ts).form 3 iFK) a.x
      (.opened s rs acc)) :
    (a.h.R = rootsK ts s ∨ stateHashI.Collision) ∧ L.Bound a.h :=
  K2ChunkStep.roots_of_rel Lc 3 Lh G Gr L encS encO _ (rootsK ts) (frS_k2 d0Blob tailOf ts) a o d h
    s rs acc hs

section Positions

open FlashVerify.Lane.Enc.K2Chunk
open FlashVerify.Lane.Enc.K2ChunkRounds (encS encO encS_binds encO_binds frS)
open FlashVerify.Lane.Head.MerkleGrid (VertexCollision)
open Air.Flat (SoundVmEnsemble)

variable (p : LeafParams)
  (pcuts : Cuts (k2Seq (Cl' := Cl) ft pA lay e2A.poss) N) (j : Fin N) (n : ℕ)
  (pl : Place pcuts e2A.poss n j)
  (leafHint : Var (Msg Cut) (F P) → p.Own (Cell (F P)))
  (pad : StepIn Cut (K2ChunkStep.SH 319 3 p.Own) (F P))

/-- Position chunks carry the leaf-binding invariant on the actual split record's roots. -/
abbrev positionRel :=
  boundRel p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)

/-- The accepted rounds ensemble initializes the same stronger relation used by position
chunks. Its single forward step writes an empty log, so no leaf premise is added. -/
theorem rounds_bound_soundnessK (balance : Balance (F P)) :
    (ensembleA (k2Parts d0Blob tailOf ts) LrK iRK iSK iGK 3 iFK (by norm_num) h21K hL1K h22K hL2K cuts i h0 hlen hi
      stepHint entryHint stepPad entryPad exitPad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) cuts sb (fun _ _ => True) (fun _ _ => True) i) := by
  intro pub heights _ hstatement
  have hs := rounds_ensemble_soundnessK d0Blob tailOf ts cuts i h0 hlen hi stepHint entryHint stepPad
    entryPad exitPad balance pub heights trivial hstatement
  exact rounds_chunkSpec_bound p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    cuts sb (fun _ _ => True) (fun _ _ => True) i h0 (by omega) hi pub hs

/-- The position ensemble, with three leaf circuits and the RC-2 grid and vertex tables. -/
def positionEnsemble (balance : Balance (F P)) : SoundVmEnsemble (F P) (ChunkPub nP nO) balance :=
  ensemble p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts) (frS_k2 d0Blob tailOf ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    (fun _ _ => True) (fun _ _ => True) pcuts j n pl leafHint pad balance

/-- The balance implementation appears only in proofs, not in the ensemble's tables or verifier. -/
theorem positionEnsemble_indep (balance balance' : Balance (F P)) :
    (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble =
      (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance' (nP := nP) (nO := nO)).ensemble := rfl

/-- K2-Cg: every logged column opens under `rootsK ts s`, unless the cut hash collides.
`position_opened_trees` identifies these cells with the given byte roots at the format's
32-byte size. Only the forward clause is asserted. -/
theorem ensemble_soundnessK (balance : Balance (F P))
    (hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision) :
    (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) :=
  K2Chunk.chunkSoundR p (encS (k2Parts d0Blob tailOf ts).form)
    (encO (k2Parts d0Blob tailOf ts).form plK2.sd plK2.need 0 e2A.poss)
    (frS (k2Parts d0Blob tailOf ts).form 3 iFK) (rootsK ts) (frS_k2 d0Blob tailOf ts)
    (encS_binds (k2Parts d0Blob tailOf ts).form) (encO_binds (k2Parts d0Blob tailOf ts).form)
    (fun _ _ => True) (fun _ _ => True) pcuts j n pl leafHint pad balance hB

/-- The same printed circuits are independent of the chosen balance implementation. -/
theorem chunkSoundRK (balance : Balance (F P))
    (hB : ∀ cfg : ByteArray, VertexCollision cfg → Blake2bCollision) : ∀ balance' : Balance (F P),
    (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance' (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) := by
  intro balance'
  rw [positionEnsemble_indep d0Blob tailOf ts p pcuts j n pl leafHint pad balance balance']
  exact ensemble_soundnessK d0Blob tailOf ts p pcuts j n pl leafHint pad balance' hB

/-- Position-chunk soundness with the vertex-to-BLAKE2b bridge discharged. -/
theorem ensemble_soundnessK' (balance : Balance (F P)) :
    (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) :=
  ensemble_soundnessK d0Blob tailOf ts p pcuts j n pl leafHint pad balance
    (fun _ => FlashVerify.Lane.Head.MerkleGrid.vertexCollision_blake2b)

/-- The same position circuits are sound at every balance implementation without `hB`. -/
theorem chunkSoundRK' (balance : Balance (F P)) : ∀ balance' : Balance (F P),
    (positionEnsemble d0Blob tailOf ts p pcuts j n pl leafHint pad balance (nP := nP) (nO := nO)).ensemble.Soundness
      balance' (fun _ _ => True)
      (ChunkSpecR (positionRel d0Blob tailOf ts p) pcuts sb (fun _ _ => True) (fun _ _ => True) j) :=
  chunkSoundRK d0Blob tailOf ts p pcuts j n pl leafHint pad balance
    (fun _ => FlashVerify.Lane.Head.MerkleGrid.vertexCollision_blake2b)

/-- The forward guarantee exposed to the next chunk: each logged position has all three
leaf hashes opening under the state's root cells (the `step_roots_k2` projection). -/
theorem position_opened (x : Cut (F P)) (s : S) (rs : List Fmt.RoundView) (acc : List (List (F P)))
    (h : (positionRel d0Blob tailOf ts p).Rel x (.opened s rs acc)) :
    ∀ c ∈ acc, ColBound p (rootsK ts s) c := h.2

/-- Spell out the real-root boundary: the carried bindings use exactly the state's given byte
roots when those roots have the format's 32-byte size. The size fact belongs to root/file
validation, not to a position chunk's prover assumptions. -/
theorem position_opened_trees (x : Cut (F P)) (s : S) (rs : List Fmt.RoundView)
    (acc : List (List (F P))) (h : (positionRel d0Blob tailOf ts p).Rel x (.opened s rs acc))
    (hsize : ∀ t : Fin 3, (treeRoot s (ts t)).size = 32) :
    (∀ c ∈ acc, ColBound p (rootsK ts s) c) ∧
      ∀ t : Fin 3, digestOf (rootsK ts s)[t.val] = treeRoot s (ts t) :=
  ⟨h.2, fun t => digestOf_rootsK ts s t (hsize t)⟩

end Positions

end FlashVerify.Lane.Enc.K2RecordSplit
