import FlashVerify.Serial.WholeRelH
import FlashVerify.Serial.FirstGen
import FlashVerify.Serial.StatesGen
import FlashVerify.Serial.Cells

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The key arm's chain-1 record behind one handle: `keyRelH` (ruling 250, B-key; Composition (3), 15 Nov 2026)

Design: `docs/lane-notes/composition-encs-scope.md` §10 and §12 on `composition/boundary`. On main the key arm's
chain-1 state `Key.FirstState = ChainState LookupRecord` has only the whole-state log `keyFirstWholeLogState`
(`Serial/WholeCut.lean`), where every chunk that touches the record re-writes the whole state's log. This is the
key arm's twin of `firstRelH`: the generic `wholeRelH` at a key parting.

* **`keyParting`** (`Parting KS KS KeyRest`, E = `Eq`): the REST is `d.opened` (the view's unread columns, which no
  key chain-1 consumer touches, so the log passes through every chunk); the CORE is the state with it reset
  (`keyCore`). `d.book` and `d.roots` are in the CORE, not the rest as on the proof arm, because K1 and K12 both read
  and write them (§13).
* **`keyRelH`**: `wholeRelH keyParting …`, generic in the split `cs` (as `firstRelH`); `keyRelH_core`,
  `keyRelH_unique`.
* **`keySplit`** (`WitSplit KS 4 KeyWc`, §13, from the four owners' field lists): the cell part is `owed, idx, grp,
  rider, atEnd` and the lengths of `base.keys` and of `base.rows` (K12 reads only those). The blobs are A
  `(d.st, d.book, d.roots)` (K1, K12, K13); B `(base.fork, base.heard)` (K3); C `(base.home, base.rows, d.opened)`
  (no named consumer; `d.opened` sits here so `inj` covers the whole state, and it is `[]` in every core); and D
  `(base.keys, sent, pile, msgW, ids, lin)` (K13, K1's wrappers). Every consumer opens at most two blobs. `keyRelHS`
  is `keyRelH` at it, with a `Digest32` handle (`KeyHCut`).

**E = `Eq`, and when it must change (Lead 6).** E is strict because main has no key-arm erasure and no key-arm hist
tie (§12). **It must become an erased equality, with the key forms bound through a key hist, as soon as any key
chain-1 block reads a form's VALUES through a hist rather than from the record bytes.** At that point this parting
and split are re-based, as the proof arm's were (ruling 242). The 4 key form paths are `base.rows[][].forms`,
`base.keys[][].weights` and `d.st`'s sample-row and group-row forms (`Serial/Erase.lean:56-61`).

**First caller (rulings 216/218/220):** K3 piece 4's key-arm record chunk (`Lane/Lookup/K3ChunkKey.lean`,
`key:c1:l0:p2`, opening blob B) and the key chain-1 cut law (the key arm's `D.BB` frame in `qB`). Until one of them cites this file,
everything here is PROVED, NOT WIRED.
-/

namespace FlashVerify.Serial.KeyRecord

open FlashVerify.Contract
open FlashVerify.Pilot

/-- The key arm's chain-1 state. -/
abbrev KS : Type := VerifiableInference.Desc.Key.FirstState

/-- The rest: the view's unread columns. -/
abbrev KeyRest : Type := List (ℕ × ℕ × List UInt64)

/-- **The rest** of a key chain-1 state. -/
def keyRest (s : KS) : KeyRest := s.d.opened

/-- **The core**: the state with its rest reset. -/
def keyCore (s : KS) : KS := { s with d := { s.d with opened := [] } }

/-- **The key arm's chain-1 parting**, strict. -/
def keyParting : Parting KS KS KeyRest where
  get := keyCore
  other := keyRest
  inj s s' hc hr := by
    obtain ⟨b, ⟨st, bk, rt, op, lc⟩, ow, se, ix, gr, ri, ae, pi, mw, is, ln⟩ := s
    obtain ⟨b', ⟨st', bk', rt', op', lc'⟩, ow', se', ix', gr', ri', ae', pi', mw', is', ln'⟩ := s'
    simp only [keyCore, keyRest] at hc hr
    subst hr
    cases hc
    rfl

section Rel

variable (Inv : KS → Prop) (H : CutHashI) (hH : H.InStatement) {k : ℕ} {Wc : Type}
  (cs : WitSplit KS k Wc) (cb : Wc → ByteArray) (hcb : Function.Injective cb)
  (HC : TypeMap) [ProvableType HC] (absH : HC (F P) → ByteArray)

/-- **The key arm's chain-1 record behind one handle**: the core behind `cs`'s handle in `HC`, the rest's
log, and `Inv`. -/
def keyRelH : StateRelR KS :=
  wholeRelH keyParting Inv H hH cs cb hcb HC absH

/-- The handle reads the core. -/
theorem keyRelH_core {x : ProvablePair HC RestCut (F P)} {s : KS}
    (h : (keyRelH Inv H hH cs cb hcb HC absH).Rel x s) :
    absH x.1 = cs.handleC H cb (keyCore s) :=
  wholeRelH_core h

/-- **Two states behind the same cells are equal**, or a `HashCollision`. -/
theorem keyRelH_unique (x : ProvablePair HC RestCut (F P)) {s s' : KS}
    (h : (keyRelH Inv H hH cs cb hcb HC absH).Rel x s)
    (h' : (keyRelH Inv H hH cs cb hcb HC absH).Rel x s') : s = s' ∨ HashCollision :=
  (keyRelH Inv H hH cs cb hcb HC absH).unique x s s' h h'

end Rel

/-! ## The concrete split (§13) -/

/-- A `Ser` type's cells as a blob (as `K2RecordSplit.serBlob`). -/
def serBlobK (α : Type) [Ser α] : Ledger.BlobFor α := ⟨Serial.cellsOf, Serial.cellsOf_inj⟩

/-- The cell part: the scalars, and the two lengths K12 reads. -/
abbrev KeyWc : Type := Option ℕ × ℕ × ℕ × Option ℕ × Bool × ℕ × ℕ

/-- The cell part of a state. -/
def keyCell (s : KS) : KeyWc :=
  (s.owed, s.idx, s.grp, s.rider, s.atEnd, s.base.keys.length, (s.base.rows.map List.length).sum)

/-- **The four blobs**: A `(st, book, roots)`, B `(fork, heard)`, C `(home, rows, opened)`,
D `(keys, sent, pile, msgW, ids, lin)`. -/
def keyBlob (s : KS) : Fin 4 → ByteArray
  | 0 => (serBlobK _).bytes (s.d.st, s.d.book, s.d.roots)
  | 1 => (serBlobK _).bytes (s.base.fork, s.base.heard)
  | 2 => (serBlobK _).bytes (s.base.home, s.base.rows, s.d.opened)
  | 3 => (serBlobK _).bytes (s.base.keys, s.sent, s.pile, s.msgW, s.ids, s.lin)

/-- **The key arm's chain-1 split** (§13). -/
def keySplit : WitSplit KS 4 KeyWc where
  blob := keyBlob
  cell := keyCell
  inj w w' hb hc := by
    obtain ⟨⟨fo, he, ho, ro, ke⟩, ⟨st, bk, rt, op, lc⟩, ow, se, ix, gr, ri, ae, pi, mw, is, ln⟩ := w
    obtain ⟨⟨fo', he', ho', ro', ke'⟩, ⟨st', bk', rt', op', lc'⟩, ow', se', ix', gr', ri', ae', pi', mw', is',
      ln'⟩ := w'
    have h0 := (serBlobK _).bytes_inj (congrFun hb 0)
    have h1 := (serBlobK _).bytes_inj (congrFun hb 1)
    have h2 := (serBlobK _).bytes_inj (congrFun hb 2)
    have h3 := (serBlobK _).bytes_inj (congrFun hb 3)
    simp only [keyCell, Prod.mk.injEq] at h0 h1 h2 h3 hc
    obtain ⟨rfl, rfl, rfl⟩ := h0
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h3
    obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -⟩ := hc
    cases lc; cases lc'; rfl

/-- The cell part's bytes. -/
def keyCb : KeyWc → ByteArray := (serBlobK KeyWc).bytes

theorem keyCb_inj : Function.Injective keyCb := (serBlobK KeyWc).bytes_inj

/-- **The key core handle's cells**: one digest (32 byte cells), as the proof arm's. -/
structure KeyHCut (F : Type) where
  keyH : Digest32 F
deriving ProvableStruct

/-- The handle the cells hold. -/
def keyAbsH (x : KeyHCut (F P)) : ByteArray := digestOf x.keyH

/-- **`keyRelH` at the split**: the core behind `keySplit`'s handle in `KeyHCut`, the rest's log, and `Inv`. -/
def keyRelHS (Inv : KS → Prop) (H : CutHashI) (hH : H.InStatement) : StateRelR KS :=
  keyRelH Inv H hH keySplit keyCb keyCb_inj KeyHCut keyAbsH

/-- **The handle reads the core** at the split. -/
theorem keyRelHS_core {Inv : KS → Prop} {H : CutHashI} {hH : H.InStatement}
    {x : ProvablePair KeyHCut RestCut (F P)} {s : KS} (h : (keyRelHS Inv H hH).Rel x s) :
    digestOf x.1.keyH = keySplit.handleC H keyCb (keyCore s) :=
  keyRelH_core Inv H hH keySplit keyCb keyCb_inj KeyHCut keyAbsH h

end FlashVerify.Serial.KeyRecord
