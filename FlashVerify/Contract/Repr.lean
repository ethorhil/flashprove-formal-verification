import FlashVerify.Field.E3
import FlashVerify.Blake2b.Bytes
import FlashVerify.Narrow.GChip
import Fmt.View
import Fmt.Rules8Own
import Decl.Declared
import Johnson.Desc.Step

/-!
# Step 4.1 contract, part 1: representation (docs/contract.md section 2)

How circuit cells mean the values that FlashProve's verifier computes with. Everything here is a
*meaning function* from cell values to upstream types (`UInt64`, `Fmt.Ext`, `ByteArray`, `ℕ`,
`Fmt.ItemValue`, `Fmt.Drawn`, `Fmt.RoundView`, `OpenedColumn`). The layout (which cells, in which
table, in which order) is free; these functions and the well-formedness predicates beside them are
what every gadget's spec is stated against.

Field: Goldilocks, `P = Code.pGold`, the field of FlashProve's programs (`Desc.fieldPrimeWord`).
The **field-specific gadgets** (the only places where `P` enters a constraint) are listed at the end
(`FieldGadget`); block-kind proofs use only their specs (PLAN.md, portability rule).
-/

namespace FlashVerify.Contract

open FlashVerify.Narrow (Word)
open FlashVerify.E3 (Ext)

/-- The field of every cell: Goldilocks. -/
abbrev P : ℕ := FlashVerify.E3.P

/-! ## Scalars -/

/-- A byte cell. -/
def IsByte (x : F P) : Prop := x.val < 256

/-- A flag cell: 0 or 1. -/
def IsFlag (x : F P) : Prop := x = 0 ∨ x = 1

def flagOf (x : F P) : Bool := x ≠ 0

/-- A token: one cell, read as a natural number (`VerifiableInference.Token = ℕ`). -/
def tokenOf (x : F P) : ℕ := x.val

/-- A position below `2 ^ k`: one cell. -/
def posOf (x : F P) : ℕ := x.val

def IsPos (k : ℕ) (x : F P) : Prop := x.val < 2 ^ k

/-- A matrix entry in {-1, 0, 1}: one cell holding 0, 1 or P - 1. -/
def tritOf (x : F P) : Int := if x = 0 then 0 else if x = 1 then 1 else -1

def IsTrit (x : F P) : Prop := x = 0 ∨ x = 1 ∨ x = -1

/-! ## Words and digests -/

/-- A 64-bit word as the narrow layout carries it: two 32-bit limbs (`Narrow.Word`). Its value
`Word.toU` is the `UInt64` FlashProve's readers hold. -/
abbrev WordC := Word

def wordOf (w : Word (F P)) : UInt64 := w.toU

/-- A word that may stand for a field element in a view: FlashProve's `viewWordsBelowPrime`. -/
def IsFieldWord (w : Word (F P)) : Prop := w.Ok ∧ w.value < P

/-! ### The per-word identity, shared by three lanes

`Canonical` (Head's K6, `Johnson/Desc/Kinds/HeadLaw.lean:281`), Prox's `r.vals` third of `wordsOK`
and arm-ties' columns half all need the SAME fact: that upstream's `okE` of a word triple is exactly
the three "below the prime" tests that `viewWordsBelowPrime` spells out. It is stated ONCE here, in
`Contract/`, rather than in any lane's files: three lanes consuming a lemma from one lane's branch is
a cross-lane coupling (lead's ruling, 14 Nov). `Contract.Repr` is already in the transitive closure of
every consuming module Prox measured, so this adds nothing to anyone's gate.

**Stated against `OnBytes.pW` and NOT against `Desc.fieldPrimeWord`, deliberately.** The two are the
same literal `0xFFFFFFFF00000001` (`OnBytes/Field/Word.lean:43`, `Johnson/Desc/Block.lean:677`), but
**`Johnson.Desc.Block` is NOT in this module's import closure** — no file under `FlashVerify/`
references `fieldPrimeWord` in code at all. Adding that import to grow the statement would grow
`Repr`'s closure and therefore every consumer's gate, which is the cost Prox measured this location
to avoid. **For the `fieldPrimeWord` form, take Prox's `fieldPrimeWord_toNat`**
(`Lane/Prox/RecordWordBridges.lean`, `decide +kernel`, depends on NO axioms), which lives where
`Block` is already imported. -/

/-- **`okE` of a triple is the three below-the-prime tests.** The shared per-word identity.

**Upstream twin: `OnBytes.okE_ofTriple` in `OnBytes/Maker/OkViewLaws.lean:44`, the same iff over
`pW`.** Proved here independently, deliberately (lead's ruling, 14 Nov): importing that module would
take this module's closure from 56 to 115 modules for every consumer, and since both are stated over
upstream's own `okE`/`pW` an upstream change breaks this proof at compile time rather than leaving it
silently wrong. -/
theorem okE_ofTriple_iff (x : UInt64 × UInt64 × UInt64) :
    OnBytes.okE (OnBytes.E.ofTriple x) = true ↔
      x.1 < OnBytes.pW ∧ x.2.1 < OnBytes.pW ∧ x.2.2 < OnBytes.pW := by
  simp [OnBytes.okE, OnBytes.okF, OnBytes.E.ofTriple, OnBytes.E.mk3, and_assoc]

/-- The prime word as the literal, so a consumer can bridge to `Desc.fieldPrimeWord` by `rfl`
wherever `Johnson.Desc.Block` is in scope. -/
theorem pW_val : OnBytes.pW = (0xFFFFFFFF00000001 : UInt64) := rfl

/-- A digest: 32 byte cells, read as a `ByteArray` (and as `Iop.Dig 256` by `Run.bytesToDig`). -/
abbrev Digest32 (F : Type) := Vector F 32

def digestOf (d : Digest32 (F P)) : ByteArray := FlashVerify.Bytes.toBA d

def IsDigest (d : Digest32 (F P)) : Prop := FlashVerify.Bytes.AllBytes d

/-- Field words `(F P)` read back as FlashProve's words: the canonical representative below `P`. -/
def u64OfF (x : F P) : UInt64 := UInt64.ofNat x.val

/-- An E3 element as the proof carries it: three words, each below `P` (`Fmt.Ext`). -/
def extWordsOf (x : Ext (F P)) : Fmt.Ext := (u64OfF x.c0, u64OfF x.c1, u64OfF x.c2)

/-! ## Items of a round's message -/

/-- The cells of one item of a message, by the item's kind (`Fmt.Item`). The kind of each item of
each round is fixed by the public plan (`Fmt.Entry.cut`), so no tag cell is needed. -/
def ItemCells : Fmt.Item → TypeMap
  | .f => Word
  | .e => Ext
  | .word => Word
  | .root => Digest32
  | .answer => Ext

/-- What the cells of an item mean. -/
def itemValueOf : (i : Fmt.Item) → ItemCells i (F P) → Fmt.ItemValue
  | .f, w => .f (wordOf w)
  | .e, x => .e (extWordsOf x)
  | .word, w => .word (wordOf w)
  | .root, d => .root (digestOf d)
  | .answer, x => .answer (extWordsOf x)

/-- Well-formed item cells: words are words; field items are below `P`; roots are bytes. -/
def ItemOk : (i : Fmt.Item) → ItemCells i (F P) → Prop
  | .f, w => IsFieldWord w
  | .e, _ => True
  | .word, w => w.Ok
  | .root, d => IsDigest d
  | .answer, _ => True

/-- The items of a round as the hashed message spells them (`Fmt.spellGot`, roots included). -/
def messageBytesOf (vals : List Fmt.ItemValue) : ByteArray := Fmt.cat (vals.map Fmt.spellGot)

/-! ## What a round draws -/

/-- 1 where the round's kind seals (`Fmt.Kind.sealed`), else 0. -/
def sealCount : Bool → ℕ
  | true => 1
  | false => 0

/-- The drawn values of one round as cells: elements (3 cells each), positions, matrix entries,
and the sealed digest where the round's kind seals. Counts come from the entry (`Fmt.Entry`). -/
structure DrawnCells (e : Fmt.Entry) (sealed : Bool) (F : Type) where
  elems : Vector (Ext F) e.drawE
  poss : Vector F e.poss
  trits : Vector F e.trits
  digest : Vector (Digest32 F) (sealCount sealed)
deriving ProvableStruct

def drawnOf {e : Fmt.Entry} {sealed : Bool} (d : DrawnCells e sealed (F P)) : Fmt.Drawn :=
  ⟨d.elems.toList.map extWordsOf, d.poss.toList.map posOf, d.trits.toList.map tritOf,
    (d.digest.toList.map digestOf).head?⟩

/-- A round as a block's decision sees it: its items without the roots, and what it drew
(`Fmt.RoundView`). The decision never sees roots, nonces or chain values (Fmt/View.lean). -/
def roundViewOf (vals : List Fmt.ItemValue) (drawn : Fmt.Drawn) : Fmt.RoundView :=
  ⟨vals.filter fun v => match v with | .root _ => false | _ => true, drawn⟩

/-! ## Opened columns -/

/-- One opened column slot: a presence flag (the parsed form lists each leaf once, so the number of
columns a round owes is data-dependent and bounded by the number of positions drawn), the tree's
key, the position, and `W` words. -/
structure ColCells (W : ℕ) (F : Type) where
  present : F
  key : F
  pos : F
  words : Vector (Word F) W
deriving ProvableStruct

def colOf {W : ℕ} (c : ColCells W (F P)) : VerifiableInference.Desc.OpenedColumn :=
  (c.key.val, c.pos.val, c.words.toList.map wordOf)

/-- The columns a list of slots stands for: the present ones, in order. -/
def colsOf {W : ℕ} (cs : List (ColCells W (F P))) : List VerifiableInference.Desc.OpenedColumn :=
  (cs.filter fun c => flagOf c.present).map colOf

/-- Well-formed column cells: a flag, and words below `P` (`viewWordsBelowPrime` on columns). -/
def ColOk {W : ℕ} (c : ColCells W (F P)) : Prop :=
  IsFlag c.present ∧ ∀ i : Fin W, IsFieldWord c.words[i]

/-! ## The private witness, by meaning

The witness of the whole circuit means one `FlashProve.DecodedProof` (the parsed proof after
`decodeD`): the further tokens `aux`, the leaf table's root `cm` and record `rcd`, the copy number,
and three parsed files (`FileIn`, `EntryIn`, `FileIn`), whose carriers hold per chain the rounds'
items and nonces and per tree the opened leaves with their columns, salts and paths. The contract
fixes the meaning functions above and the obligations `WitnessShape` and `decode_encode` in
`Contract.Ledger`; which cells hold which part, and whether a part is recomputed instead of stored,
is layout. -/

/-! ## Field-specific gadgets (the portability rule)

Only these gadgets have constraints that mention `P` (through `2^32` limbs, byte tables, or the
E3 reduction `X³ = 2` over Goldilocks). Block-kind proofs use their `Spec`s and nothing else. -/
inductive FieldGadget where
  /-- `E3.Mul`, `MAdd`, `FoldPair`, `Inv`, `Horner`, `EqEval`, `EqTable`, `DotConst`, `TableAt`:
  E = F[X]/(X³ − 2) over Goldilocks (FlashVerify/Field). -/
  | e3
  /-- the `bytes` table and `AllBytes` range checks; `IsByte` cells (FlashVerify/Gadgets,
  Blake2b/Bytes). -/
  | bytes
  /-- the narrow `Word` (two 32-bit limbs), `Word.Ok`, limb packing (Narrow/GChip,
  Transcript/Draws `DrawL`). -/
  | word
  /-- canonical field words: `DrawL`/`DrawE`/`DrawF` (a word below `P` as one cell),
  `NonZero` (Transcript/Draw, Draws). -/
  | canonicalWord
  /-- `Trits32`, `Positions` (low bits of a word), `Work` (proof-of-work bit tests)
  (Transcript/DrawKinds, Positions, Draw). -/
  | bitsOfWord
  /-- BLAKE2b G, compression, the `blake2b_g`/`blake2b_f` chips and `byte_xor` (Blake2b, Narrow). -/
  | blake2b
  deriving DecidableEq, Repr

end FlashVerify.Contract
