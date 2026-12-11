import FlashVerify.Contract.Repr
import FlashVerify.Transcript.Draws
import FlashVerify.Narrow.Vertex

/-!
# The `canonicalWord` gadget: a prover-supplied 64-bit word is below `P`

`FieldGadget.canonicalWord` (`Contract/Repr.lean`) names this gadget; this file gives it a body and a
soundness lemma whose conclusion is `IsFieldWord` (hence `ColOk`), so those predicates have a
producer in conclusion position.

**Why the circuit must check it.** `Word (F P)` has `lo hi : F P`; typing alone bounds neither limb by
`2^32`, and even with both limbs below `2^32` the value reaches `2^64 - 1 > P`. The words of views and
columns are prover-supplied, so this is a check, not an assumption.

**Built from two gadgets that already exist, nothing new:**
- `Narrow.checkNormalized` (8 `bytes` lookups) — the eight byte cells are bytes, so the packed limbs
  are below `2^32`: `Word.Ok` (`Narrow.packV_ok`).
- `Transcript.Draws.DrawL` (1 witness cell, 1 constraint, no lookup) — sound for `Ok` limbs, its spec
  says `toU.toNat < P`; under `Ok` that is `value < P` (`Transcript.Query.toU_toNat_word`).

**`Ok` is established by constraints, not assumed.** `DrawL` has `Assumptions x _ := x.Ok`, so on
its own it gives a caller only `Ok → below P` (the `NzInv` pitfall). Here `CanonicalWord` and
`checkNormalized` both leave `FormalAssertion.Assumptions` at its default `True`: the byte lookups
give `Normalized` from the constraints alone, `packV_ok` turns that into `Ok` as a lemma, and only
then is `DrawL`'s soundness applied. So the spec below holds under no hypothesis on the input.
All three parts live in shared modules (`Narrow/GChip.lean`, `Transcript/Draws.lean`), none in a
lane's files.

Cost per word: 8 byte cells (the word's own input), 8 byte lookups, 1 witness cell, 1 constraint.
Instances (the reader's draws, Prox's open circuits) are per circuit and are not here.
-/

namespace FlashVerify.Contract

open FlashVerify.Narrow (Word packV pack checkNormalized packV_ok eval_pack)
open FlashVerify.Transcript.Draws (DrawL DrawLSpec)

/-- `IsFieldWord` is `Ok` plus the `DrawL` test. -/
theorem isFieldWord_iff (x : Word (F P)) : IsFieldWord x ↔ x.Ok ∧ x.toU.toNat < P := by
  constructor
  · rintro ⟨hok, hlt⟩
    refine ⟨hok, ?_⟩
    rw [FlashVerify.Transcript.Query.toU_toNat_word hok]; exact hlt
  · rintro ⟨hok, hlt⟩
    refine ⟨hok, ?_⟩
    rw [FlashVerify.Transcript.Query.toU_toNat_word hok] at hlt; exact hlt

/-- **Soundness in spec form**: `Ok` limbs and `DrawL`'s spec give `IsFieldWord`. -/
theorem isFieldWord_of_drawL {x : Word (F P)} {y : F P} (hok : x.Ok) (h : DrawLSpec x y) :
    IsFieldWord x :=
  (isFieldWord_iff x).2 ⟨hok, h.1⟩

/-- `ColOk` from a flag and the per-word specs. -/
theorem colOk_of_drawL {W : ℕ} (c : ColCells W (F P)) (hf : IsFlag c.present)
    (hw : ∀ i : Fin W, c.words[i].Ok ∧ ∃ y, DrawLSpec c.words[i] y) : ColOk c :=
  ⟨hf, fun i => by
    obtain ⟨hok, y, hy⟩ := hw i
    exact isFieldWord_of_drawL hok hy⟩

def canonicalWordMain (w : Var U64 (F P)) : Circuit (F P) Unit := do
  checkNormalized w
  let _ ← DrawL (pack w)

/-- **The `canonicalWord` gadget**: a word given as eight byte cells is a byte word whose packed
limb word is below `P`. -/
def CanonicalWord : FormalAssertion (F P) U64 where
  main := canonicalWordMain
  Spec w := w.Normalized ∧ IsFieldWord (packV w)
  soundness := by
    circuit_proof_start [canonicalWordMain, checkNormalized, DrawL]
    obtain ⟨hn, hd⟩ := h_holds
    rw [eval_pack, h_input] at hd
    have hok := (packV_ok hn).1
    exact ⟨hn, isFieldWord_of_drawL hok (hd hok)⟩
  completeness := by
    circuit_proof_start [canonicalWordMain, checkNormalized, DrawL]
    obtain ⟨hn, hf⟩ := h_spec
    obtain ⟨hok, hlt⟩ := (isFieldWord_iff _).1 hf
    rw [eval_pack, h_input]
    exact ⟨hn, ⟨hok, hlt⟩⟩

/-! ## The same check on a limb word (the readers' cell form)

Readers hold words as limb `Word` cells, not byte cells. `Narrow.DWord.circuit` witnesses the eight
bytes, range-checks them and ties them to the limbs (spec `d.Normalized ∧ packV d = w`, unconditional),
which gives `w.Ok`; then `DrawL` on the limb word gives `< P`. Same cost as `CanonicalWord`: 8 byte
cells, 8 lookups, 1 cell, 1 constraint (plus DWord's 2 limb ties). The pattern K6/K11's wired readers
already use. -/

def canonicalWordLMain (w : Var Word (F P)) : Circuit (F P) Unit := do
  let _ ← FlashVerify.Narrow.DWord.circuit w
  let _ ← DrawL w

/-- **`canonicalWord` on a limb word**: the word is a field word (`Ok` and below `P`). -/
def CanonicalWordL : FormalAssertion (F P) Word where
  main := canonicalWordLMain
  Spec w := IsFieldWord w
  soundness := by
    circuit_proof_start [canonicalWordLMain, FlashVerify.Narrow.DWord.circuit, DrawL]
    obtain ⟨⟨hn, hp⟩, hd⟩ := h_holds
    have hok : (⟨input_lo, input_hi⟩ : Word (F P)).Ok := by rw [← hp]; exact (packV_ok hn).1
    exact isFieldWord_of_drawL hok (hd hok)
  completeness := by
    circuit_proof_start [canonicalWordLMain, FlashVerify.Narrow.DWord.circuit, DrawL]
    obtain ⟨hok, hlt⟩ := (isFieldWord_iff _).1 h_spec
    exact ⟨hok, hok, hlt⟩

end FlashVerify.Contract
