import FlashVerify.Arm.SpellAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Arm ties, W-HCHK-5: the file's stored leaves are the checked zip's table leaves

**`hst` is DELETED BY CONSTRUCTION.** `SpellAt.checksE_spell` had to assume
`hst : ∀ l ∈ st, ∃ i, (Want.table i l.pos, l) ∈ wants.zip ls`, because the file's stored openings
(`extOf a cfg st`) were read from the witness field `ArmWit.stored`, a field separate from the
leaves `ls` that `opensOK` checks against the slot plan; no circuit check tied the two. This file
builds the stored list FROM the checked zip instead:

* `storedOf (wants.zip ls)` — the leaves of the zip's table wants, in the zip's (= the slot
  plan's, `slotPlan`'s `d.stored.flatMap …` part) order; a table want `.table i x` contributes its
  leaf `l` when `x = l.pos`.
* `hst_of_storedOf` — every leaf of `storedOf z` is the zip leaf of a table want at its own
  position: exactly `hst`, proved, for every `z`. So `hst` is not assumed anywhere below; it is
  gone because the stored list is a derived value, and a change that breaks the tie breaks this
  proof, not a check that could be dropped.
* `mem_storedOf` — the converse: every zip pair `(.table i l.pos, l)` puts `l` into `storedOf`.
* `checksE_spell_storedOf` — `SpellAt.checksE_spell` at `st := storedOf (wants.zip ls)`, with no
  `hst` premise: every stored check of h3's forests spells a stored leaf that passed its slot
  (`slotOK`), with `LeafDom` and `SpellsAt`.

**The position filter `x = l.pos`.** `slotOK` does not compare a leaf's `pos` with the want's
place `x`, so a run may pair `.table i x` with a leaf at another position. Such a leaf is left
out of the file's stored list, so every stored opening the file has comes from a kept leaf, which
`opensOK` checked. Nothing is assumed about the dropped pairs. (For a run whose
leaves sit at their wants' places, `mem_storedOf` keeps every table leaf.)

**`ArmWit.stored` is gone.** `ArmWit` carries the opened leaves `w.leaves` instead, and
`ArmWit.ext D wants w` is `extOf D.a w.cfg (storedOf (wants.zip w.leaves))` (`StepDuty.lean`), so the
arm step's file equation already reads at the derived list that `checksE_spell_storedOf` is stated
over. The definitions of `storedOf` / `tableLeaf` moved to `StepDuty.lean` (same full names
`FlashVerify.Arm.StoredZip.storedOf` / `.tableLeaf`) to avoid an import cycle.

**Remaining premises**, as in `SpellAt.checksE_spell` minus `hst`: `hB` (b) h3's stored value;
`hπ` (b) the file equation, now at `extOf D.a cfg (storedOf (wants.zip ls))`; `hW` (c) the slot
plan's slots are the wants' slots (two-part: decided at the stored plan by `RoundSlots`, a named
hypothesis at an abstract plan); `hL` (a) `opensOK`; `hshape` (c)/(b) `TableSlotShape`; `hsb` (c)
the stored slots' salt bytes are `sb`; `hcfg` (b) `cfg = c`; `hcl` (a) `LeafClauses`, the
witness-format refusals.
-/

namespace FlashVerify.Arm
open Rom TypedOracleCompiler.Iop TypedOracleCompiler.Joined TypedOracleCompiler.Joined.K
  TypedOracleCompiler.Compile.Batch
open _root_.Compile hiding ON
open _root_.Iop hiding BatchProtocol GrW WireRB RoundsQueryLayout ProtocolQueryLayout QueryLayout
open _root_.Run _root_.Run.PQ _root_.Compile.Joined
open OnBytes.Maker OnBytes.Maker.Page
open FlashVerify.Contract (OpenedLeaf)
open FlashVerify.Arm.Checks (LeafDom SpellsAt)

namespace StoredZip

-- `tableLeaf` and `storedOf` are defined once, in `StepDuty.lean` (same names,
-- `FlashVerify.Arm.StoredZip.*`), which this file reaches through `SpellAt`.

theorem tableLeaf_some : ∀ {wl : Want × OpenedLeaf} {l : OpenedLeaf},
    tableLeaf wl = some l → ∃ i, wl = (Want.table i l.pos, l)
  | (.table i x, l'), l, h => by
    simp only [tableLeaf] at h
    split_ifs at h with hx
    cases h
    subst hx
    exact ⟨i, rfl⟩
  | (.tree _ _, _), _, h => by simp [tableLeaf] at h

/-- **`hst` by construction**: every leaf of `storedOf z` is the zip leaf of a table want at the
leaf's own position. -/
theorem hst_of_storedOf (z : List (Want × OpenedLeaf)) :
    ∀ l ∈ storedOf z, ∃ i, (Want.table i l.pos, l) ∈ z := by
  intro l hl
  obtain ⟨wl, hm, he⟩ := List.mem_filterMap.1 hl
  obtain ⟨i, rfl⟩ := tableLeaf_some he
  exact ⟨i, hm⟩

/-- The converse: a table want's leaf at the want's place is in `storedOf`. -/
theorem mem_storedOf {z : List (Want × OpenedLeaf)} {i : ℕ} {l : OpenedLeaf}
    (h : (Want.table i l.pos, l) ∈ z) : l ∈ storedOf z :=
  List.mem_filterMap.2 ⟨_, h, by simp [tableLeaf]⟩

section Stored
variable (sb : ℕ) (c : ByteArray) {TF TJ T3 Xi : Type} (C : CK) (D : WholeD) (tF : TF) (tJ : TJ)
  (t3 : T3) (silent : Xi → TF → TJ → T3 → Bool) (run : Xi → View → View → View → Bool)
  (π : OneProtocolProof 256 (wholeDesc C D tF tJ t3 silent run).batch)

/-- **Every stored check spells a checked stored leaf, with no `hst`.** `SpellAt.checksE_spell`
for the file built from `storedOf (wants.zip ls)` (`hπ`, (b) the file equation): every forest of
h3's stored value has depth `D.a`, and every check `e` has tree number `0`, root
`cms.getD 0 default`, and a leaf `l` that is the zip's leaf of a table want `.table i l.pos`,
passes that want's slot (`slotOK`), satisfies `LeafDom`, and is spelled by the check's leaf input
(`SpellsAt`), with `l.pos = e.2.j` and the check's path `l`'s. `hst` is DELETED BY CONSTRUCTION
(`hst_of_storedOf`). Remaining premises: `hB` (b), `hπ` (b), `hW` (c), `hL` (a), `hshape` (c)/(b),
`hsb` (c), `hcfg` (b), `hcl` (a), as in the module docstring. -/
theorem checksE_spell_storedOf {I X' : Type} {L : BatchProtocolWithLeafBody I X'}
    (bits : Body L → List Bool) (cd : StrCode (ℕ × List UInt64)) (emb : SgX → Body L)
    (hemb : ∀ y, bits (emb y) = TypedOracleCompiler.Strings.embX D.a sb cd y)
    (cms : List (Dig 256)) (rd : List (oneExternalString (2 ^ D.a) SgX).Pos)
    (B : List (Forest 256 L))
    (hB : forestExtL (wlOne D.a) emb cms π.ext rd = some B)
    (pF : TF) (pJ : TJ) (p3 : T3) (tabs : List (ℕ × List (ℕ × Row3))) (cfg : ByteArray)
    (salt : ByteArray) (path : List ByteArray) (r : OnBytes.Proof.TailRead)
    (X : BCtx) (slotFor : Want → Slot) (wants : List Want) (plan : List Slot)
    (ls : List OpenedLeaf)
    (hπ : toBPrfW C D tF tJ t3 silent run pF pJ p3 tabs
      (extOf D.a cfg (storedOf (wants.zip ls))) salt path r = some π)
    (hW : List.Forall₂ (SlotTo X slotFor) wants plan)
    (hL : List.Forall₂ (fun p l => slotOK X p l = true) plan ls)
    (hshape : SpellAt.TableSlotShape D.a cfg slotFor)
    (hsb : ∀ i x, (slotFor (.table i x)).saltB = sb)
    (hcfg : cfg = c)
    (hcl : ∀ i x l, (Want.table i x, l) ∈ wants.zip ls →
      SpellAt.LeafClauses (slotFor (.table i x)) l) :
    ∀ F ∈ B, F.depth = D.a ∧ ∀ e ∈ F.cs, e.1 = 0 ∧ e.2.root = cms.getD 0 default ∧
      e.2.depth = F.depth ∧ ∃ i l, (Want.table i l.pos, l) ∈ wants.zip ls ∧
      slotOK X (slotFor (.table i l.pos)) l = true ∧ LeafDom (slotFor (.table i l.pos)) l ∧
      SpellsAt sb c (slotFor (.table i l.pos)) l (bits e.2.inp.body) e.2.inp.salt ∧
      l.pos = e.2.j ∧ e.2.path = l.path.map bytesToDig :=
  SpellAt.checksE_spell sb c C D tF tJ t3 silent run π bits cd emb hemb cms rd B hB pF pJ p3 tabs
    cfg (storedOf (wants.zip ls)) salt path r hπ X slotFor wants plan ls hW hL
    (hst_of_storedOf (wants.zip ls)) hshape hsb hcfg hcl

end Stored

end StoredZip

end FlashVerify.Arm

