import FlashVerify.Lane.Head.MerkleGrid.RowCircuit
import FlashVerify.Lane.Head.RoundChannel.Check

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# RC-2, stage 2a: a grid row against RC-1's tree reader, and the measured cells

Card RC-2 stage 2a (Head lane).

* `opened_of_row`: RC-1's `tree` reader (`TreeReader`) whose slot rows and set check hold, and a
  `SlotRowGadget` row whose circuit spec holds and which pushes (`mult ≠ 0`), with the reader's pulled
  message equal to the row's pushed one (what the forest channel's balance gives a puller), end in
  the reader's `SlotsOK` and `TreeOpened`, whose forest guarantee now comes from the row's hashes
  (through `push`), not from a `LeafG.none` gap.
* `opened13`, `opened23`: the same with one slot per row (route B's default), one tree, depth 13
  and 23 (Prox: real K12 CS/BASE depths), with this lane's `gadget`.
* `cells13`, `cells23`, `slotCells13`, `slotCells23`: the measured cell counts (`ProvableType.size`).
-/

namespace FlashVerify.Lane.Head.MerkleGrid

open FlashVerify.Contract
open FlashVerify.Lane.Head.RoundChannel (TreeReader SlotsOK TreeOpened TIn SlotSpec PermOK permIn tree
  baOf)
open FlashVerify.Transcript.Call (wordsBA)

/-- **A grid row backs a tree reader.** -/
theorem opened_of_row (sh : Fmt.Shape) (s8 key nb N : ℕ) [NeZero N] (sw : Vector UInt64 4)
    (cv : Vector UInt8 32) (h4 : 4 ≤ Leaf.L sh.W s8) (h64 : 8 * Leaf.L sh.W s8 < 2 ^ 64)
    (ha : sh.a < 32) (hN : N < P) (han : sh.a ≤ nb) (hnb : 2 ^ nb < P) (hA : 2 ^ (sh.a + 1) < P)
    (hkey : key < P) (t : TIn sh.W s8 sh.a nb N (F P))
    (hsl : ∀ j, SlotSpec sh s8 key sw (RoundChannel.slotIn t j))
    (hpm : PermOK sh.W N sh.a nb (permIn t))
    (G : SlotRowGadget N sh.a 1 sh.a) (r : SlotRow N sh.a 1 sh.a (F P)) (data : ProverData (F P))
    (hG : G.circuit.Spec r () data) (hm : r.mult ≠ 0)
    (hbal : (tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).msgOf t = r.treeMsg) :
    SlotsOK key sh.a ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).possOf t)
        ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).slotsOf t).toList ∧
      TreeOpened (baOf cv) (wordsBA sw.toList)
        ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).rootIn t) sh
        ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).slotsOf t)
        ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).saltsOf t)
        ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).msgOf t) := by
  have hF : ForestGTP sh.a ((tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).msgOf t) := by
    rw [hbal]
    exact push N sh.a 1 sh.a r le_rfl (G.sound r () data hG) hm
  exact (tree sh s8 key nb N sw cv h4 h64 ha hN han hnb hA hkey).sound t () data ⟨hsl, hpm, hF⟩

/-! ## One slot per row at real depths (13 and 23) -/

/-- A K12-like tree of depth 13 (3 words per leaf). -/
def sh13 : Fmt.Shape := { a := 13, W := 3, tree := 0 }

/-- A K12 CS tree of depth 23 (Prox: N up to 219 at depth 23). -/
def sh23 : Fmt.Shape := { a := 23, W := 3, tree := 0 }

theorem pow13 : 2 ^ 13 < P := by rw [RoundChannel.P_eq]; norm_num
theorem pow23 : 2 ^ 23 < P := by rw [RoundChannel.P_eq]; norm_num
theorem one_lt_P : 1 < P := by rw [RoundChannel.P_eq]; norm_num

/-- The grid row's gadget, one slot, one tree, depth 13. -/
def g13 : SlotRowGadget 1 13 1 13 := gadget 1 13 1 13 pow13 one_lt_P le_rfl

/-- The grid row's gadget, one slot, one tree, depth 23. -/
def g23 : SlotRowGadget 1 23 1 23 := gadget 1 23 1 23 pow23 one_lt_P le_rfl

/-- **Depth 13, one slot per row.** A one-slot tree reader backed by one grid row. -/
theorem opened13 (sw : Vector UInt64 4) (cv : Vector UInt8 32) (t : TIn 3 2 13 13 1 (F P))
    (hsl : ∀ j, SlotSpec sh13 2 0 sw (RoundChannel.slotIn t j)) (hpm : PermOK 3 1 13 13 (permIn t))
    (r : SlotRow 1 13 1 13 (F P)) (data : ProverData (F P)) (hG : g13.circuit.Spec r () data)
    (hm : r.mult ≠ 0)
    (hbal : RoundChannel.omsg (RoundChannel.cfgF cv) t = r.treeMsg) :
    TreeOpened (baOf cv) (wordsBA sw.toList) (digestOf t.root) sh13 t.slots
      (fun j => wordsBA ((t.salts[j]).toList.map wordOf)) (RoundChannel.omsg (RoundChannel.cfgF cv) t) :=
  (opened_of_row sh13 2 0 13 1 sw cv (by decide) (by decide) (by decide) one_lt_P le_rfl pow13
    (by rw [RoundChannel.P_eq]; simp only [sh13]; norm_num) (by rw [RoundChannel.P_eq]; norm_num) t
    hsl hpm g13 r data hG hm hbal).2

/-- **Depth 23, one slot per row.** -/
theorem opened23 (sw : Vector UInt64 4) (cv : Vector UInt8 32) (t : TIn 3 2 23 23 1 (F P))
    (hsl : ∀ j, SlotSpec sh23 2 0 sw (RoundChannel.slotIn t j)) (hpm : PermOK 3 1 23 23 (permIn t))
    (r : SlotRow 1 23 1 23 (F P)) (data : ProverData (F P)) (hG : g23.circuit.Spec r () data)
    (hm : r.mult ≠ 0)
    (hbal : RoundChannel.omsg (RoundChannel.cfgF cv) t = r.treeMsg) :
    TreeOpened (baOf cv) (wordsBA sw.toList) (digestOf t.root) sh23 t.slots
      (fun j => wordsBA ((t.salts[j]).toList.map wordOf)) (RoundChannel.omsg (RoundChannel.cfgF cv) t) :=
  (opened_of_row sh23 2 0 23 1 sw cv (by decide) (by decide) (by decide) one_lt_P le_rfl pow23
    (by rw [RoundChannel.P_eq]; simp only [sh23]; norm_num) (by rw [RoundChannel.P_eq]; norm_num) t
    hsl hpm g23 r data hG hm hbal).2

/-! ## Measured cells

Per slot and level: sibling 32 + parent 32 + bit 1 + link 1 + inverse 1 = **67** (the stage-1
estimate). Per slot once: the leaf 32, the bits `a`, links and inverses above the depth `2 (a - d)`,
`sel` (`T`), `mults` 1. Per row: `cfg` 32, roots `32 T`, `en`, `mult`. No cursor since 2b (it was
`a + 32 + 64 d + 1` cells: 878 at depth 13, 1528 at depth 23). -/

/-- One slot at depth 13. -/
theorem slotCells13 : ProvableType.size (Slot 13 13) = 877 := rfl

/-- One slot at depth 23. -/
theorem slotCells23 : ProvableType.size (Slot 23 23) = 1527 := rfl

/-- A one-slot row at depth 13: 971 cells (74.7 per level; 1849 with the cursor, before 2b). -/
theorem cells13 : ProvableType.size (SlotRow 1 13 1 13) = 971 := rfl

/-- A one-slot row at depth 23: 1641 cells (71.3 per level; 3169 with the cursor, before 2b). -/
theorem cells23 : ProvableType.size (SlotRow 1 23 1 23) = 1641 := rfl

end FlashVerify.Lane.Head.MerkleGrid
