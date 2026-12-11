-- Imported from Codex 4.6 prep (build server codex/4-6-lanes @ 9a6362d, Job1/LinkEntries.lean).
import FlashVerify.Census.Link
set_option autoImplicit false
set_option maxRecDepth 100000
namespace FlashVerify.Lane.Prep.Kinds
/-- Exact round entries on the actual typed link blocks, in block order. -/
def linkEntryBlocks : List (List Fmt.Entry) := [
  [],
  [⟨"LINK point", 1, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0⟩],
  [⟨"SEND seed", 1, 0, 32, 1, 0, 30, 1, 0, 0, 0, 0⟩, ⟨"SEND answer", 1, 0, 48, 0, 2, 0, 0, 0, 0, 0, 0⟩],
  [],
  [⟨"LINK", 1, 32, 0, 0, 0, 0, 0, 124, 32, 0, 0⟩],
  [⟨"LINK phi", 1, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0⟩],
  [⟨"BAT", 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 129⟩, ⟨"FOLD epsilon", 1, 0, 24, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"SEND seed", 1, 0, 32, 1, 0, 24, 1, 0, 0, 0, 0⟩, ⟨"CS", 1, 32, 24, 0, 1, 1, 0, 97, 24, 0, 293⟩, ⟨"FOLD epsilon", 1, 0, 24, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"SEND seed", 1, 0, 32, 1, 0, 19, 1, 0, 0, 0, 0⟩, ⟨"CS", 1, 32, 24, 0, 1, 1, 0, 49, 21, 0, 149⟩, ⟨"FOLD epsilon", 1, 0, 24, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"SEND seed", 1, 0, 32, 1, 0, 15, 1, 0, 0, 0, 0⟩, ⟨"CS", 1, 32, 24, 0, 1, 1, 0, 49, 17, 0, 149⟩, ⟨"FOLD epsilon", 1, 0, 24, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"FOLD round", 1, 0, 48, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"SEND seed", 1, 0, 32, 1, 0, 11, 1, 0, 0, 0, 0⟩, ⟨"CS", 1, 32, 24, 0, 1, 1, 0, 50, 13, 0, 152⟩, ⟨"BASE lambda", 1, 0, 24, 0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨"BASE", 1, 32, 26496, 0, 0, 0, 0, 40, 14, 0, 0⟩],
  []]
theorem link_entry_blocks :
    FlashVerify.Census.linkBlocks.map (fun b => b.rounds.map (·.entry)) = linkEntryBlocks := by
  decide +kernel
end FlashVerify.Lane.Prep.Kinds
