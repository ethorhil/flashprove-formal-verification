/-
Transitive dependency listing of the Head lane's chunk soundness theorems (lead e0640d9).

Walks `getUsedConstants` of each root's type and value, transitively, and reports any constant whose
name marks an honest-direction lemma: `close_yes_of`, `YesFree`, a `_of_yes` suffix, an `Honest`
name component, or upstream's `heardBy_returns` (K6-D merge condition 3). Gadget `completeness` fields (part of every CLean circuit object) are counted
separately as information, not as hits.

Run: lake env lean tools/head_soundness_deps.lean
-/
import Lean
import FlashVerify.Lane.Head.K6Chunk
import FlashVerify.Lane.Head.K11Merge
import FlashVerify.Lane.Head.ExportK7
import FlashVerify.Lane.Head.RoundChannel.Check
import FlashVerify.Lane.Head.K6HearRow
import FlashVerify.Lane.Head.K11WireSound
import FlashVerify.Lane.Head.MerkleGrid.Check
import FlashVerify.Lane.Head.MerkleGrid.Ensemble
open Lean

/-- The last string component of a name, skipping numeric ones (no panic). -/
partial def lastStr : Name → String
  | .str _ s => s
  | .num p _ => lastStr p
  | .anonymous => ""

/-- Last-component patterns for chunk soundness roots. -/
def rootSuffixes : List String :=
  ["chunkSoundR", "soundness", "soundness_today", "soundness_today_merge", "merge_sound",
   "accepted_decide", "reply_bound", "ensemble_soundness", "exported_soundness",
   "reader_sound", "tree_sound", "k6_blockStep", "hear_sound", "chunkSoundR_hear", "hear_run",
   "soundness_today_wired", "tape_of", "chain_of_rows", "roundsSoundness", "tlSoundness",
   -- RC-2 stage 2a (MerkleGrid)
   "push", "pushOne", "opensOfOne", "bind", "unique", "reads", "join", "joinB", "rowOK_of",
   "slotSoundness", "rowSoundness", "opened_of_row", "opened13", "opened23",
   -- RC-2 stage 2b (MerkleGrid)
   "joinF", "joinFB", "ord_le", "ordSoundness", "treeBSoundness", "treeB_sound", "ens_opened",
   "opened13B", "opened23B", "k2_opened"]

/-- Namespaces holding Head chunk code. -/
def rootPrefixes : List Name :=
  [`FlashVerify.Lane.Head.K6Chunk, `FlashVerify.Lane.Head.K11Chunk,
   `FlashVerify.Lane.Head.K11Merge, `FlashVerify.Lane.Head.K7Chunk,
   `FlashVerify.Lane.Head.ExportK7, `FlashVerify.Lane.Head.RoundChannel,
   `FlashVerify.Lane.Head.K6Hear, `FlashVerify.Lane.Head.K11Wire,
   `FlashVerify.Lane.Head.MerkleGrid]

def isRoot (n : Name) : Bool :=
  rootPrefixes.any (·.isPrefixOf n) &&
    (let s := lastStr n
     rootSuffixes.contains s || s.endsWith "ChunkSpecR")

def isHonest (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "close_yes_of").length > 1 || (s.splitOn "YesFree").length > 1 ||
    (lastStr n).endsWith "_of_yes" || n.components.any (· == `Honest) ||
    lastStr n == "heardBy_returns"

def isCompleteness (n : Name) : Bool :=
  let s := (lastStr n).toLower
  (s.splitOn "completeness").length > 1

#eval show CoreM Unit from do
  let env ← getEnv
  let roots := env.constants.fold (init := #[]) fun acc n _ =>
    if !n.isInternal && isRoot n then acc.push n else acc
  let roots := roots.qsort (·.toString < ·.toString)
  IO.println s!"roots: {roots.size}"
  let mut totalHits := 0
  for r in roots do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[r]
    let mut hits : Array Name := #[]
    let mut compl := 0
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if isHonest n then hits := hits.push n
      if isCompleteness n then compl := compl + 1
      if let some ci := env.find? n then
        let used := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
        for m in used do
          unless seen.contains m do todo := todo.push m
    totalHits := totalHits + hits.size
    IO.println s!"{r}: closure {seen.size}, honest-direction hits {hits.size}, gadget-completeness names {compl}"
    for x in hits do IO.println s!"  HIT {x}"
  IO.println s!"TOTAL honest-direction hits: {totalHits}"
