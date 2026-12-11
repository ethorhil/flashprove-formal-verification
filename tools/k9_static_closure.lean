import FlashVerify.Lane.Batch.K9WeightedProgram
import Lean

/-! Bounded by the caller's runner. Checks types, opaque bodies and constructor dependencies.
The complete sorted listing is retained beside the progress file when requested.
-/

open Lean Elab Command

namespace K9StaticClosure

def flagged (n : Name) : Bool :=
  let s := n.toString
  (s.splitOn "close_yes_of").length > 1 || (s.splitOn "YesFree").length > 1 ||
    (s.splitOn "_of_yes").length > 1 || n.components.any (· == `Honest)

def deps (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++
    (match ci.value? (allowOpaque := true) with | some e => e.getUsedConstants | none => #[]) ++
    (match ci with | .inductInfo i => i.ctors.toArray | .ctorInfo i => #[i.induct] | _ => #[])

def roots : List Name := [``FlashVerify.Lane.Batch.K9StaticUpdates.soundness,
  ``FlashVerify.Lane.Batch.K9StaticUpdates.completeness,
  ``FlashVerify.Lane.Batch.K9StaticUpdates.word_effect,
  ``FlashVerify.Lane.Batch.K9StaticUpdates.localLength,
  ``FlashVerify.Lane.Batch.K9StaticProgram.ops_eval,
  ``FlashVerify.Lane.Batch.K9StaticProgram.soundness,
  ``FlashVerify.Lane.Batch.K9StaticProgram.completeness,
  ``FlashVerify.Lane.Batch.K9StaticProgram.localLength,
  ``FlashVerify.Lane.Batch.K9StaticProgram.inputWidth,
  ``FlashVerify.Lane.Batch.K9StaticPowers.soundness,
  ``FlashVerify.Lane.Batch.K9StaticPowers.completeness,
  ``FlashVerify.Lane.Batch.K9StaticPowers.localLength,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.soundness,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.completeness,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.weight_word,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.power_row,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.word_effect,
  ``FlashVerify.Lane.Batch.K9WeightedProgram.localLength]

def walk (env : Environment) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut stack := roots.toArray
  let stderr ← IO.getStderr
  let progress ← match (← IO.getEnv "K9_CLOSURE_PROGRESS") with
    | some p => some <$> IO.FS.Handle.mk p .write
    | none => pure none
  let emit (s : String) : IO Unit := do
    stderr.putStrLn s
    stderr.flush
    if let some h := progress then
      h.putStrLn s
      h.flush
  emit s!"K9 static closure start: {roots}"
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if seen.size ≤ 5 || seen.size % 250 == 0 then
      emit s!"K9 static closure progress: {seen.size}; pending {stack.size}; {n}"
    if let some ci := env.find? n then
      for dep in deps ci do
        if !seen.contains dep then stack := stack.push dep
  emit s!"K9 static closure traversal complete: {seen.size}"
  if let some p ← IO.getEnv "K9_CLOSURE_PROGRESS" then
    IO.FS.writeFile (p ++ ".listing")
      (String.intercalate "\n" (seen.toList.map Name.toString |>.mergeSort (· ≤ ·)) ++ "\n")
  return seen

end K9StaticClosure

#eval show CommandElabM Unit from do
  let all ← K9StaticClosure.walk (← getEnv)
  let bad := all.toList.filter K9StaticClosure.flagged
  logInfo m!"K9 static closure: roots={K9StaticClosure.roots.length}; constants={all.size}; flagged={bad.length}\n{bad}"
  unless bad.isEmpty do throwError "Forbidden K9 static dependency"
