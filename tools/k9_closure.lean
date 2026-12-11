import FlashVerify.Lane.Batch.K9CarrySteps
import FlashVerify.Lane.Batch.K9GuardRows
import FlashVerify.Lane.Batch.K9DrawChecks
import FlashVerify.Lane.Batch.K9CheckedDraw
import FlashVerify.Lane.Batch.K9GuardAdds
import FlashVerify.Lane.Batch.K9ClosureOptions
import FlashVerify.Lane.Batch.K9SourceViews
import FlashVerify.Lane.Batch.K9WordEffects
import FlashVerify.Lane.Batch.K9PhysicalSources
import FlashVerify.Lane.Batch.K9UpdateFold
import FlashVerify.Lane.Batch.K9PhysicalAdds
import FlashVerify.Lane.Batch.K9SourceUpdate

/-! Lead's used-constant closure check, following tools/k10_closure.lean. These are component
theorems, not a chunk soundness theorem. Types, opaque values and constructors are included. -/

open Lean Elab Command

-- Use `-Dk9ClosureGroup=addList` (or adds/core/new/physical/all). The option's initializer lives
-- in a compiled imported module, not in this #eval driver.
-- Optional K9_CLOSURE_PROGRESS names a progress file that #eval cannot buffer.

namespace K9Closure

def hasSub (s p : String) : Bool := (s.splitOn p).length > 1

def flagged (n : Name) : Bool :=
  let s := n.toString
  hasSub s "close_yes_of" || hasSub s "YesFree" || hasSub s "_of_yes" ||
    n.components.any (· == `Honest)

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def deps (ci : ConstantInfo) : Array Name :=
  let a := ci.type.getUsedConstants
  let b := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let c := match ci with
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | _ => #[]
  a ++ b ++ c

def closure (env : Environment) (roots : List Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots.toArray
  let out ← IO.getStderr
  let progress : Option IO.FS.Handle ← match (← IO.getEnv "K9_CLOSURE_PROGRESS") with
    | some path => some <$> IO.FS.Handle.mk path .write
    | none => pure none
  let emit (line : String) : IO Unit := do
    out.putStrLn line
    out.flush
    if let some file := progress then
      file.putStrLn line
      file.flush
  emit s!"K9 closure start: {roots}"
  let mut count := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    count := count + 1
    if count ≤ 5 || count % 250 == 0 then
      emit s!"K9 closure progress: {count} constants, pending {stack.size}, visiting {n}"
    if let some ci := env.find? n then
      for m in deps ci do
        if !seen.contains m then stack := stack.push m
  emit s!"K9 closure traversal complete: {count} constants"
  return seen

end K9Closure

open K9Closure in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let coreRoots := [``FlashVerify.Lane.Batch.K9Carry.draw_step,
    ``FlashVerify.Lane.Batch.K9Carry.transport,
    ``FlashVerify.Lane.Batch.K9CarrySteps.batch_step,
    ``FlashVerify.Lane.Batch.K9CarrySteps.door_step,
    ``FlashVerify.Lane.Batch.K9GuardRows.claimFits_of_rows,
    ``FlashVerify.Lane.Batch.K9GuardRows.next_iff,
    ``FlashVerify.Lane.Batch.K9GuardRows.entry_iff,
    ``FlashVerify.Lane.Batch.K9GuardRows.run_iff,
    ``FlashVerify.Lane.Batch.K9DrawChecks.moment_flag,
    ``FlashVerify.Lane.Batch.K9DrawChecks.ledger_flag,
    ``FlashVerify.Lane.Batch.K9CheckedDraw.draw_sound]
  let newRoots := [``FlashVerify.Lane.Batch.K9SourceViews.moment_read,
    ``FlashVerify.Lane.Batch.K9SourceViews.ledger_read,
    ``FlashVerify.Lane.Batch.K9SourceViews.next_read,
    ``FlashVerify.Lane.Batch.K9SourceViews.entry_read,
    ``FlashVerify.Lane.Batch.K9SourceViews.run_read,
    ``FlashVerify.Lane.Batch.K9WordRows.update_words,
    ``FlashVerify.Lane.Batch.K9WordRows.update_soundness,
    ``FlashVerify.Lane.Batch.K9WordEffects.weight_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.run_factor_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.slot_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.column_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.constant_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.mark_words,
    ``FlashVerify.Lane.Batch.K9WordEffects.counter_next,
    ``FlashVerify.Lane.Batch.K9WordEffects.sequence_words]
  let group := (← getOptions).get `k9ClosureGroup ("core" : String)
  let physicalRoots := [``FlashVerify.Lane.Batch.K9NestedWords.Program.sound,
    ``FlashVerify.Lane.Batch.K9NestedWords.Program.exact,
    ``FlashVerify.Lane.Batch.K9NestedWords.One.frame,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.update_of_read,
    ``FlashVerify.Lane.Batch.K9RunZero.branch_word,
    ``FlashVerify.Lane.Batch.K9RunZero.branch_soundness,
    ``FlashVerify.Lane.Batch.K9UpdateFold.soundness,
    ``FlashVerify.Lane.Batch.K9PhysicalAdds.addList,
    ``FlashVerify.Lane.Batch.K9PhysicalAdds.batch_step,
    ``FlashVerify.Lane.Batch.K9SourceUpdate.exact,
    ``FlashVerify.Lane.Batch.K9SourceUpdate.soundness,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.constant_source,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.theta_source,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.slot_source,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.entry_source,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.run_source,
    ``FlashVerify.Lane.Batch.K9PhysicalSources.marks_source,
    ``FlashVerify.Lane.Batch.K9RunZero.completeness,
    ``FlashVerify.Lane.Batch.K9RunZero.branch_completeness,
    ``FlashVerify.Lane.Batch.K9UpdateFold.completeness,
    ``FlashVerify.Lane.Batch.K9SourceUpdate.completeness]
  unless ["core", "addList", "adds", "new", "physical", "all"].contains group do
    throwError "Unknown K9 closure group: {group}"
  let roots := match group with
    | "addList" => [``FlashVerify.Lane.Batch.K9GuardAdds.addList]
    | "adds" => [``FlashVerify.Lane.Batch.K9GuardAdds.adds]
    | "new" => newRoots
    | "physical" => physicalRoots
    | "all" => coreRoots ++ [``FlashVerify.Lane.Batch.K9GuardAdds.addList,
        ``FlashVerify.Lane.Batch.K9GuardAdds.adds] ++ newRoots ++ physicalRoots
    | _ => coreRoots
  let all ← closure env roots
  let marked := (all.toList.filter flagged).toArray.qsort (fun a b => a.toString < b.toString)
  let rows := marked.map fun n =>
    let k := match env.find? n with | some ci => kindOf ci | none => "?"
    s!"{k} {n}"
  let thms := rows.filter (·.startsWith "theorem ")
  logInfo m!"K9 component closure ({group}): {all.size} constants; flagged {marked.size} \
    (theorems {thms.size}, others {marked.size - thms.size})\n{String.intercalate "\n" rows.toList}"
