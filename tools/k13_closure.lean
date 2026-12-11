import FlashVerify.Lane.Batch.K13Export
import FlashVerify.Lane.Batch.K13Statement
import FlashVerify.Lane.Batch.K13Alloc
import FlashVerify.Lane.Batch.K13Tables
import FlashVerify.Lane.Batch.K13RowClauses
import FlashVerify.Lane.Batch.K13TableRead
import FlashVerify.Lane.Batch.K13ArmRead
import FlashVerify.Lane.Batch.K13EvalShape

/-!
Transitive type/value/constructor closure, following `tools/k10_closure.lean`.
The K13 VM/export roots are still conditional on a PairRow and ensemble; a
clean listing does not instantiate either. Imports alone are not dependencies.
Run with `lake env lean tools/k13_closure.lean` after the targeted build.
-/

open Lean Elab Command

namespace K13Closure

def hasSub (s p : String) : Bool := (s.splitOn p).length > 1

def isFlagged (n : Name) : Bool :=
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

def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots.toArray
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in deps ci do
        if !seen.contains m then stack := stack.push m
  return seen

end K13Closure

open K13Closure in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut reports : Array String := #[]
  for root in [``FlashVerify.Lane.Batch.K13Chunk.chunkSoundR,
      ``FlashVerify.Lane.Batch.K13Chunk.kind,
      ``FlashVerify.Lane.Batch.K13Chunk.proof_stepOK,
      ``FlashVerify.Lane.Batch.K13Chunk.key_stepOK,
      ``FlashVerify.Lane.Batch.K13Export.exported_soundness,
      ``FlashVerify.Lane.Batch.K13Statement.newGroup_read,
      ``FlashVerify.Lane.Batch.K13Statement.takeMask_read,
      ``FlashVerify.Lane.Batch.K13Statement.join_read,
      ``FlashVerify.Lane.Batch.K13Statement.rows_read,
      ``FlashVerify.Lane.Batch.K13Alloc.takeMasks_read,
      ``FlashVerify.Lane.Batch.K13Alloc.hitCircuit,
      ``FlashVerify.Lane.Batch.K13Alloc.skipCircuit,
      ``FlashVerify.Lane.Batch.K13Tables.pileComponent,
      ``FlashVerify.Lane.Batch.K13Tables.pscComponent,
      ``FlashVerify.Lane.Batch.K13Tables.hideComponent,
      ``FlashVerify.Lane.Batch.K13Core.proof,
      ``FlashVerify.Lane.Batch.K13Core.key,
      ``FlashVerify.Lane.Batch.K13Core.proof_decode,
      ``FlashVerify.Lane.Batch.K13Core.proof_transport,
      ``FlashVerify.Lane.Batch.K13ArmRead.rel,
      ``FlashVerify.Lane.Batch.K13ArmRead.rounds,
      ``FlashVerify.Lane.Batch.K13ArmRead.transport,
      ``FlashVerify.Lane.Batch.K13RowClauses.padsCircuit,
      ``FlashVerify.Lane.Batch.K13RowClauses.rowL_checked,
      ``FlashVerify.Lane.Batch.K13RowClauses.rowL_carried,
      ``FlashVerify.Lane.Batch.K13TableRead.authenticated_target,
      ``FlashVerify.Lane.Batch.K13TableRead.psc_chain,
      ``FlashVerify.Lane.Batch.K13TableRead.HideRun.exact,
      ``FlashVerify.Lane.Batch.K13TableRead.AllocRead.exec,
      ``FlashVerify.Lane.Batch.K13TableRead.searchComponent,
      ``FlashVerify.Lane.Batch.K13Cost.old_over_budget,
      ``FlashVerify.Lane.Batch.K13ValueCore.base,
      ``FlashVerify.Lane.Batch.K13ValueCore.proof,
      ``FlashVerify.Lane.Batch.K13ValueCore.key,
      ``FlashVerify.Lane.Batch.K13ValueCore.checked_read,
      ``FlashVerify.Lane.Batch.K13ValueCore.checked_transport,
      ``FlashVerify.Lane.Batch.K13EvalShape.row_is_eval,
      ``FlashVerify.Lane.Batch.K13EvalShape.seven_bind,
      ``FlashVerify.Lane.Batch.K13EvalShape.pad_bind,
      ``FlashVerify.Lane.Batch.K13EvalShape.checked] do
    let all := closure env [root]
    let flagged := (all.toList.filter isFlagged).toArray.qsort (fun a b => a.toString < b.toString)
    let rows := flagged.map fun n =>
      let k := match env.find? n with | some ci => kindOf ci | none => "?"
      s!"{k} {n}"
    let thms := rows.filter (·.startsWith "theorem ")
    let summary := s!"{root}: {all.size} constants; flagged {flagged.size} \
      (theorems {thms.size}, others {flagged.size - thms.size})"
    reports := reports.push (summary ++ "\n" ++ String.intercalate "\n" rows.toList)
    liftIO <| IO.FS.writeFile "../out/k13-turn6-closure.txt"
      (s!"PARTIAL: {reports.size} roots visited\n\n" ++ String.intercalate "\n\n" reports.toList)
    logInfo m!"{summary}"
    if (all.toList.any fun n => hasSub n.toString "close_yes_of") then
      throwError "forbidden close_yes_of dependency in {root}"
  liftIO <| IO.FS.writeFile "../out/k13-turn6-closure.txt"
    (s!"COMPLETE: {reports.size} roots visited\n\n" ++ String.intercalate "\n\n" reports.toList)

#print axioms FlashVerify.Lane.Batch.K13Chunk.chunkSoundR
#print axioms FlashVerify.Lane.Batch.K13Chunk.kind
#print axioms FlashVerify.Lane.Batch.K13Chunk.stepOK
#print axioms FlashVerify.Lane.Batch.K13Chunk.proof_stepOK
#print axioms FlashVerify.Lane.Batch.K13Chunk.key_stepOK
#print axioms FlashVerify.Lane.Batch.K13Export.exported_soundness
#print axioms FlashVerify.Lane.Batch.K13Tables.table
#print axioms FlashVerify.Lane.Batch.K13Tables.component
#print axioms FlashVerify.Lane.Batch.K13Tables.pileComponent
#print axioms FlashVerify.Lane.Batch.K13Tables.pscComponent
#print axioms FlashVerify.Lane.Batch.K13Tables.hideComponent
