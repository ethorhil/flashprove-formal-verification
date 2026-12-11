import FlashVerify.Lane.Prox.K12Kind
import FlashVerify.Lane.Prox.K12Adapters
import FlashVerify.Lane.Prox.K14Blocks
import FlashVerify.Lane.Prox.K15Blocks
import FlashVerify.Lane.Prox.K12BaseValue
import FlashVerify.Lane.Prox.K12Front

/-!
# Closure listing for the Prox lane (merge evidence, commit 356e72a)

Walks `getUsedConstants` transitively (types and values, opaque values too; constructors of inductives)
from the Prox step theorems (K12Kind `*_step`, K12Stages.k12_step_of_parts, K12Adapters `*_step_of_circuit`,
K12BaseValue.guarded_base_of_circuit, K14Blocks.shared_step_of_blocks, K15Blocks.prefix_of_parts), and lists every
constant whose name contains `close_yes_of`, `YesFree` or `_of_yes`, or that lives in a namespace with a component
`Honest`. Each is printed with its kind.

Run: `lake env lean tools/prox_closure.lean`.
-/

open Lean Elab Command

namespace K10Closure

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

end K10Closure

open K10Closure in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots := [``FlashVerify.Lane.Prox.K12Kind.proof_1_2_step,
    ``FlashVerify.Lane.Prox.K12Kind.proof_2_9_step,
    ``FlashVerify.Lane.Prox.K12Kind.proof_2_10_step,
    ``FlashVerify.Lane.Prox.K12Kind.proof_3_2_step,
    ``FlashVerify.Lane.Prox.K12Kind.key_1_5_step,
    ``FlashVerify.Lane.Prox.K12Kind.key_2_9_step,
    ``FlashVerify.Lane.Prox.K12Kind.key_2_10_step,
    ``FlashVerify.Lane.Prox.K12Kind.key_3_2_step,
    ``FlashVerify.Lane.Prox.K12Kind.link_7_step,
    ``FlashVerify.Lane.Prox.K12Stages.k12_step_of_parts,
    ``FlashVerify.Lane.Prox.K12Adapters.front_step_of_circuit,
    ``FlashVerify.Lane.Prox.K12Adapters.bat_step_of_circuit,
    ``FlashVerify.Lane.Prox.K12Adapters.behind_step_of_circuit,
    ``FlashVerify.Lane.Prox.K12Adapters.fold_step_of_circuit,
    ``FlashVerify.Lane.Prox.K12Adapters.base_step_of_circuit,
    ``FlashVerify.Lane.Prox.K12BaseValue.guarded_base_of_circuit,
    ``FlashVerify.Lane.Prox.K14Blocks.shared_step_of_blocks,
    ``FlashVerify.Lane.Prox.K15Blocks.prefix_of_parts]
  let all := closure env roots
  let flagged := (all.toList.filter isFlagged).toArray.qsort (fun a b => a.toString < b.toString)
  let rows := flagged.map fun n =>
    let k := match env.find? n with | some ci => kindOf ci | none => "?"
    s!"{k} {n}"
  let thms := rows.filter (·.startsWith "theorem ")
  logInfo m!"Prox closure: {all.size} constants; flagged {flagged.size} \
    (theorems {thms.size}, others {flagged.size - thms.size})\n{String.intercalate "\n" rows.toList}"
  let bad := all.toList.filter fun n =>
    let t := n.toString
    hasSub t "close_yes_of" || hasSub t "closeBaseB" || hasSub t "close_base"
  logInfo m!"forbidden names (close_yes_of | closeBaseB | close_base) in the closure: {bad.length} {bad}"


