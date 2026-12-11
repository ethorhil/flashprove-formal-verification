import FlashVerify.Lane.Batch.K10ChunkSound

/-!
# Closure listing for chunk D's soundness (lead rule for chunk-kind merges)

Walks `getUsedConstants` transitively (types and values, opaque values too; inductives' constructors)
from `K10ChunkSound.soundnessD` and `K10ChunkSound.kindD` (chunk D on the enlarged cut), and lists every constant whose name contains
`close_yes_of`, `YesFree` or `_of_yes`, or that lives in a namespace with a component `Honest`.
Each is printed with its kind (`theorem` / `def` / ...), so a flagged *theorem* (a possible
honest-direction lemma) stands apart from a flagged *definition* (a Bool test such as
`closeShapeB`, which is the spec of an in-circuit check).

Run: `lake env lean tools/k10_closure.lean` (needs `FlashVerify.Lane.Batch.K10ChunkSound` built).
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
  let roots := [``FlashVerify.Lane.Batch.K10ChunkSound.soundnessD,
    ``FlashVerify.Lane.Batch.K10ChunkSound.kindD]
  let all := closure env roots
  let flagged := (all.toList.filter isFlagged).toArray.qsort (fun a b => a.toString < b.toString)
  let rows := flagged.map fun n =>
    let k := match env.find? n with | some ci => kindOf ci | none => "?"
    s!"{k} {n}"
  let thms := rows.filter (·.startsWith "theorem ")
  logInfo m!"K10 closure from soundnessD, kindD: {all.size} constants; flagged {flagged.size} \
    (theorems {thms.size}, others {flagged.size - thms.size})\n{String.intercalate "\n" rows.toList}"
  let bad := all.toList.filter fun n =>
    let t := n.toString
    hasSub t "close_yes_of" || hasSub t "closeBaseB" || hasSub t "close_base"
  logInfo m!"forbidden names (close_yes_of | closeBaseB | close_base) in the closure: {bad.length} {bad}"

#print axioms FlashVerify.Lane.Batch.K10ChunkSound.soundnessD
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.kindD
#print axioms FlashVerify.Lane.Batch.K10ChunkSound.stepS
#print axioms FlashVerify.Lane.Batch.K10Wire.vals_of_checks
#print axioms FlashVerify.Lane.Batch.K10Wire.ord_of_items
