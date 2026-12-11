-- Count the types reachable from First.S (step 4.5 pilot). Run: lake env lean tools/count_state_types.lean
import Lean
import Johnson.Desc.First.State
open Lean Meta

partial def collect (env : Environment) (start : Name) : IO (Array (Name × Nat × Bool)) := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[start]
  let mut out : Array (Name × Nat × Bool) := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.inductInfo iv) =>
      let mut nargs := 0
      for c in iv.ctors do
        if let some (.ctorInfo ci) := env.find? c then
          nargs := nargs + ci.numFields
          for m in ci.type.getUsedConstants do
            if let some (.inductInfo _) := env.find? m then
              unless seen.contains m do todo := todo.push m
      out := out.push (n, nargs, isStructure env n)
    | _ => pure ()
  return out

#eval show MetaM Unit from do
  let env ← getEnv
  let r ← collect env ``VerifiableInference.Desc.First.S
  let own := r.filter fun (n, _, _) => !(n.getRoot == `Nat || n.getRoot == `List || n.getRoot == `Array || n.getRoot == `Option || n.getRoot == `Prod || n.getRoot == `Bool || n.getRoot == `UInt64 || n.getRoot == `UInt32 || n.getRoot == `UInt8 || n.getRoot == `String || n.getRoot == `Char || n.getRoot == `Fin || n.getRoot == `BitVec || n.getRoot == `Int || n.getRoot == `Unit || n.getRoot == `PUnit || n.getRoot == `Eq || n.getRoot == `ByteArray || n.getRoot == `Sum || n.getRoot == `Subtype || n.getRoot == `Std || n.getRoot == `Lean || n.getRoot == `Decidable || n.getRoot == `LT || n.getRoot == `HEq)
  IO.println s!"reachable inductive types: {r.size}; project types: {own.size}"
  IO.println s!"structures: {(own.filter (·.2.2)).size}; inductives: {(own.filter (!·.2.2)).size}; fields+ctor args: {own.foldl (fun a x => a + x.2.1) 0}"
  for (n, k, s) in own do IO.println s!"{n} {k} {if s then "S" else "I"}"
  let other := r.filter fun x => !own.contains x
  IO.println s!"library types: {other.map (·.1)}"
