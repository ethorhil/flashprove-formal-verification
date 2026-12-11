import Lean
import Johnson.Desc.First.State
open Lean Meta
#eval show MetaM Unit from do
  let env ← getEnv
  let names := #[``VerifiableInference.Desc.First.S]
  let mut seen : NameSet := {}
  let mut todo := names
  let mut funs : Array (Name × Name) := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some (.inductInfo iv) := env.find? n then
      for c in iv.ctors do
        if let some (.ctorInfo ci) := env.find? c then
          let fs ← forallTelescopeReducing ci.type fun xs _ => do
            let mut acc : Array Name := #[]
            for x in xs[ci.numParams:] do
              let t ← whnf (← inferType x)
              if t.isForall then acc := acc.push (← x.fvarId!.getUserName)
            return acc
          for f in fs do funs := funs.push (n, f)
          for m in ci.type.getUsedConstants do
            if let some (.inductInfo _) := env.find? m then
              unless seen.contains m do todo := todo.push m
  IO.println s!"function-typed fields: {funs.size}"
  for (a, b) in funs do IO.println s!"  {a}.{b}"
