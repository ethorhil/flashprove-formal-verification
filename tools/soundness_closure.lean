/-
soundness_closure: transitive dependency listing of chunk soundness theorems (lead's merge rule,
docs/step4-status.md "Merge requests with chunk-kind code").

For each root theorem it walks `ConstantInfo.getUsedConstantsAsSet` transitively over the imported
environment (memoized across roots; nothing skipped; inductives also walk their constructors,
recursors their mutual block and rule right-hand sides) and prints:
  * the closure size,
  * every constant in the closure whose name is honest-direction (forbidden patterns below), with
    its kind and one shortest dependency path from the root,
  * one verdict line `CLEAN <root>` or `HITS <n> <root>`, then a `SUMMARY` line.
Exit code: 0 if every root is CLEAN, 1 if any root has hits, 2 on a usage/input error.

Usage (from the repo root; the listed modules' .oleans must be built, `lake build --no-build <mods>`):
  lake env lean --run tools/soundness_closure.lean <roots-file> [<roots-file> ...]

Roots file, one entry per line (`#` starts a comment):
  module <Mod>     import <Mod> and take as roots every theorem declared in it whose last name
                   component is a soundness name (see `isRootName`)
  import <Mod>     import <Mod> only (for explicit roots below)
  <Full.Name>      an explicit root (must be in an imported module)
Example: tools/soundness_roots/enc-k12.txt.
-/
import Lean
open Lean

/-- A soundness root name (last component): `soundness*`, `*Soundness*`, `*_soundness*`,
`chunkSound*`, `ensemble_soundness*`, `exported_soundness*`, `*ChunkSpecR`. -/
def isRootName (n : Name) : Bool :=
  match n with
  | .str _ s =>
    s.startsWith "soundness" || (s.splitOn "Soundness").length > 1 ||
    (s.splitOn "_soundness").length > 1 || s.startsWith "chunkSound" || s.endsWith "ChunkSpecR"
  | _ => false

/-- Forbidden (honest-direction) name: some component is `Honest` or `YesFree` or `closeBaseB`,
contains `close_yes_of`, or ends with `_of_yes`. -/
def isForbidden (n : Name) : Bool :=
  n.components.any fun c => match c with
    | .str _ s => s == "Honest" || s == "YesFree" || s == "closeBaseB" ||
        (s.splitOn "close_yes_of").length > 1 || s.endsWith "_of_yes"
    | _ => false

def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- Outgoing edges of a constant: `getUsedConstantsAsSet` (type and value; constructors of an
inductive; the mutual block of a recursor), plus the rule right-hand sides of a recursor. -/
def edgesOf (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := ci.getUsedConstantsAsSet
  if let .recInfo rv := ci then
    for r in rv.rules do out := out ++ r.rhs.getUsedConstantsAsSet
  return out.toArray

structure Entry where
  roots : Array Name := #[]
  modules : Array Name := #[]
  imports : Array Name := #[]

def parseFile (path : String) (acc : Entry) : IO Entry := do
  let mut e := acc
  for raw in (← IO.FS.lines path) do
    let line := ((raw.splitOn "#").headD "").trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn " " |>.filter (· ≠ "") with
    | ["module", m] => e := { e with modules := e.modules.push m.toName, imports := e.imports.push m.toName }
    | ["import", m] => e := { e with imports := e.imports.push m.toName }
    | [n] => e := { e with roots := e.roots.push n.toName }
    | _ => throw <| IO.userError s!"bad line in {path}: {raw}"
  return e

/-- Shortest path root → target from BFS parent pointers. -/
partial def pathTo (parent : Std.HashMap Name Name) (root t : Name) (acc : List Name := []) : List Name :=
  if t == root then root :: acc
  else match parent[t]? with
    | some p => pathTo parent root p (t :: acc)
    | none => t :: acc

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run tools/soundness_closure.lean <roots-file>..."; return 2
  let mut spec : Entry := {}
  for a in args do spec ← parseFile a spec
  let t0 ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let env ← importModules (spec.imports.map fun m => { module := m }) {} (trustLevel := 1024)
  let t1 ← IO.monoMsNow
  IO.println s!"soundness_closure: {spec.imports.size} import(s), {env.constants.map₁.size} imported constants, import {t1 - t0} ms"
  -- roots: explicit, then auto-picked per `module` line (in declaration-table order)
  let mut roots := spec.roots
  for m in spec.modules do
    match env.getModuleIdx? m with
    | none => IO.eprintln s!"module not imported: {m}"; return 2
    | some idx =>
      let mut picked := 0
      for n in env.header.moduleData[idx.toNat]!.constNames do
        if let some (.thmInfo _) := env.find? n then
          if isRootName n && !n.isInternalDetail then roots := roots.push n; picked := picked + 1
      IO.println s!"module {m}: {picked} soundness root(s)"
  for r in roots do
    unless env.contains r do IO.eprintln s!"unknown root: {r}"; return 2
  IO.println s!"roots: {roots.size}"
  IO.println "forbidden: a name component Honest | YesFree | closeBaseB | *close_yes_of* | *_of_yes"
  IO.println ""
  let mut memo : Std.HashMap Name (Array Name) := {}
  let mut nClean := 0
  let mut nHits := 0
  let mut union : NameSet := {}
  for r in roots do
    let mut parent : Std.HashMap Name Name := {}
    let mut seen : NameSet := ({} : NameSet).insert r
    let mut queue : Array Name := #[r]
    let mut i := 0
    let mut missing := 0
    let mut hits : Array Name := #[]
    while h : i < queue.size do
      let n := queue[i]
      i := i + 1
      if isForbidden n then hits := hits.push n
      let es ← match memo[n]? with
        | some es => pure es
        | none =>
          let es := match env.find? n with | some ci => edgesOf ci | none => #[]
          memo := memo.insert n es
          pure es
      if (env.find? n).isNone then missing := missing + 1
      for m in es do
        unless seen.contains m do
          seen := seen.insert m
          parent := parent.insert m n
          queue := queue.push m
    union := seen.foldl (fun s n => s.insert n) union
    let mod := (env.getModuleIdxFor? r).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD .anonymous
    IO.println s!"root {r}  [{mod}]"
    IO.println s!"  closure: {queue.size} constants{if missing > 0 then s!" ({missing} not found)" else ""}"
    if hits.isEmpty then
      IO.println s!"CLEAN {r}"; nClean := nClean + 1
    else
      for t in hits do
        let k := (env.find? t).map kindOf |>.getD "?"
        IO.println s!"  hit {k} {t}"
        IO.println s!"    path: {" -> ".intercalate ((pathTo parent r t).map toString)}"
      IO.println s!"HITS {hits.size} {r}"; nHits := nHits + 1
    IO.println ""
  let t2 ← IO.monoMsNow
  IO.println s!"SUMMARY: {roots.size} roots, {nClean} CLEAN, {nHits} HITS; union closure {union.size} constants, memo {memo.size}; walk {t2 - t1} ms"
  return if nHits == 0 then 0 else 1
