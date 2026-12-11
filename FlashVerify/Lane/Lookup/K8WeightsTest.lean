import FlashVerify.Lane.Lookup.K8Weights
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.Weights.Test
open FlashVerify.E3 OnBytes OnBytes.Model Arith Checks Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

def check (b : Bool) (what : String) : IO Unit :=
  unless b do throw (IO.userError what)
def holds (ops : List (FlatOperation (ZMod Code.pGold))) (a : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray a (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun c => c.eval env == 0

def mults {n : Nat} : Term n → Nat
  | .source _ | .literal _ => 0
  | .add a b | .sub a b => mults a + mults b
  | .mul a b => mults a + mults b + 1

def checkRules {n : Nat} (xs : Vector E n) (rs : List (Rule n)) (targets : List Nat)
    (exhaustive : Bool := false) : IO (Nat × Nat × Nat) := do
  let c := Checks.circuit rs
  let vars : Var (Inputs n) (ZMod Code.pGold) := varFromOffset (Inputs n) 0
  let ops := ((c.main vars).operations (3*n)).toFlat
  let input : Inputs n (ZMod Code.pGold) := xs.map Self.readExt
  let row := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
  let constraints := FlatOperation.constraints ops
  let multiplications := (rs.map fun r => mults r.1).sum
  let inverses := (rs.filter (·.2)).length
  check (row.size == 3*n+3*(multiplications+inverses) &&
    constraints.length == 3*(multiplications+rs.length)) "assertion plan allocation regression"
  check (constraints.all (·.degreeBound ≤ 3) && (FlatOperation.interactions ops).isEmpty)
    "degree/message regression"
  check (holds ops row) "honest arithmetic plan refused"
  let mut indices := targets
  if exhaustive then
    indices := indices ++ (List.range (row.size-3*n)).map (3*n+·)
  else if row.size > 3*n then
    indices := indices ++ [3*n,3*n+1,3*n+2,row.size-3,row.size-2,row.size-1,
      3*n+(row.size-3*n)/2]
  let mut negatives := 0
  for j in indices.eraseDups do
    check (j < row.size) "negative index out of bounds"
    check (!(holds ops (row.set! j (row[j]!+1)))) s!"tampered arithmetic cell {j} accepted"
    negatives := negatives+1
  return (negatives,row.size-3*n,constraints.length)

def synthetic (theta bitFactor : E) (k : Nat) : Planes E := Id.run do
  let zb0 := (Array.range 7).map fun j => ofNat (j+2)
  let zb1 := (Array.range 7).map fun j => ofNat (j+13)
  let c (z : Array E) := (Array.range 32).map fun j => eqPlainF (z.extract 0 5) j
  let L (z : Array E) (e : Nat) :=
    let f := mulE (t2fKappaByText theta (2+1+e))
      (if e == 0 then bitFactor else subE zeroE oneE)
    (Array.range k).map fun j => mulE f (eqPlainF (z.extract 5 z.size) j)
  let kp := t2fKappaByText theta 5
  return ⟨theta,bitFactor,zb0,zb1,c zb0,c zb1,Array.replicate 32 oneE,
    L zb0 0,L zb1 1,(Array.range k).map fun j => scaleNat kp (2^(j%32))⟩

def syntheticTests : IO Unit := do
  let mut neg := 0
  for theta in [zeroE,oneE, (⟨3,5,7⟩ : E)] do
    let p := synthetic theta ⟨11,13,17⟩ 4
    check (planesHeld p 2 4) "synthetic upstream plane predicate refused"
    check (p.routes.word p.pack.toVector == p) "plane record route binding failed"
    let first := 3*(2+p.zb0.size+p.zb1.size)
    let targets := (List.range (3*p.pack.size-first)).map (first+·)
    let targets := if theta == zeroE then targets else List.range (3*p.pack.size)
    let (n,_,_) ← checkRules p.pack.toVector (planesRules p.routes 2 4) targets true
    neg := neg+n
  let p := synthetic ⟨3,5,7⟩ ⟨11,13,17⟩ 0
  let (n,_,_) ← checkRules p.pack.toVector (planesRules p.routes 2 0) [] true
  neg := neg+n
  IO.println s!"PASS synthetic complete plane plans, zero/one/extension theta, empty columns: {neg} constraint negatives"

def readWord (j : Json) : IO E := do
  let a ← IO.ofExcept (fromJson? j : Except String (Array Nat))
  check (a.size == 3 && a.all (· < Code.pGold)) "noncanonical fixture word"
  return ⟨UInt64.ofNat a[0]!,UInt64.ofNat a[1]!,UInt64.ofNat a[2]!⟩
def readWords (j : Json) : IO (Array E) := do
  let a ← IO.ofExcept (fromJson? j : Except String (Array Json))
  a.mapM readWord

def stored (path : String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  check ((← IO.ofExcept (j.getObjValAs? String "source_sha256")) ==
    "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2") "wrong checkpoint"
  let jo ← IO.ofExcept (j.getObjValAs? Nat "jo")
  let k ← IO.ofExcept (j.getObjValAs? Nat "k")
  let theta ← readWord (← IO.ofExcept (j.getObjVal? "theta"))
  let factor ← readWord (← IO.ofExcept (j.getObjVal? "bitFactor"))
  let zs ← (#["zb0","zb1","c0","c1","c2","L0","L1","L2"]).mapM fun key => do
    readWords (← IO.ofExcept (j.getObjVal? key))
  let p : Planes E := ⟨theta,factor,zs[0]!,zs[1]!,zs[2]!,zs[3]!,zs[4]!,zs[5]!,zs[6]!,zs[7]!⟩
  check (p.routes.word p.pack.toVector == p && planesHeld p jo k)
    "stored full plane record binding/predicate refused"
  IO.println s!"PASS all stored plane guards: {3*k} columns, {p.c0.size+p.c1.size+p.c2.size} coefficients"
  let fullRules := planesRules p.routes jo k
  let localCells := 3*(fullRules.map fun r => mults r.1).sum
  IO.println s!"Derived complete plane plan: {fullRules.length} assertions, {localCells} locals, {localCells+3*fullRules.length} constraints, {3*p.pack.size} source cells; no hashes"
  let xs := p.pack.toVector
  let r := p.routes
  let (n,_,_) ← checkRules xs (onesRules r.c2 ++ plainRules (r.zb0.extract 0 5) 32 r.c0 ++
    plainRules (r.zb1.extract 0 5) 32 r.c1) [] false
  let mut neg := n
  let mut cases := 96
  for e in [0,1] do
    let z := if e == 0 then r.zb0 else r.zb1
    let L := if e == 0 then r.L0 else r.L1
    let factor := Term.mul (kappaTerm r.theta (jo+1+e))
      (if e == 0 then r.bitFactor else .sub (.literal 0) (.literal 1))
    for first in [0,15,31,127,1023,k-2] do
      let point := (if e == 0 then p.zb0 else p.zb1).extract 5 z.size
      let actual := (if e == 0 then p.L0 else p.L1).extract first (first+2)
      let pool := #[p.theta,p.bitFactor]++point++actual
      let dims := pool.size
      let zSmall := route dims 2 point.size
      let actualSmall := route dims (2+point.size) actual.size
      let fSmall := Term.mul (kappaTerm (Arith.coord dims 0) (jo+1+e))
        (if e == 0 then Arith.coord dims 1 else .sub (.literal 0) (.literal 1))
      let rs := runRules zSmall first 2 fSmall actualSmall
      let targets := (List.range (3*actual.size)).map (3*(2+point.size)+·)
      let (n,_,_) ← checkRules pool.toVector rs targets
      neg := neg+n
      cases := cases+2
  for x in [0,1,15,31,32,127,1023,k-1] do
    let small : Vector E 2 := #v[p.theta,p.L2.getD x zeroE]
    let rs := [Checks.equal (Arith.coord 2 1)
      (scaleTerm (kappaTerm (Arith.coord 2 0) (jo+3)) (2^(x%32)))]
    let (n,_,_) ← checkRules small rs [0,1,2,3,4,5]
    neg := neg+n
    cases := cases+1
  IO.println s!"PASS stored plane constraint samples: {cases} assertions, {neg} constraint negatives"

def iteratorEdges : IO Unit := do
  for dim in [0,1,3,7] do
    let zs : Vector E dim := Vector.ofFn fun j => ofNat (j.val+2)
    let ts := (Array.range dim).map (Arith.coord dim)
    for first in [0,1,2^dim-1,2^dim,2^dim+31] do
      for count in [0,1,9] do
        let es := (valuesLoop count (startTerms ts first)).toArray.map (Term.word zs)
        check (EqRun.all zs.toArray first count (fun j e => es.getD j zeroE == e))
          "symbolic iterator differs from upstream"
        for j in [0:count] do
          check (es[j]! == eqPlainF zs.toArray (first+j)) "iterator sample differs from plain computation"
  IO.println "PASS 60 exact iterator cases including carries, high index bits and empty points"

#eval iteratorEdges
#eval syntheticTests
#eval (do
  let path ← IO.getEnv "K8_PLANES_FIXTURE"
  if let some path := path then stored path
  else IO.println "SKIP stored replay: K8_PLANES_FIXTURE not set (NUC-only fixture)" : IO Unit)

end FlashVerify.Lane.Lookup.K8Claims.Weights.Test
