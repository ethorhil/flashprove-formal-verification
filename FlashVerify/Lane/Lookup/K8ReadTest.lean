import FlashVerify.Lane.Lookup.K8Read
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.Weights.ReadTest
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

def check (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)
def holds (ops : List (FlatOperation (ZMod Code.pGold))) (a : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray a (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun c => c.eval env == 0
def mults {n : Nat} : Term n → Nat
  | .source _ | .literal _ => 0
  | .add a b | .sub a b => mults a+mults b
  | .mul a b => mults a+mults b+1

def checkPlan {n : Nat} (xs : Vector E n) (rs : List (Rule n))
    (sources : List Nat) (allWitness : Bool := true) : IO Nat := do
  let vars : Var (Inputs n) (ZMod Code.pGold) := varFromOffset (Inputs n) 0
  let ops := (((Checks.circuit rs).main vars).operations (3*n)).toFlat
  let input : Inputs n (ZMod Code.pGold) := xs.map Self.readExt
  let row := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
  let cs := FlatOperation.constraints ops
  let mulCount := (rs.map fun r => mults r.1).sum
  let inverseCount := (rs.filter (·.2)).length
  check (row.size == 3*n+3*(mulCount+inverseCount) &&
    cs.length == 3*(mulCount+rs.length)) "read expression allocation regression"
  check (cs.all (·.degreeBound ≤ 3) && (FlatOperation.interactions ops).isEmpty)
    "degree/channel regression"
  check (holds ops row) "honest read plan refused"
  let witness := if allWitness then (List.range (row.size-3*n)).map (3*n+·)
    else if row.size > 3*n then [3*n,3*n+1,3*n+2,row.size-1] else []
  let targets := (sources++witness).eraseDups
  for j in targets do
    check (j < row.size && !(holds ops (row.set! j (row[j]!+1))))
      s!"read source/witness mutation {j} accepted"
  return targets.length

def routeFunctions (n first : Nat) : List HFun → List (ReadFunction (Term n))
  | [] => []
  | f::fs => ⟨f.mat,f.tree,f.len,route n first f.phi.size⟩ ::
      routeFunctions n (first+f.phi.size) fs
def makePlan (tl : HTailF2) (F : Fork) (L : Array E) :
    (pool : Array E) × List (ReadFunction (Term pool.size)) × Array (Term pool.size) :=
  let phis := (tl.funs.toList.flatMap (fun f => f.phi.toList)).toArray
  let pool := #[F.theta]++phis++L
  let fs := routeFunctions pool.size 1 tl.funs.toList
  let actual := route pool.size (1+phis.size) L.size
  ⟨pool,fs,actual⟩

def synthetic : IO Unit := do
  let fs : Array HFun := #[
    { mat := 1, tree := 2, len := 1, phi := #[ofNat 11] },
    { mat := 0, tree := 2, len := 2, phi := #[ofNat 7,ofNat 9] },
    { mat := 0, tree := 0, len := 2, phi := #[ofNat 2,ofNat 3] },
    { mat := 1, tree := 0, len := 1, phi := #[ofNat 5] },
    { mat := 4, tree := 0, len := 1, phi := #[oneE] }]
  let tl : HTailF2 := {
    NM := 2, tau := 2, mz := 4,
    mats := #[{ m := 2, k := 1 },{ m := 2,k := 1 }], funs := fs }
  let mut negatives := 0
  for theta in [zeroE,oneE,(⟨3,5,7⟩ : E)] do
    let F : Fork := { theta := theta, planClaimsF := 1 }
    let L := tl.readWeightsAgain F
    let ⟨pool,fs,actual⟩ := makePlan tl F L
    check (fs.map (ReadFunction.word pool.toVector) == tl.funs.toList.map readFunction)
      "function source routing mismatch"
    check (termsWord pool.toVector (readWeightsTerms tl (coord pool.size 0) F.planClaimsF fs) == L)
      "symbolic read differs from upstream"
    let rs := readRules tl (coord pool.size 0) F.planClaimsF fs actual
    let first := pool.size-L.size
    negatives := negatives + (← checkPlan pool.toVector rs
      ((List.range (3*L.size)).map (3*first+·)))
  -- Truncated phi: default-zero entries are preserved. Ignored functions
  -- and nondivisible segments exercise the actual selection/division rules.
  let tl : HTailF2 := { tl with funs := #[{ mat := 0,tree := 0,len := 2,phi := #[oneE] }], mz := 1 }
  let F : Fork := { theta := ofNat 3 }
  let L := tl.readWeightsAgain F
  let ⟨pool,fs,actual⟩ := makePlan tl F L
  check (termsWord pool.toVector (readWeightsTerms tl (coord pool.size 0) 0 fs) == L)
    "truncated phi/out-of-bounds symbolic update mismatch"
  negatives := negatives + (← checkPlan pool.toVector (readRules tl (coord pool.size 0) 0 fs actual)
    ((List.range (3*L.size)).map (3*(pool.size-L.size)+·)))
  let tl : HTailF2 := { NM := 1, mz := 2, funs := #[{len := 0}], mats := #[{m := 3}] }
  let L := tl.readWeightsAgain F
  check (L == Array.replicate 4 zeroE) "zero-length function should emit no entries"
  let ⟨pool,fs,actual⟩ := makePlan tl F L
  negatives := negatives + (← checkPlan pool.toVector (readRules tl (coord pool.size 0) 0 fs actual)
    ((List.range (3*L.size)).map (3*(pool.size-L.size)+·)))
  IO.println s!"PASS complete synthetic read plans and routing/zero/one/truncation/bounds cases: {negatives} constraint negatives"

#eval synthetic

def readWord (j : Json) : IO E := do
  let a ← IO.ofExcept (fromJson? j : Except String (Array Nat))
  check (a.size == 3 && a.all (· < Code.pGold)) "noncanonical read fixture word"
  return ⟨UInt64.ofNat a[0]!,UInt64.ofNat a[1]!,UInt64.ofNat a[2]!⟩

def stored (path : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  check ((← IO.ofExcept (json.getObjValAs? String "source_sha256")) ==
    "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2") "wrong checkpoint"
  let steps ← IO.ofExcept (json.getObjValAs? (Array Json) "steps")
  let mut negatives := 0
  for step in steps do
    let a ← (#["kr","phi","low_before","high_before","low","high"]).mapM fun key => do
      readWord (← IO.ofExcept (step.getObjVal? key))
    check (a.size == 6) "read fixture arity"
    let xs : Vector E 6 := Vector.ofFn fun j => a[j.val]!
    let v := Term.mul (coord 6 0) (coord 6 1)
    let rs := [Checks.equal (coord 6 4) (.add (coord 6 2) v),
      Checks.equal (coord 6 5) (.add (coord 6 3) (scaleTerm v (2^t2D0)))]
    negatives := negatives + (← checkPlan xs rs [12,13,14,15,16,17])
  IO.println s!"PASS {steps.size} stored read-update fragments: {negatives} output/witness constraint negatives (not the expanded full stored read plan)"

#eval (do
  let path ← IO.getEnv "K8_READ_FIXTURE"
  if let some path := path then stored path
  else IO.println "SKIP stored replay: K8_READ_FIXTURE not set (NUC-only fixture)" : IO Unit)
end FlashVerify.Lane.Lookup.K8Claims.Weights.ReadTest
