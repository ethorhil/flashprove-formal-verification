import FlashVerify.Lane.Lookup.K8Ties

namespace FlashVerify.Lane.Lookup.K8Claims.Weights.TiesTest
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false
def check (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)
def holds (ops : List (FlatOperation (ZMod Code.pGold))) (a : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray a (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun c => c.eval env == 0
def checkPlan {n : Nat} (xs : Vector E n) (rs : List (Rule n)) (accepted : Bool)
    (targets : List Nat := []) : IO Nat := do
  let vars : Var (Inputs n) (ZMod Code.pGold) := varFromOffset (Inputs n) 0
  let ops := (((Checks.circuit rs).main vars).operations (3*n)).toFlat
  let input : Inputs n (ZMod Code.pGold) := xs.map Self.readExt
  let row := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
  check ((FlatOperation.constraints ops).all (·.degreeBound ≤ 3) &&
    (FlatOperation.interactions ops).isEmpty) "tie degree/message regression"
  check (holds ops row == accepted) "wrong tie circuit verdict"
  if !accepted then return 1
  let targets := (targets ++ (List.range (row.size-3*n)).map (3*n+·)).eraseDups
  for j in targets do
    check (!(holds ops (row.set! j (row[j]!+1)))) s!"tie source/witness mutation {j} accepted"
  return targets.length

def synthetic (theta : E) : TieValues E := Id.run do
  let tau := 2
  let coef := powersAgain theta (pow2Again tau) 2
  let ka := powE theta 3
  let gamma := #[ofNat 2,ofNat 5]
  let low := (Array.range 4).map fun i => digitValueWord ka (coef.getD (i/3) zeroE) i
  let high := low.map fun v => scaleNat v (2^t2D0)
  return ⟨theta,oneE,coef,gamma.map (mulE (subE zeroE ka)),gamma,gamma,gamma,low++high⟩

def tests : IO Unit := do
  let mut neg := 0
  for theta in [ofNat 3,(⟨3,5,7⟩ : E)] do
    let p := synthetic theta
    check (p.routes.word p.pack.toVector == p && tieHeld p 2 3 2 4 2 2 0 4)
      "synthetic tie predicate/source routing refused"
    let tl : HTailF2 := {
      tau := 2, mz := 4, NM := 1, off := #[0], gtTree := #[0],
      shp := #[{R := 2,m := 4,mS := 2,k := 2}], loX := #[#[oneE]],
      gamX := #[p.gamma], gamV := #[p.gamma], cfF := #[1,0,1,1] }
    -- Authenticate the gamma vector by computing the actual drawn-column
    -- recipe, rather than assuming that synthetic arbitrary sums agree.
    let F : Fork := {
      theta := theta, planClaimsF := 3,
      trees := #[{rows := #[{coef := p.coef,L := p.L}]}] }
    let actual := tieData tl F p.L5 0
    check (tieHeld actual 2 3 2 4 2 2 0 4 == tl.tieWeightsHeld F p.L5 0)
      "tie word bridge mismatch"
    neg := neg + (← checkPlan p.pack.toVector (tieRules p.routes 2 3 2 4 2 2 0 4) true
      (List.range (3*p.pack.size)))
    for bad in [{p with lo0 := zeroE},
        {p with coef := #[oneE,oneE]}, {p with coef := #[oneE,zeroE]},
        {p with L5 := p.L5.set! 2 zeroE}, {p with L5 := p.L5.set! 6 zeroE},
        {p with gx := p.gx.set! 0 zeroE}, {p with gv := p.gv.set! 1 zeroE},
        {p with L := p.L.set! 0 zeroE}, {p with L5 := #[]}] do
      check (!tieHeld bad 2 3 2 4 2 2 0 4) "tampered tie record accepted upstream predicate"
      neg := neg + (← checkPlan bad.pack.toVector (tieRules bad.routes 2 3 2 4 2 2 0 4) false)
  for theta in [zeroE,oneE] do
    let p := synthetic theta
    check (!tieHeld p 2 3 2 4 2 2 0 4) "zero/one challenge must fail nonzero/distinct guards"
    neg := neg + (← checkPlan p.pack.toVector (tieRules p.routes 2 3 2 4 2 2 0 4) false)
  let p := synthetic (ofNat 3)
  neg := neg + (← checkPlan p.pack.toVector (tieRules p.routes 2 3 2 7 2 2 0 4) false)
  for words in [[],[zeroE],[zeroE,oneE],[oneE,zeroE,oneE],
      [(⟨0,1,0⟩ : E),⟨0,0,1⟩,⟨0,1,0⟩]] do
    let xs := words.toArray.toVector
    let terms := (Array.range words.length).map (coord words.length)
    let accepted := neighboursDiffer (words.mergeSort leE)
    neg := neg + (← checkPlan xs (distinctRules terms.toList) accepted)
  IO.println s!"PASS complete tie plans, exact sorted distinctness, record mutations and edge challenges: {neg} constraint checks"

#eval tests
end FlashVerify.Lane.Lookup.K8Claims.Weights.TiesTest
