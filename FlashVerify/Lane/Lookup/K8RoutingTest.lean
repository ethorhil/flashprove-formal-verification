import FlashVerify.Lane.Lookup.K8Routing
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.RoutingTest
open FlashVerify.E3
set_option maxRecDepth 8000

def check (b : Bool) (s : String) : IO Unit :=
  unless b do throw (IO.userError s)

def holds (ops : List (FlatOperation (ZMod Code.pGold))) (r : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray r (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

def run : IO Unit := do
  let eqRoute : Vector (Fin 4 × Fin 4) 2 := #v[(0, 2), (1, 3)]
  let neRoute : Vector (Fin 4 × Fin 4) 2 := #v[(0, 1), (2, 3)]
  let vars : Var (GuardArray 4) (ZMod Code.pGold) := varFromOffset (GuardArray 4) 0
  let a : Ext (ZMod Code.pGold) := ⟨2,3,5⟩
  let b : Ext (ZMod Code.pGold) := ⟨7,11,13⟩
  let input : GuardArray 4 (ZMod Code.pGold) := ⟨#v[a,b,a,b]⟩
  let eqOps := ((routedEqMain eqRoute vars).operations 12).toFlat
  let neOps := ((routedDifferentMain neRoute vars).operations 12).toFlat
  let mut negatives := 0
  for ops in [eqOps, neOps] do
    let witness := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
    check (holds ops witness && witness.size == 18) "routed guard refused / wrong size"
    check ((FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3) &&
      (FlatOperation.interactions ops).isEmpty) "guard degree/channel regression"
    for k in [12:18] do
      check (!(holds ops (witness.set! k (witness[k]! + 1)))) "inverse tampering accepted"
      negatives := negatives + 1
  let eqWitness := FlatOperation.witgen (.empty _) default eqOps (toElements input).toArray
  -- No separately witnessed source values: changing either selected array
  -- entry is visible to the constraints, even if the inverse is unchanged.
  for k in [:12] do
    check (!(holds eqOps (eqWitness.set! k (eqWitness[k]! + 1)))) "source substitution accepted"
    negatives := negatives + 1
  let wrong : GuardArray 4 (ZMod Code.pGold) := ⟨#v[a,b,b,a]⟩
  check (!(holds eqOps (FlatOperation.witgen (.empty _) default eqOps
    (toElements wrong).toArray))) "wrong route accepted"
  let zero : GuardArray 4 (ZMod Code.pGold) := ⟨#v[⟨0,0,0⟩,b,⟨0,0,0⟩,b]⟩
  check (!(holds eqOps (FlatOperation.witgen (.empty _) default eqOps
    (toElements zero).toArray))) "zero accepted"
  let same : GuardArray 4 (ZMod Code.pGold) := ⟨#v[a,a,a,a]⟩
  check (!(holds neOps (FlatOperation.witgen (.empty _) default neOps
    (toElements same).toArray))) "equal neighbours accepted"
  negatives := negatives + 3
  let pr := rightRoutes 2 2
  check (pr.toList.map (fun ab => (ab.1.val, ab.2.val)) == [(0,2),(0,3),(1,2),(1,3)])
    "right-tie loop order changed"
  let mul := routedMulMain pr vars
  let mulOps := (mul.operations 12).toFlat
  let mw := FlatOperation.witgen (.empty _) default mulOps (toElements input).toArray
  check (holds mulOps mw && mw.size == 24) "products refused / wrong size"
  let env := (ProverEnvironment.fromArray mw (.empty _) default).toEnvironment
  let out : Vector (Ext (ZMod Code.pGold)) 4 := eval env (mul.output 12)
  let wanted := #v[toE a * toE a, toE a * toE b, toE b * toE a, toE b * toE b]
  for j in List.finRange 4 do
    check (decide (toE out[j] = wanted[j])) "right-tie product order/value mismatch"
  for k in [12:24] do
    check (!(holds mulOps (mw.set! k (mw[k]! + 1)))) "product tampering accepted"
    negatives := negatives + 1
  check ((FlatOperation.constraints mulOps).all (fun e => e.degreeBound ≤ 3) &&
    (FlatOperation.interactions mulOps).isEmpty) "product degree/channel regression"
  let emptyRoute : Vector (Fin 4 × Fin 4) 0 := #v[]
  let emptyOps := ((routedEqMain emptyRoute vars).operations 12).toFlat
  check (emptyOps.isEmpty) "empty loop allocated rows"
  IO.println s!"Routing PASS: equal/nonzero, different, 2x2 tie product, empty loop; {negatives} constraint negatives; degree <= 3, no messages."

#eval run
end FlashVerify.Lane.Lookup.K8Claims.RoutingTest
