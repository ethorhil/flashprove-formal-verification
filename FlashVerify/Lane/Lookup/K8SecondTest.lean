import FlashVerify.Lane.Lookup.K8Second
import FlashVerify.Lane.Lookup.K8Arith
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.Second.Test
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Lean
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option stderrAsMessages false

def check (b : Bool) (what : String) : IO Unit :=
  unless b do throw (IO.userError what)
def holds (ops : List (FlatOperation (ZMod Code.pGold)))
    (a : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray a (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun c => c.eval env == 0
def degrees (ops : List (FlatOperation (ZMod Code.pGold))) : IO Unit :=
  check ((FlatOperation.constraints ops).all (·.degreeBound ≤ 3) &&
    (FlatOperation.interactions ops).isEmpty) "degree/message regression"
def negatives (ops : List (FlatOperation (ZMod Code.pGold)))
    (a : Array (ZMod Code.pGold)) (first stop : Nat) : IO Nat := do
  for j in [first:stop] do
    check (!(holds ops (a.set! j (a[j]!+1)))) s!"tampered cell {j} accepted"
  return stop-first

def pointTest {n : Nat} (i : Points n (ZMod Code.pGold)) : IO Nat := do
  let start := 9+9*n
  let vars : Var (Points n) (ZMod Code.pGold) := varFromOffset (Points n) 0
  let ops := ((pointsMain vars).operations start).toFlat
  let row := FlatOperation.witgen (.empty _) default ops (toElements i).toArray
  check (row.size == start && (FlatOperation.constraints ops).length == 6+6*n)
    "points allocation changed"
  check (holds ops row) "honest point circuit refused"
  degrees ops
  negatives ops row 0 row.size

def powerTest {n : Nat} (i : Powers (n+1) (ZMod Code.pGold)) : IO Nat := do
  let start := 3+6*(n+1)
  let vars : Var (Powers (n+1)) (ZMod Code.pGold) := varFromOffset (Powers (n+1)) 0
  let ops := ((powersMain vars).operations start).toFlat
  let row := FlatOperation.witgen (.empty _) default ops (toElements i).toArray
  check (row.size == start && (FlatOperation.constraints ops).length == 6*(n+1))
    "powers allocation changed"
  check (holds ops row) "honest power circuit refused"
  degrees ops
  -- theta is unused for the singleton [1]; every other source cell is checked.
  negatives ops row (if n == 0 then 3 else 0) row.size

def arithTest {n : Nat} (t : Arith.Term n) (xs : Vector E n) (expected : E) : IO Nat := do
  let c := Arith.circuit t
  let input : Arith.Inputs n (ZMod Code.pGold) := xs.map Self.readExt
  let vars := varFromOffset (Arith.Inputs n) 0
  let ops := ((c.main vars).operations (3*n)).toFlat
  let row := FlatOperation.witgen (.empty _) default ops
    (toElements (M := Arith.Inputs n) input).toArray
  check (holds ops row) "honest arithmetic circuit refused"
  degrees ops
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  let out := eval env (c.output vars (3*n))
  check (toE out == K8Word.readE expected) "arithmetic output differs from upstream"
  negatives ops row (3*n) row.size

def assertionTest (nz : Bool) (a b : E) (honest : Bool) : IO Nat := do
  let t : Arith.Term 2 := .sub (.source 0) (.source 1)
  let c := Arith.assertion t nz
  let input : Arith.Inputs 2 (ZMod Code.pGold) := #v[Self.readExt a,Self.readExt b]
  let vars := varFromOffset (Arith.Inputs 2) 0
  let ops := ((c.main vars).operations 6).toFlat
  let row := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
  degrees ops
  check (holds ops row == honest) "arithmetic assertion accepted/refused incorrectly"
  if honest then
    let neg ← negatives ops row 6 row.size
    if !nz then
      check (!(holds ops (row.set! 0 (row[0]!+1)))) "equality source tamper accepted"
      return neg+1
    return neg
  return 1

def readWord (j : Json) : IO E := do
  let a ← IO.ofExcept (fromJson? j : Except String (Array Nat))
  check (a.size == 3 && a.all (· < Code.pGold)) "noncanonical fixture operand"
  return ⟨UInt64.ofNat a[0]!,UInt64.ofNat a[1]!,UInt64.ofNat a[2]!⟩
def readWords (j : Json) : IO (Array E) := do
  let a ← IO.ofExcept (fromJson? j : Except String (Array Json))
  a.mapM readWord

def stored (path : String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  check ((← IO.ofExcept (j.getObjValAs? String "source_sha256")) ==
    "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2") "wrong checkpoint"
  let n ← IO.ofExcept (j.getObjValAs? Nat "n")
  let lidb ← IO.ofExcept (j.getObjValAs? Nat "lidb")
  let e ← readWords (← IO.ofExcept (j.getObjVal? "e"))
  let zy ← readWords (← IO.ofExcept (j.getObjVal? "zy"))
  let zx ← readWords (← IO.ofExcept (j.getObjVal? "zx"))
  let zkData ← IO.ofExcept (j.getObjValAs? (Array Json) "zk")
  let zk ← zkData.mapM readWords
  let g0 : Forest.Heard := default
  let tl0 : HTailF2 := {}
  let g := { g0 with e := e, zy := zy, zx := zx, zk := zk }
  let tl := { tl0 with z1 := { tl0.z1 with call := { tl0.z1.call with n := n } }, lidb := lidb }
  check (tl.pointsHeld g) "stored points fail upstream"
  let mut neg ← pointTest (pointsInput tl g)
  -- Actual record mutations exercise extraction as well as circuit sources.
  for q in [0,1] do
    let bad := { g with zk := g.zk.modify q fun z => z.modify 0 (addE · oneE) }
    let i := pointsInput tl bad
    let vars := varFromOffset (Points n) 0
    let ops := ((pointsMain vars).operations (9+9*n)).toFlat
    check (!(tl.pointsHeld bad) && !(holds ops (toElements i).toArray)) "record point substitution passed"
    neg := neg+1
  let c4 ← readWords (← IO.ofExcept (j.getObjVal? "c4"))
  let c5 ← readWords (← IO.ofExcept (j.getObjVal? "c5"))
  let theta ← readWord (← IO.ofExcept (j.getObjVal? "theta"))
  check (c4.size == c5.size && c4.size > 0) "invalid coefficient sample lengths"
  let k := c4.size-1
  let i : Powers (k+1) (ZMod Code.pGold) := ⟨Self.readExt theta,
    Vector.ofFn fun p => Self.readExt (c4.getD p.val zeroE),
    Vector.ofFn fun p => Self.readExt (c5.getD p.val zeroE)⟩
  neg := neg + (← powerTest i)
  let eqs ← IO.ofExcept (j.getObjValAs? (Array Json) "eq_samples")
  let mut eqCases := 0
  for sample in eqs do
    let z ← readWords (← IO.ofExcept (sample.getObjVal? "z"))
    let sampleCases ← IO.ofExcept (sample.getObjValAs? (Array Json) "cases")
    for c in sampleCases do
      let idx ← IO.ofExcept (c.getObjValAs? Nat "idx")
      let expected ← readWord (← IO.ofExcept (c.getObjVal? "expected"))
      check (eqPlainF z idx == expected) "stored equality sample changed"
      neg := neg + (← arithTest (Arith.eqTerm z.size idx) z.toVector expected)
      eqCases := eqCases+1
  IO.println s!"Stored second-test components PASS: {n} point coordinates, {c4.size} powers, {eqCases} equality weights; {neg} constraint negatives."

def edges : IO Unit := do
  let z := Self.readExt zeroE
  let o := Self.readExt oneE
  let p : Points 0 (ZMod Code.pGold) := ⟨o,z,z,#v[],#v[],#v[]⟩
  let mut neg ← pointTest p
  neg := neg + (← powerTest (⟨z,#v[o],#v[o]⟩ : Powers 1 (ZMod Code.pGold)))
  neg := neg + (← powerTest (⟨z,#v[o,z,z,z],#v[o,z,z,z]⟩ : Powers 4 (ZMod Code.pGold)))
  neg := neg + (← powerTest (⟨o,#v[o,o,o,o],#v[o,o,o,o]⟩ : Powers 4 (ZMod Code.pGold)))
  neg := neg + (← assertionTest false zeroE zeroE true)
  neg := neg + (← assertionTest false zeroE oneE false)
  neg := neg + (← assertionTest true oneE zeroE true)
  neg := neg + (← assertionTest true zeroE zeroE false)
  let z0 : Vector E 0 := #v[]
  neg := neg + (← arithTest (Arith.eqTerm 0 999) z0 oneE)
  let z1 : Vector E 1 := #v[zeroE]
  neg := neg + (← arithTest (Arith.eqTerm 1 0) z1 oneE)
  neg := neg + (← arithTest (Arith.eqTerm 1 1) z1 zeroE)
  let z2 : Vector E 2 := #v[oneE,zeroE]
  for idx in [0,1,2,3,4,999] do
    neg := neg + (← arithTest (Arith.eqTerm 2 idx) z2 (eqPlainF z2.toArray idx))
  let a : E := ⟨2,3,4⟩
  neg := neg + (← arithTest ((Arith.Term.source (⟨0,by decide⟩ : Fin 1)).pow 9)
    #v[a] (powE a 9))
  IO.println s!"Second-test edges PASS: zero/one challenges, empty point, singleton power, assertions and bit order; {neg} constraint negatives."

def run : IO Unit := do
  edges
  let some path ← IO.getEnv "K8_SECOND_FIXTURE"
    | IO.println "SKIP stored replay: K8_SECOND_FIXTURE not set (NUC-only fixture; edge tests above ran)"
  stored path
#eval run
end FlashVerify.Lane.Lookup.K8Claims.Second.Test
