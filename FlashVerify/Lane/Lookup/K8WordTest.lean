import FlashVerify.Lane.Lookup.K8Word
import Lean.Data.Json

/-! Executable tests of the real witness program and expanded constraints.
Run from the repository root with `lake env lean --tstack=262144`.
These are constraint/interpreter tests, not Plonky3 proof-verification tests. -/

namespace FlashVerify.Lane.Lookup.K8Word.Test
open FlashVerify.E3

def fromWords (x : OnBytes.E) : Ext (F P) := ⟨x.c0.toNat, x.c1.toNat, x.c2.toNat⟩

def sameWords (x : Ext (F P)) (y : OnBytes.E) : Bool :=
  x.c0.val == y.c0.toNat && x.c1.val == y.c1.toNat && x.c2.val == y.c2.toNat

def ops := ((main inputVars).operations 70).toFlat
def constraints := FlatOperation.constraints ops

def holds (row : Array (F P)) : Bool :=
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  constraints.all fun e => e.eval env == 0

def rowFor (w : UInt64) (theta acc : OnBytes.E) : Array (F P) :=
  let i : Input (F P) := ⟨wordBits w, fromWords theta, fromWords acc⟩
  FlatOperation.witgen (.empty _) default ops (toElements i).toArray

def expected (w : UInt64) (theta acc : OnBytes.E) : OnBytes.E :=
  let v := (Array.range 32).map (OnBytes.powE theta)
  let s := OnBytes.Model.HTailF2.foldColumn (wordTrits w) 0 32 v
  OnBytes.maddE s acc (OnBytes.powE theta 32)

def checkWord (w : UInt64) (theta acc : OnBytes.E) : Bool :=
  let row := rowFor w theta acc
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  let o := ProvableStruct.eval env ((main inputVars).output 70)
  row.size == 121 && holds row && sameWords o (expected w theta acc)

def must {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def fixtures : IO Unit := do
  let draws ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/draw-words.json"))
  let payload ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/payload.json"))
  let words ← must (draws.getObjValAs? (Array Nat) "words")
  let rounds ← must (payload.getObjValAs? (Array Lean.Json) "rounds")
  let trits ← must ((rounds[0]!).getObjValAs? (Array Int) "drawn_trits")
  let count ← must (draws.getObjValAs? Nat "trit_count")
  unless count == trits.size && words.size * 32 == count && words.size > 0 do
    throw (IO.userError "fixture dimensions differ")
  -- Decode every fixture word against the independent signed-trit payload.
  for k in [:words.size] do
    unless words[k]! < 2^64 do throw (IO.userError s!"word {k} is out of range")
    let w := UInt64.ofNat words[k]!
    for j in [:32] do
      unless Fmt.tritAt w j == trits[32*k+j]! do
        throw (IO.userError s!"fixture trit mismatch at {k}:{j}")
  let challenges : Array OnBytes.E := #[OnBytes.zeroE, OnBytes.oneE,
    OnBytes.E.mk3 2 3 5, OnBytes.E.mk3 18446744069414584320 7 11]
  let acc := OnBytes.E.mk3 13 17 19
  -- Spread 64 real words over the entire fixture, including both endpoints.
  for k in [:64] do
    let idx := k * (words.size - 1) / 63
    for theta in challenges do
      unless checkWord (UInt64.ofNat words[idx]!) theta acc do
        throw (IO.userError s!"gadget mismatch at fixture word {idx}")
  let edges : Array UInt64 := #[0, 1, 2, 3, 18446744073709551615,
    6148914691236517205, 12297829382473034410, 9223372036854775808]
  for w in edges do
    for theta in challenges do
      unless checkWord w theta acc do throw (IO.userError "edge-word gadget mismatch")
  let row := rowFor (UInt64.ofNat words[0]!) (OnBytes.E.mk3 2 3 5) acc
  -- Every input-bit boolean check and every local witness cell must be bound.
  for j in [:64] do
    unless !(holds (row.set! j 2)) do throw (IO.userError s!"non-boolean bit {j} accepted")
  for j in [70:121] do
    unless !(holds (row.set! j (row[j]! + 1))) do
      throw (IO.userError s!"tampered local cell {j} accepted")
  IO.println s!"K8-2 PASS: {words.size} words / {count} decoded trits; 256 fixture and 32 edge gadget cases; 115 constraint negatives."

#eval fixtures

end FlashVerify.Lane.Lookup.K8Word.Test
