import FlashVerify.Lane.Lookup.K8Self
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.Self.Test
open FlashVerify.E3 OnBytes OnBytes.Model
open VerifiableInference.Desc.First.TailClaims
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option stderrAsMessages false

def check (b : Bool) (s : String) : IO Unit :=
  unless b do throw (IO.userError s)
def must {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok v => pure v
  | .error e => throw (IO.userError e)
def holds (ops : List (FlatOperation (ZMod Code.pGold))) (r : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray r (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

/-- Check one entire generated CLean witness, then alter its source and local
cells. These are constraint-interpreter checks, not Plonky3 proof tests. -/
def testCells {n k : Nat} (i : Cells n k (ZMod Code.pGold)) : IO Nat := do
  let vars : Var (Cells n k) (ZMod Code.pGold) := varFromOffset (Cells n k) 0
  let start := 3*n + 6*k
  let ops := ((Self.main true vars).operations start).toFlat
  let witness := FlatOperation.witgen (.empty _) default ops (toElements i).toArray
  check (holds ops witness) "honest self-test circuit refused"
  check (witness.size == start + 3*n) "unexpected self-test allocation"
  check ((FlatOperation.constraints ops).length == 1 + 3*n + 3*k) "constraint count"
  check ((FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3) &&
    (FlatOperation.interactions ops).isEmpty) "degree/message regression"
  let mut negatives := 0
  -- Mutate all locals for these small test batches. Large synthetic records
  -- use bounded windows below, never an enormous unrolled guard.
  for j in [start:witness.size] do
    check (!(holds ops (witness.set! j (witness[j]! + 1)))) "inverse tamper accepted"
    negatives := negatives + 1
  for j in [:n] do
    let a := witness.set! (3*j) 0
    let b := a.set! (3*j+1) 0
    let c := b.set! (3*j+2) 0
    check (!(holds ops c)) "zero source weight accepted"
    negatives := negatives + 1
  for j in [3*n:start] do
    check (!(holds ops (witness.set! j (witness[j]! + 1)))) "slot source tamper accepted"
    negatives := negatives + 1
  let invalidOps := ((Self.main false vars).operations start).toFlat
  let invalidWitness := FlatOperation.witgen (.empty _) default invalidOps (toElements i).toArray
  check (!(holds invalidOps invalidWitness)) "invalid shape accepted"
  return negatives + 1

def sampledCells (nz saved : Array E) : Cells nz.size saved.size (ZMod Code.pGold) :=
  ⟨Vector.ofFn fun j => readExt nz[j], Vector.ofFn fun j => readExt saved[j],
   Vector.ofFn fun j => readExt saved[j]⟩

def recordHolds (tl : HTailF2) (nU : Array Nat) (F : Fork) : Bool :=
  let i := selfInput tl nU F
  let vars := varFromOffset (Cells (selfPlan tl nU F).words.length tl.lsTail.size) 0
  let ops := ((Self.main (selfValid tl nU F) vars).operations (toElements i).size).toFlat
  holds ops (FlatOperation.witgen (.empty _) default ops (toElements i).toArray)

def testRecord (tl : HTailF2) (nU : Array Nat) (F : Fork) : IO (Nat × Nat) := do
  let plan := selfPlan tl nU F
  check (selfValid tl nU F && plan.check) "record-derived self plan refused"
  check ((selfTestP tl nU F).isOk) "upstream self-test refused"
  let words := plan.words.toArray
  let saved := slotWindow tl F
  let mut batches := 0
  let mut negatives := 0
  for a in [:words.size:32] do
    let sub := words.extract a (min words.size (a+32))
    negatives := negatives + (← testCells (sampledCells sub (saved.extract 0 16)))
    batches := batches + 1
  -- The unsliced synthetic record also checks that the record-derived input,
  -- lengths and order are exactly what main consumes.
  check (recordHolds tl nU F) "whole synthetic record refused"
  let bad := { tl with nUF := nU.push 0 }
  check (!(selfValid bad nU F)) "nU shape change ignored"
  let short := { F with LS := #[] }
  if tl.slotB > tl.slotA then
    check (!(selfValid tl nU short)) "truncated slot array accepted"
    check (!(recordHolds tl nU short)) "truncated slot input passed constraints"
    let altered := { F with LS := F.LS.modify tl.slotA (fun x => addE x oneE) }
    check (!(recordHolds tl nU altered) && !(selfTestP tl nU altered).isOk)
      "actual record slot substitution passed"
    negatives := negatives + 2
  let zeroLinked := { F with trees := F.trees.modify tl.ix.ZZ fun X =>
    { X with rows := X.rows.modify tl.zzRowReads fun r =>
      { r with L := r.L.modify 0 (fun _ => zeroE) } } }
  if tl.mz > 0 then
    check (!(recordHolds tl nU zeroLinked) && !(selfTestP tl nU zeroLinked).isOk)
      "actual record nonzero source substitution passed"
    negatives := negatives + 1
  return (batches, negatives)

def readWord (j : Lean.Json) : IO E := do
  let a ← IO.ofExcept (Lean.fromJson? j : Except String (Array Nat))
  check (a.size == 3 && a.all (· < Code.pGold)) "noncanonical fixture field"
  pure ⟨UInt64.ofNat a[0]!, UInt64.ofNat a[1]!, UInt64.ofNat a[2]!⟩

def stored (path : String) : IO Unit := do
  let j ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let hash ← IO.ofExcept (j.getObjValAs? String "source_sha256")
  check (hash == "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2")
    "wrong preclaim source"
  let cats ← IO.ofExcept (j.getObjVal? "categories")
  let slotData ← IO.ofExcept (j.getObjVal? "slot_window")
  let ss ← IO.ofExcept (slotData.getObjValAs? (Array Lean.Json) "samples")
  let saved ← ss.mapM readWord
  let mut checked := 0
  let mut neg := 0
  let mut batches := 0
  for name in ["units", "digits", "linked", "planes", "symbols"] do
    let cat ← IO.ofExcept (cats.getObjVal? name)
    let words ← IO.ofExcept (cat.getObjValAs? (Array Lean.Json) "samples")
    let nz ← words.mapM readWord
    IO.eprintln s!"stored {name}: {nz.size} weights"
    for a in [:nz.size:32] do
      neg := neg + (← testCells (sampledCells (nz.extract a (min nz.size (a+32))) saved))
      batches := batches + 1
      IO.eprintln s!"stored {name}, batch {a}: passed"
    checked := checked + nz.size
  IO.println s!"Stored preclaim: {checked} sampled source weights, five categories, {batches} batches; {neg} constraint negatives."

def runEdges : IO Unit := do
  check (!(interval #[] 1 0).check) "empty interval lost its bounds guard"
  check ((interval #[] 0 0).check) "valid empty interval refused"
  let emptyCells : Cells 0 0 (ZMod Code.pGold) := ⟨#v[], #v[], #v[]⟩
  let z ← testCells emptyCells
  -- Unlike the nonzero-and-equal gadget, saved slots may be zero.
  let zs : Cells 0 1 (ZMod Code.pGold) := ⟨#v[], #v[⟨0,0,0⟩], #v[⟨0,0,0⟩]⟩
  let s ← testCells zs
  IO.println s!"Self-test edges PASS: {z+s} constraint negatives; empty/zero-slot/bounds cases."

def runStored : IO Unit := do
  let some path ← IO.getEnv "K8_SELF_FIXTURE"
    | throw (IO.userError "Set K8_SELF_FIXTURE to tools/k8_self_fixture.py's scratch output")
  stored path

#eval runEdges
#eval runStored
end FlashVerify.Lane.Lookup.K8Claims.Self.Test
