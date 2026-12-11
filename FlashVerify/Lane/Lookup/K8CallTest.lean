import FlashVerify.Lane.Lookup.K8Call
import Lean.Data.Json

/-! Executable witness/constraint and upstream fixture tests; no Plonky3 claim. -/
namespace FlashVerify.Lane.Lookup.K8Call.Test
open FlashVerify.E3 FlashVerify.Narrow FlashVerify.Transcript

set_option maxRecDepth 8000

def fromWords (x : OnBytes.E) : Ext (F P) := ⟨x.c0.toNat, x.c1.toNat, x.c2.toNat⟩
def sameWords (x : Ext (F P)) (y : OnBytes.E) : Bool :=
  x.c0.val == y.c0.toNat && x.c1.val == y.c1.toNat && x.c2.val == y.c2.toNat
def colVars : Var ColumnIn (F P) := varFromOffset ColumnIn 0
def colOps := ((columnMain colVars).operations 11).toFlat
def holds (ops : List (FlatOperation (F P))) (row : Array (F P)) : Bool :=
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

def wordOk (w : Word (F P)) : Bool := w.lo.val < 2^32 && w.hi.val < 2^32

/-- Evaluate the existing channels' mathematical guarantees on every pulled
message. This is an interpreter oracle check, not an ensemble balance proof. -/
def pullsHold (ops : List (FlatOperation (F P))) (row : Array (F P)) : Bool :=
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  (FlatOperation.interactions ops).all fun v =>
    let cells := (v.msg.map (Expression.eval env)).toArray
    if v.channel.name == "xor64" && cells.size == 6 then
      let m : XMsg (F P) := fromElements (Vector.ofFn fun k => cells[k.val]!)
      wordOk m.x && wordOk m.y && wordOk m.z && m.z.toU == (m.x.toU ^^^ m.y.toU)
    else if v.channel.name == "blake2b_f" && cells.size == 72 then
      let m : FMsg (F P) := fromElements (Vector.ofFn fun k => cells[k.val]!)
      m.h.toList.all wordOk && m.m.toList.all wordOk && m.out.toList.all wordOk &&
        wordOk m.t0 && wordOk m.t1 && wordOk m.f0 && wordOk m.f1 &&
        m.out.toList.map Word.toU ==
          (FPull.cvSplit (p := P) (Run.Blake2b.compress (stateW m) (blockW m)).h).toList.map Word.toU
    else false
def expected (ws : Vector UInt64 4) (theta : OnBytes.E) : OnBytes.E :=
  OnBytes.Model.HTailF2.foldColumn (Fmt.tritsOf ws.toList 128).toArray 0 128
    ((Array.range 128).map (OnBytes.powE theta))
def colRow (ws : Vector UInt64 4) (theta : OnBytes.E) : Array (F P) :=
  let i : ColumnIn (F P) := ⟨ws.map GPull.splitV, fromWords theta⟩
  FlatOperation.witgen (.empty _) default colOps (toElements i).toArray
def checkColumn (ws : Vector UInt64 4) (theta : OnBytes.E) : Bool :=
  let row := colRow ws theta
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  let out := ProvableStruct.eval env ((columnMain colVars).output 11)
  row.size == 471 && holds colOps row && sameWords out (expected ws theta)

def must {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def hexBytes (s : String) : IO ByteArray := do
  let chars := s.toLower.toList.toArray
  unless chars.size % 2 == 0 do throw (IO.userError "odd hex string")
  let mut b := ByteArray.empty
  for k in [:chars.size / 2] do
    let a := chars[2*k]!
    let c := chars[2*k+1]!
    unless (a.isDigit || ('a' ≤ a && a ≤ 'f')) &&
        (c.isDigit || ('a' ≤ c && c ≤ 'f')) do throw (IO.userError "invalid hex")
    b := b.push (UInt8.ofNat (16 * a.toNat - 16 * (if a.isDigit then 48 else 87) +
      c.toNat - (if c.isDigit then 48 else 87)))
  return b

def callVars : Var (Input 0) (F P) := varFromOffset (Input 0) 0

def checkCall (lab i j : Nat) (rho next : ByteArray) (ws : Array Nat) (theta : OnBytes.E) : IO Unit := do
  let inp : Input 0 (F P) := ⟨⟨Vector.ofFn (fun k => GPull.splitV (Fmt.wordAt rho (8*k.val))),
    #v[], GPull.splitV 0⟩, fromWords theta⟩
  let c := main 0 lab i 0 j (by decide) callVars
  let ops := (c.operations 13).toFlat
  let row := FlatOperation.witgen (.empty _) default ops (toElements inp).toArray
  unless c.localLength == 944 && row.size == 957 &&
      (FlatOperation.constraints ops).length == 1448 do
    throw (IO.userError "call layout changed")
  unless holds ops row && pullsHold ops row do throw (IO.userError "call constraints/pulls rejected")
  let env := (ProverEnvironment.fromArray row (.empty _) default).toEnvironment
  let out := ProvableStruct.eval env (c.output 13)
  let hashOut := eval env ((Call.main 0 lab i .entries 0 j callVars.call).output 13)
  let actual := hashOut.toList.map Word.toU
  -- Each real call j >= 1 starts at verifier-message word 8*j - 4 (work = 0).
  let fixture : Vector UInt64 8 := Vector.ofFn fun k =>
    if j == 0 then
      if k.val < 4 then Fmt.wordAt next (8*k.val) else UInt64.ofNat ws[k.val-4]!
    else UInt64.ofNat ws[8*j-4+k.val]!
  unless actual == fixture.toList do throw (IO.userError s!"call {j}: hash words differ from fixture")
  unless Call.wordsBA actual == Fmt.call lab rho i ByteArray.empty .entries 0 0 j do
    throw (IO.userError s!"call {j}: hash differs from upstream")
  let a : Vector UInt64 4 := Vector.ofFn fun k => fixture[k.val]'(by omega)
  let b : Vector UInt64 4 := Vector.ofFn fun k => fixture[4+k.val]'(by omega)
  unless sameWords out.first (expected a theta) && sameWords out.second (expected b theta) do
    throw (IO.userError s!"call {j}: column mismatch")
  unless (FlatOperation.interactions ops).length == 5 do
    throw (IO.userError "expected four XOR pulls and one compression pull")
  unless (FlatOperation.interactions ops).all (fun v => v.msg.toList.all (fun e => e.degreeBound ≤ 2)) do
    throw (IO.userError "lookup message degree exceeds 2")
  unless (FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3) do
    throw (IO.userError "constraint degree exceeds 3")
  if j == 1 then
    -- Changed rho/nonce, salt-XOR outputs and compression outputs, with stale witnesses.
    for k in [:10] do
      if pullsHold ops (row.set! k (row[k]! + 1)) then
        throw (IO.userError s!"changed transcript input {k} accepted")
    for k in [13:37] do
      if pullsHold ops (row.set! k (row[k]! + 1)) then
        throw (IO.userError s!"changed hash cell {k} accepted")

def fixtures : IO Unit := do
  let draws ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/draw-words.json"))
  let payload ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/payload.json"))
  let ws ← must (draws.getObjValAs? (Array Nat) "words")
  let rounds ← must (payload.getObjValAs? (Array Lean.Json) "rounds")
  let r := rounds[0]!
  let rho ← hexBytes (← must (r.getObjValAs? String "rho_hex"))
  let next ← hexBytes (← must (r.getObjValAs? String "next_hex"))
  let lab ← must (r.getObjValAs? Nat "lab")
  let i ← must (r.getObjValAs? Nat "round_index_hashed")
  unless ws.size == 96344 && rho.size == 32 && next.size == 32 do
    throw (IO.userError "unexpected fixture shape")
  let challenges : Array OnBytes.E := #[OnBytes.zeroE, OnBytes.oneE,
    OnBytes.E.mk3 2 3 5, OnBytes.E.mk3 18446744069414584320 7 11]
  for k in [:64] do
    let start := 4 * (k * (ws.size / 4 - 1) / 63)
    let words : Vector UInt64 4 := Vector.ofFn fun q => UInt64.ofNat ws[start+q.val]!
    for theta in challenges do
      unless checkColumn words theta do throw (IO.userError s!"column {start/4} mismatch")
  let first : Vector UInt64 4 := Vector.ofFn fun q => UInt64.ofNat ws[q.val]!
  let row := colRow first (OnBytes.E.mk3 2 3 5)
  for k in [11:471] do
    if holds colOps (row.set! k (row[k]! + 1)) then
      throw (IO.userError s!"tampered column cell {k} accepted")
  -- Both limb bounds are enforced by the two ToBits gadgets.
  for k in [:8] do
    if holds colOps (row.set! k (2^32)) then throw (IO.userError "oversized limb accepted")
  for j in #[0, 1, 2, 17, 401, 4096, 12042] do
    for theta in challenges do checkCall lab i j rho next ws theta
  IO.println "K8-4 PASS: 256 fixture columns, 28 call witness/pull-guarantee cases (including call 0), 460 local-cell, 8 limb-bound, 136 hash/input negatives; degree checks passed."

#eval fixtures
end FlashVerify.Lane.Lookup.K8Call.Test
