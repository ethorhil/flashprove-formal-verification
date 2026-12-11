import FlashVerify.Lane.Head.ExportK7
import Lean.Data.Json

/-!
From `fixtures/k7/reply-round.json` (the stored example's `REPLY` round: label, counter, chain value
in and out, message words, nonce, and the public claim), write

* a check: the next chain value by upstream's `Fmt.Chain.queryW` (as `K7Chunk.q7` steps) against the
  file's `next_hex` (the cells use the computed one);
* `fixtures/k7/input.json`: the public cells (commitment 32 bytes, prompt nP, output nO, digIn 32,
  digOut 32) and the chunk row's 29 hint cells (entered 1, no reply 0, element 0, chain value 4
  words, message 3 words, nonce, next chain value 4 words; a word is two 32-bit cells, low first);
  digIn/digOut are `Contract.stateHash` of the cut cells' canonical bytes (`Log.cellBytes`), the
  values `CutHash`/`ChunkSpecR` name: before = (1, 0, 0, 0, 0, ρ), after = (1, 1, e, next) with e
  the message's three words;
* `slice-k7/out/k7.rs`: `Lane.Head.ExportK7.exportK7 lab r nP nO` (the VM-chain chunk, K7-1).

Run from the repo root: `lake env lean tools/k7_fixture.lean`.
-/

open Lean

def jNat (j : Json) (k : String) : IO Nat :=
  match j.getObjValAs? Nat k with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{k}: {e}")

def jNats (j : Json) (k : String) : IO (List Nat) :=
  match j.getObjValAs? (List Nat) k with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{k}: {e}")

def jStr (j : Json) (k : String) : IO String :=
  match j.getObjValAs? String k with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{k}: {e}")

def hexDigit (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else c.toNat - 'A'.toNat + 10

partial def hexBytes : List Char → List Nat
  | a :: b :: rest => (16 * hexDigit a + hexDigit b) :: hexBytes rest
  | _ => []

/-- Little-endian u64 words of a byte list. -/
partial def wordsLE : List Nat → List Nat
  | [] => []
  | l => (l.take 8).foldr (fun b acc => b + 256 * acc) 0 :: wordsLE (l.drop 8)

def wordCells (w : Nat) : List Nat := [w % 2 ^ 32, w / 2 ^ 32]

def cutDigest (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

def main' : IO Unit := do
  let text ← IO.FS.readFile "fixtures/k7/reply-round.json"
  let j ← IO.ofExcept (Json.parse text)
  let lab ← jNat j "lab"
  let r ← jNat j "r"
  let nP ← jNat j "nP"
  let nO ← jNat j "nO"
  let rhoB := hexBytes ((← jStr j "rho_hex").replace "0x" "").toList
  let rho := wordsLE rhoB
  let msg ← jNats j "msg_words"
  let nonce ← jNat j "nonce"
  -- the next chain value by upstream's own query (`K7Chunk.q7`'s step), checked against the file's
  let q := Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, ⟨(rhoB.map UInt8.ofNat).toArray⟩, r⟩
    (FlashVerify.Transcript.Call.wordsBA (msg.map UInt64.ofNat)) .nothing 0 nonce 0
  let nxtB ← match q with
    | some (c, _) => pure (c.rho.toList.map (·.toNat))
    | none => throw (IO.userError "queryW refused")
  let fileNext := hexBytes ((← jStr j "next_hex").replace "0x" "").toList
  IO.println s!"next by queryW = next_hex in the file: {decide (nxtB = fileNext)}"
  let nxt := wordsLE nxtB
  let prompt ← jNats j "prompt"
  let output ← jNats j "output"
  let com := hexBytes ((← jStr j "commitment_hex").replace "0x" "").toList
  unless rho.length = 4 ∧ nxt.length = 4 ∧ msg.length = 3 ∧ com.length = 32 ∧ prompt.length = nP ∧
      output.length = nO do
    throw (IO.userError "fixture shape")
  let x0 := [1, 0, 0, 0, 0] ++ rho.flatMap wordCells
  let x1 := [1, 1] ++ msg ++ nxt.flatMap wordCells
  let pub := com ++ prompt ++ output ++ cutDigest x0 ++ cutDigest x1
  let prover := x0 ++ msg.flatMap wordCells ++ wordCells nonce ++ nxt.flatMap wordCells
  let out := Json.mkObj [("public", toJson pub), ("prover", toJson prover),
    ("note", "written by tools/k7_fixture.lean from fixtures/k7/reply-round.json")]
  IO.FS.writeFile "fixtures/k7/input.json" (out.compress ++ "\n")
  IO.println s!"input.json: {pub.length} public, {prover.length} prover cells; lab {lab} r {r} nP {nP} nO {nO}"
  IO.FS.createDirAll "slice-k7/out"
  FlashVerify.Lane.Head.ExportK7.exportK7 lab r nP nO "slice-k7/out/k7.rs"
  IO.println "slice-k7/out/k7.rs written"

set_option maxHeartbeats 0 in
#eval main'
