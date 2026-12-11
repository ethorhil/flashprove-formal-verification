import FlashVerify.Pilot.K3S
import Lean.Data.Json

/-!
From `fixtures/k3/tie-rounds.json` (the stored tie rounds 5..7 of the proof's first chain), compute
the K3 chunk's cells (`Pilot.K3Chunk.In`): the cut-in `K3Cut` (slot counter 0 = `F.next` at the
tie, the stored chain value and counter, the factor `a`; claim/ε/last 0; **an empty log prefix**:
digest = `logIV`, no blocks, empty tail), the three rounds' message words, nonces, next chain values
and drawn ε, β; then `K3S.q3`'s three steps on these values and the cut-out `K3Cut` (counter + 7,
claim, ε, β, chain value, counter + 3, factor, the log's digest / blocks / tail of the 89 event
cells). Digests: `Contract.stateHash (Log.cellBytes cells)`. Writes `fixtures/k3/input.json`
(public = pub ++ digIn ++ digOut; prover = the row's hint cells in `In` order, ending with the
log update's claimed digest and tail, which the row pulls from the log table) and prints a summary.
Test data only. `lake env lean tools/k3_fixture.lean`.
-/

open Lean FlashVerify.Pilot.K3S FlashVerify.Pilot.K3Log

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

partial def wordsLE : List Nat → List Nat
  | [] => []
  | l => (l.take 8).foldr (fun b acc => b + 256 * acc) 0 :: wordsLE (l.drop 8)

def wc (w : Nat) : List Nat := [w % 2 ^ 32, w / 2 ^ 32]
def eCells (e : OnBytes.E) : List Nat := [e.c0.toNat, e.c1.toNat, e.c2.toNat]
def bytesWords (b : ByteArray) : List Nat := wordsLE (b.toList.map (·.toNat))
def digestCells (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

/-- The log of a stream from the empty prefix: digest words, closed blocks, tail. -/
def logOf (stream : List Nat) : List Nat × Nat × List Nat :=
  let ch := FlashVerify.Log.chunks10 stream
  let dig := ch.1.foldl (fun d b => FlashVerify.Contract.stateHash (d ++ FlashVerify.Log.cellBytes b))
    (Fmt.zeroBytes 32)
  (bytesWords dig, ch.1.length, ch.2)

def cutCells (s : K3S) (dig : List Nat) (cnt : Nat) (tail : List Nat) : List Nat :=
  [s.next] ++ eCells s.claim ++ eCells s.eps ++ eCells s.last ++ (bytesWords s.rho).flatMap wc ++ [s.r] ++
    eCells s.fac ++ dig.flatMap wc ++ [cnt] ++ (tail ++ List.replicate (10 - tail.length) 0) ++ [tail.length]

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k3/tie-rounds.json"))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let a ← IO.ofExcept (j.getObjValAs? (List Nat) "a")
  let r0 := rs[2]!
  let lab ← IO.ofExcept (r0.getObjValAs? Nat "lab")
  let rho0 ← IO.ofExcept (r0.getObjValAs? String "rho_hex")
  let rr ← IO.ofExcept (r0.getObjValAs? Nat "r")
  let kd : ℕ → Fmt.Kind := fun k => match k with | 0 => .join | 1 => .elems | _ => .nothing
  let Kb : ℕ → ℕ := fun k => match k with | 0 => 5 | 1 => 9 | _ => 0
  let Q := q3 lab kd (fun _ => 0) Kb
  let fac := OnBytes.E.ofTriple (UInt64.ofNat a[0]!, UInt64.ofNat a[1]!, UInt64.ofNat a[2]!)
  let s0 : K3S := ⟨0, OnBytes.zeroE, OnBytes.zeroE, OnBytes.zeroE, ⟨(hexBytes rho0.toList).toArray⟩, rr, fac, []⟩
  let mut s := s0
  let mut msgs : List (List Nat) := []
  let mut nexts : List (List Nat) := []
  for k in [0, 1, 2] do
    let rk := rs[k + 2]!
    let ws ← IO.ofExcept (rk.getObjValAs? (List Nat) "msg_words")
    match Q.step k s (ws.map UInt64.ofNat, 0) with
    | none => throw (IO.userError s!"step {k} refused")
    | some s' =>
      msgs := msgs ++ [ws]
      nexts := nexts ++ [bytesWords s'.rho]
      s := s'
  let (dig, cnt, tail) := logOf (s.ev.flatMap FlashVerify.Pilot.Ser.enc)
  let xIn := cutCells s0 (bytesWords (Fmt.zeroBytes 32)) 0 []
  let xOut := cutCells s dig cnt tail
  let pub : List Nat := List.replicate 32 0 ++ [0] ++ [0]
  let pubC := pub ++ digestCells xIn ++ digestCells xOut
  let prover := xIn ++ (msgs.flatMap fun m => m.flatMap wc) ++ [0, 0, 0, 0, 0, 0] ++ nexts.flatten.flatMap wc ++
    eCells s.eps ++ eCells s.last ++ dig.flatMap wc ++ (tail ++ List.replicate (10 - tail.length) 0)
  IO.println s!"cut in {xIn.length} cells, cut out {xOut.length}; events {(s.ev.flatMap FlashVerify.Pilot.Ser.enc).length} cells, {cnt} blocks, tail {tail.length}"
  IO.println s!"public {pubC.length}, prover {prover.length}"
  IO.FS.writeFile "fixtures/k3/input.json" ((Json.mkObj [("public", toJson pubC), ("prover", toJson prover),
    ("note", "tools/k3_fixture.lean from fixtures/k3/tie-rounds.json; pub placeholder (nP = nO = 1); log prefix empty")]).compress ++ "\n")

set_option maxHeartbeats 0 in
#eval main'
