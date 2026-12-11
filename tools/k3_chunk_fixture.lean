import FlashVerify.Lane.Lookup.K3ChunkKey
import FlashVerify.Lane.Lookup.K3ChunkProof
import Lean.Data.Json

/-!
K3-C (MS-1): the honest input of one chunk of a K3 place chunk kind (`Lane.Lookup.K3Chunk`), from
stored rounds: the key place `key:c1:l0:p2` (`fixtures/key/key_c1_l0_p2/payload.json`) or the proof
place `proof:c1:l0:p2` (`fixtures/k3/place-rounds.json`).

Env: K3C_PLACE (`key` or `proof`), K3C_OFF (first position), K3C_N (rounds, default: to the end for
`proof`, 512 for `key`), K3C_OUT (output JSON).
For each round `p` of the chunk it checks the stored round against **the sequence's step**
(`(placeQ lab shapes plan).step p`: upstream's `queryW` at the plan's shape): chain value in,
counter in, next value and counter out; and the drawn elements against upstream's `drawRound` on
the round's verifier blocks. Then the cut cells in/out (`TCut`: 4 words, counter), their digests
(`Contract.stateHash` of the canonical cell bytes: computed, never supplied), and the hint rows
(`k3r`, width `hW mN mD`: message `2 mN`, nonce 2, next 8, drawn `3 mD`).
Writes `{"public": pub ++ digIn ++ digOut, "prover": k3in ++ k3r}` (nP = nO = 1, pub zeros).
Test data only. `lake env lean --tstack=262144 tools/k3_chunk_fixture.lean`.
-/

open Lean FlashVerify.Pilot.ChunkVmM FlashVerify.Lane.Lookup.K3Chunk
open FlashVerify.Transcript.Call (wordsBA)

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

partial def wordsLE : List Nat → List Nat
  | [] => []
  | l => (l.take 8).foldr (fun b acc => b + 256 * acc) 0 :: wordsLE (l.drop 8)

def wc (w : Nat) : List Nat := [w % 2 ^ 32, w / 2 ^ 32]
def bytesWords (b : ByteArray) : List Nat := wordsLE (b.toList.map (·.toNat))
def cutCells (rho : ByteArray) (rc : Nat) : List Nat := (bytesWords rho).flatMap wc ++ [rc]
def digestCells (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

def need {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError what)

def run {m : Nat} (lab : Nat) (shapes : Fin m → Shape) (plan : List (PlanE m 0)) (mN mD : Nat)
    (path : String) (off n : Nat) (out : String) : IO Unit := do
  let W := hW mN mD
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  unless rs.size == plan.length do throw (IO.userError s!"{rs.size} rounds, plan has {plan.length}")
  let r0 ← need "round off" rs[off]?
  let lab' := (r0.getObjValAs? Nat "lab").toOption.getD ((j.getObjValAs? Nat "lab").toOption.getD 0)
  unless lab' == lab do throw (IO.userError s!"label {lab'} ≠ {lab}")
  let rho0 := ByteArray.mk (hexBytes (← IO.ofExcept (r0.getObjValAs? String "rho_hex")).toList).toArray
  let rc0 ← IO.ofExcept (r0.getObjValAs? Nat "r")
  let Q := placeQ lab shapes plan
  let mut s : TS := ⟨rho0, rc0⟩
  let mut rows : Array (List Nat) := #[List.replicate W 0]
  for p in [off:off + n] do
    let rj ← need s!"round {p}" rs[p]?
    let ws ← IO.ofExcept (rj.getObjValAs? (List Nat) "msg_words")
    let nonce ← IO.ofExcept (rj.getObjValAs? Nat "nonce")
    let rhoIn ← IO.ofExcept (rj.getObjValAs? String "rho_hex")
    let rIn ← IO.ofExcept (rj.getObjValAs? Nat "r")
    let nextHex ← IO.ofExcept (rj.getObjValAs? String "next_hex")
    let nextR ← IO.ofExcept (rj.getObjValAs? Nat "next_round_counter")
    let drawnJ ← match rj.getObjValAs? (List (List Nat)) "drawn_elems" with
      | .ok d => pure d
      | .error _ => IO.ofExcept (rj.getObjValAs? (List (List Nat)) "drawn")
    unless bytesWords s.rho == bytesWords (ByteArray.mk (hexBytes rhoIn.toList).toArray) && s.rc == rIn do
      throw (IO.userError s!"round {p}: chain value in differs from the stored one")
    let e ← need s!"round {p}: no plan entry" plan[p]?
    let sh := shapes e.1
    let s' ← need s!"round {p}: the sequence's step refused" (Q.step p s (ws.map UInt64.ofNat, nonce))
    unless bytesWords s'.rho == bytesWords (ByteArray.mk (hexBytes nextHex.toList).toArray) && s'.rc == nextR do
      throw (IO.userError s!"round {p}: next value differs from the stored one")
    -- the draws, as the round-fact row computes them
    let some (_, bs) := Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, s.rho, s.rc⟩
        (wordsBA (ws.map UInt64.ofNat)) sh.kd 0 nonce sh.K | throw (IO.userError s!"round {p}: queryW")
    let dr := (Fmt.drawRound .two sh.e sh.kd (Fmt.rowOf bs)).elems
    let drN : List (List Nat) := dr.map fun x => [x.1.toNat, x.2.1.toNat, x.2.2.toNat]
    unless drN == drawnJ do throw (IO.userError s!"round {p}: drawn elements differ")
    unless drN.all (·.all (· < FlashVerify.Draw.P)) do throw (IO.userError s!"round {p}: not first try")
    let msgC := ws.flatMap wc
    let row := msgC ++ List.replicate (2 * mN - msgC.length) 0 ++ wc nonce ++ (bytesWords s'.rho).flatMap wc ++
      drN.flatten ++ List.replicate (3 * mD - 3 * drN.length) 0
    unless row.length == W do throw (IO.userError s!"round {p}: hint row {row.length} ≠ {W}")
    rows := rows.push row
    s := s'
  let xIn := cutCells rho0 rc0
  let xOut := cutCells s.rho s.rc
  let pub := List.replicate 32 0 ++ [0] ++ [0] ++ digestCells xIn ++ digestCells xOut
  let prover := xIn ++ rows.toList.flatten
  IO.println s!"positions {off}..{off + n - 1}: all {n} rounds = the sequence's steps and the stored values"
  IO.println s!"public {pub.length}, prover {prover.length} (k3in 9 + k3r {W} × {n + 1})"
  IO.println s!"chain in r={rc0}, out r={s.rc}"
  IO.FS.createDirAll (System.FilePath.mk out).parent.get!
  IO.FS.writeFile out ((Json.mkObj [("public", toJson pub), ("prover", toJson prover),
    ("note", s!"tools/k3_chunk_fixture.lean from {path}, positions {off}..{off + n - 1}")]).compress ++ "\n")

section
open FlashVerify.Lane.Lookup.K3ChunkKey
def runKey (off n : Nat) (out : String) : IO Unit :=
  run lab shapes plan mN mD "fixtures/key/key_c1_l0_p2/payload.json" off n out
end

section
open FlashVerify.Lane.Lookup.K3ChunkProof
def runProof (off n : Nat) (out : String) : IO Unit :=
  run lab shapes plan mN mD "fixtures/k3/place-rounds.json" off n out
def proofLen : Nat := plan.length
end

def main' : IO Unit := do
  let place := (← IO.getEnv "K3C_PLACE").getD "key"
  let off := ((← IO.getEnv "K3C_OFF").getD "0").toNat!
  if place == "key" then
    let n := ((← IO.getEnv "K3C_N").getD "512").toNat!
    let out := (← IO.getEnv "K3C_OUT").getD s!"slice-k3c/inputs/key-l0-{off}-{n}.json"
    runKey off n out
  else
    let n := ((← IO.getEnv "K3C_N").getD (toString (proofLen - off))).toNat!
    let out := (← IO.getEnv "K3C_OUT").getD s!"slice-k3c/inputs/proof-l0-{off}-{n}.json"
    runProof off n out

set_option maxHeartbeats 0 in
#eval main'
