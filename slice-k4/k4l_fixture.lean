import FlashVerify.Lane.Layers.K4LayerPlan
import FlashVerify.Contract.Blob
import FlashVerify.Log.Absorb
import Lean.Data.Json

/-!
K4-C (whole layer step), stored run, sequence level. From `fixtures/k4/payload.json` (the proof
file's first K4 block, `proof:c1:l0:p3`, chain rounds 1048..1217) run `K4L.lq`'s own steps (with
their views, `K4L.lview`) over the first group's table at the stored numbers (`K4L.tableOf`; the
two rows counts are not read by a step) on the stored message words and nonces.

Checks, for each of the 170 rounds: `lview` accepts (the message has `3 · sent` words, the draws
have the table's counts, "coin-zero" at position 49), the next chain value and the drawn elements
equal the stored ones, and the stored entry name and plan letter agree with `K4L.planF`.
Writes `fixtures/k4/layer.json` (per position: shape, message words, nonce, next value, drawn
cells; the chain value in and out and their cut digests). `lake env lean slice-k4/k4l_fixture.lean`.
-/

open Lean FlashVerify.Lane.Layers.K4L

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
def digestCells (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

structure Rnd where
  r : Nat
  entry : String
  msg : List Nat
  nonce : Nat
  rho : String
  next : String
  drawn : List (List Nat)
deriving Inhabited

def rndOf (j : Json) : Except String Rnd := do
  return ⟨← j.getObjValAs? Nat "r", ← j.getObjValAs? String "entry", ← j.getObjValAs? (List Nat) "msg_words",
    ← j.getObjValAs? Nat "nonce", ← j.getObjValAs? String "rho_hex",
    ← j.getObjValAs? String "next_hex", ← j.getObjValAs? (List (List Nat)) "drawn_elems"⟩

/-- The stored numbers (rows counts: `ledNS 5 = 9`; the weight-claim count is not in the payload,
and no step reads it). -/
def storedNums : Nums := ⟨10, 16, 7, 72, 9, 3, 26, 56, 32, 266, 23, 37, 26, 1, 24, 0, 18⟩

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k4/payload.json"))
  let inst ← IO.ofExcept (j.getObjValAs? Json "instance")
  let id ← IO.ofExcept (inst.getObjValAs? String "id")
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let rsJ ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let rs ← IO.ofExcept (rsJ.mapM rndOf)
  let ds := tableOf storedNums
  let r0 := rs[0]!.r
  IO.println s!"{id}: {rs.size} rounds, table {ds.length} rows, plan {planF.length}, r0 {r0}, lab {lab}"
  let rho0 : ByteArray := ⟨(hexBytes rs[0]!.rho.toList).toArray⟩
  let mut rho := rho0
  let mut good := 0
  let mut hints : List (List Nat) := []
  for k in List.range rs.size do
    let rd := rs[k]!
    let sh := shapeF (planF.getD k 0)
    let nmOk := rd.entry == sh.nm && rd.r == r0 + k
    match lview lab r0 49 ds k rho (rd.msg.map UInt64.ofNat, rd.nonce) with
    | none => IO.println s!"position {k} (chain {rd.r}, {rd.entry}): refused by lview"
    | some (rho', v) =>
      let nxOk := bytesWords rho' == bytesWords ⟨(hexBytes rd.next.toList).toArray⟩
      let dOk := v.drawn.elems.map (fun x => [x.1.toNat, x.2.1.toNat, x.2.2.toNat]) == rd.drawn
      if nxOk && dOk && nmOk then good := good + 1
      else IO.println s!"position {k}: next = stored {nxOk}, drawn = stored {dOk}, name/plan {nmOk}"
      hints := hints ++ [[(planF.getD k 0).val] ++ rd.msg.flatMap wc ++ wc rd.nonce ++
        (bytesWords rho').flatMap wc ++ rd.drawn.flatten]
      rho := rho'
  IO.println s!"{good} of {rs.size} positions: lview accepts, next chain value and drawn elements = stored, name = plan"
  let xIn := (bytesWords rho0).flatMap wc
  let xOut := (bytesWords rho).flatMap wc
  let out := Json.mkObj [("id", toJson id), ("lab", toJson lab), ("r0", toJson r0),
    ("x_in", toJson xIn), ("x_out", toJson xOut), ("dig_in", toJson (digestCells xIn)),
    ("dig_out", toJson (digestCells xOut)), ("rows", toJson hints),
    ("note", "written by slice-k4/k4l_fixture.lean; row = [shape, msg cells, nonce cells, next cells, drawn words]")]
  IO.FS.writeFile "fixtures/k4/layer.json" (out.compress ++ "\n")
  IO.println "fixtures/k4/layer.json written"
  unless good == rs.size do throw (IO.userError "mismatch with the stored payload")

set_option maxHeartbeats 0 in
#eval main'
