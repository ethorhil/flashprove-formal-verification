import FlashVerify.Lane.Enc.K1RExport
import FlashVerify.Log.Absorb
import Lean.Data.Json

/-!
From `fixtures/k1/payload.json` (the proof file's first K1 send, `proof:c1:l0:p1`: `SEND seed`,
`SEND answer`), compute the K1 chunk's cells (`Lane.Enc.K1Chunk`): the cut-in `K1Cells` (stage 0,
the stored chain value, zero roots / draws / answers), the two rounds run through `k1Q`'s own steps
(upstream `Chain.queryW` at `formatHash` and `Fmt.drawRound`), and the cut-out `K1Cells` (stage 2,
the answer round's next chain value, the seed round's words and its 31 drawn elements, the answer
words). The decision `dec` is a plan-level hypothesis of the chunk (`sendP` on the arm state), not
evaluated here: the tool runs `k1Q` with `dec := fun _ _ => true`.

Checks against the payload: the drawn elements and both next chain values equal the stored ones.
Digests: `Contract.stateHash (Log.cellBytes cells)` (= `stateHashI.hash` of the canonical bytes).
Writes `fixtures/k1/input.json` (public = pub ++ digIn ++ digOut, `nP = nO = 1`; prover = the hint
table `k1chunk`: cut-in cells, then the step's `SH` cells) and prints a summary. Test data only.
`lake env lean tools/k1_fixture.lean` from the repo root.

**K1-Cr (rows).** The cut cells are `K1CellsR` (K1-C's 142, then the `nr = cellsL msK1` sample-row
cells) and the step hint is `SHR` (K1-C's 153, then the row cells): the honest row cells are
computed here from the drawn seed with upstream's own functions (`Send.front` main/mask, every pad
unit's coefficient `unitOf … .coeff`, K1-1f's `RowCells`), at the stand-in message plans
`Export.msK1`. Cut-in row cells are 0. The output path is `K1_INPUT` (default
`fixtures/k1/input.json`; the K1-Cr run wrote `fixtures/k1/input-rows.json`, see
docs/lane-notes/K1-C.md).
-/

open Lean FlashVerify.Lane.Enc.K1Chunk
open FlashVerify.Lane.Enc.Send (MsgPlan cellsL unitOf onMainOf onMaskOf)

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
def eCells (t : Fmt.Ext) : List Nat := [t.1.toNat, t.2.1.toNat, t.2.2.toNat]
def digestCells (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

/-- An upstream element as one extension cell (its words mod p: `toE` of the cell is `readE`). -/
def eCellsP (x : OnBytes.E) : List Nat :=
  [x.c0.toNat % FlashVerify.Draw.P, x.c1.toNat % FlashVerify.Draw.P, x.c2.toNat % FlashVerify.Draw.P]

/-- The honest sample-row cells (`RowCells`): per message, per answer `i` (seed `i`), `front` main,
`front` mask, then every pad place's coefficient. -/
def rowCells (B : Nat) (drawn : List OnBytes.E) (ms : List MsgPlan) : List Nat :=
  ms.flatMap fun m => (List.range m.answers).flatMap fun i =>
    let seed : OnBytes.SampleSeed :=
      ⟨(drawn.drop (i * (B + 1))).take B, drawn.getD (i * (B + 1) + B) OnBytes.zeroE⟩
    let R := m.row i B
    eCellsP (OnBytes.Send.front seed.z R.c R.c.mainBits false) ++
      eCellsP (OnBytes.Send.front seed.z R.c R.c.maskBits true) ++
      R.places.flatMap fun p => eCellsP (unitOf m.o i seed.beta (onMainOf R seed) (onMaskOf R seed) p).coeff

def e1 : Fmt.Entry := ⟨"SEND seed", 1, 0, 64, 2, 0, 31, 1, 0, 0, 0, 0⟩
def e2 : Fmt.Entry := ⟨"SEND answer", 1, 0, 96, 0, 4, 0, 0, 0, 0, 0, 0⟩

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k1/payload.json"))
  let inst ← IO.ofExcept (j.getObjValAs? Json "instance")
  let id ← IO.ofExcept (inst.getObjValAs? String "id")
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let r1 := rs[0]!
  let r2 := rs[1]!
  let lab ← IO.ofExcept (r1.getObjValAs? Nat "lab")
  let r0 ← IO.ofExcept (r1.getObjValAs? Nat "r")
  let rho0 ← IO.ofExcept (r1.getObjValAs? String "rho_hex")
  let K ← IO.ofExcept (r1.getObjValAs? Nat "K_blocks")
  let m1 ← IO.ofExcept (r1.getObjValAs? (List Nat) "msg_words")
  let n1 ← IO.ofExcept (r1.getObjValAs? Nat "nonce")
  let m2 ← IO.ofExcept (r2.getObjValAs? (List Nat) "msg_words")
  let n2 ← IO.ofExcept (r2.getObjValAs? Nat "nonce")
  let nx1 ← IO.ofExcept (r1.getObjValAs? String "next_hex")
  let nx2 ← IO.ofExcept (r2.getObjValAs? String "next_hex")
  let de ← IO.ofExcept (r1.getObjValAs? (List (List Nat)) "drawn_elems")
  unless K = (Fmt.wordsAtMost e1 .seeds + 3) / 4 do
    throw (IO.userError s!"K_blocks {K} is not the plan's {(Fmt.wordsAtMost e1 .seeds + 3) / 4}")
  let Q := k1Q lab r0 8 e1 e2 K 4 (fun _ _ => true)
  let rhoB : ByteArray := ⟨(hexBytes rho0.toList).toArray⟩
  let s0 : K1P := ⟨rhoB, 0, [], ⟨[], [], [], none⟩, []⟩
  let some s1 := Q.step 0 s0 (m1.map UInt64.ofNat, n1) | throw (IO.userError "SEND seed refused")
  let some s2 := Q.step 1 s1 (m2.map UInt64.ofNat, n2) | throw (IO.userError "SEND answer refused")
  let okD := s1.d1.elems.map eCells == de
  let ok1 := bytesWords s1.rho == bytesWords ⟨(hexBytes nx1.toList).toArray⟩
  let ok2 := bytesWords s2.rho == bytesWords ⟨(hexBytes nx2.toList).toArray⟩
  IO.println s!"{id}: lab {lab}, r0 {r0}, K {K}; drawn {s1.d1.elems.length} elems = stored: {okD}; next rho (seed) = stored: {ok1}; next rho (answer) = stored: {ok2}; poss {s1.d1.poss.length}, trits {s1.d1.trits.length}"
  unless okD && ok1 && ok2 do throw (IO.userError "mismatch with the stored payload")
  let ms := Export.msK1
  let nr := cellsL ms
  let rows := rowCells 30 (s1.d1.elems.map OnBytes.E.ofTriple) ms
  unless rows.length = 3 * nr do throw (IO.userError s!"row cells {rows.length}, want {3 * nr}")
  IO.println s!"messages {ms.length}: answers {ms.map (·.answers)}, pad places {ms.map (·.places.length)}, (main bits, mask bits) {ms.map fun m => (m.c.mainBits, m.c.maskBits)}; nr = {nr} row cells ({3 * nr} field cells)"
  let xIn := [0] ++ (bytesWords rhoB).flatMap wc ++ List.replicate 16 0 ++ List.replicate 93 0 ++
    List.replicate 24 0 ++ List.replicate (3 * nr) 0
  let xOut := [2] ++ (bytesWords s2.rho).flatMap wc ++ m1.flatMap wc ++ s1.d1.elems.flatMap eCells ++
    m2.flatMap wc ++ rows
  let sh := m1.flatMap wc ++ wc n1 ++ (bytesWords s1.rho).flatMap wc ++ s1.d1.elems.flatMap eCells ++
    m2.flatMap wc ++ wc n2 ++ (bytesWords s2.rho).flatMap wc ++ rows
  let pub : List Nat := List.replicate 32 0 ++ [0] ++ [0]
  let pubC := pub ++ digestCells xIn ++ digestCells xOut
  let prover := xIn ++ sh
  IO.println s!"cut in {xIn.length} cells, cut out {xOut.length}, step hints {sh.length}; public {pubC.length}, prover {prover.length}"
  let out := (← IO.getEnv "K1_INPUT").getD "fixtures/k1/input.json"
  IO.FS.writeFile out ((Json.mkObj [("instance", toJson id), ("public", toJson pubC),
    ("prover", toJson prover), ("cut_out", toJson xOut), ("nr", toJson nr),
    ("note", "tools/k1_fixture.lean from fixtures/k1/payload.json; pub placeholder (nP = nO = 1); prover = hint table k1chunk (cut-in K1CellsR, then SHR; K1-Cr: sample-row cells at the stand-in plans Export.msK1); digests = stateHash of the canonical cell bytes")]).compress ++ "\n")
  IO.println s!"{out} written"

set_option maxHeartbeats 0 in
#eval main'
