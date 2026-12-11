import FlashVerify.Lane.Layers.K4ChunkExport
import FlashVerify.Pilot.RoundFactD
import Lean.Data.Json

/-!
K4-C stored run, sequence level. From `fixtures/k4/payload.json` (the proof file's first K4 block,
`proof:c1:l0:p3`, 170 rounds), take a run of "PSC round" rounds (default: the first run, rounds
6..31 of the block, chain rounds 1054..1079, 26 rounds; `K4_RUN=<j>` picks the j-th run, 0-based)
and run `K4C.k4Q`'s own steps on the stored message words and nonces: upstream `Chain.queryW` at
`formatHash` (kind `elems`, no work, the stored `K_blocks`) and `Fmt.drawRound` at the "PSC round"
entry (`RoundFactD.K3.ePSC` = `MaskedSum.entry "PSC round" 2 1 0`).

Checks, for every round of the run: the round's next chain value and its drawn element equal the
stored ones (`next_hex`, `drawn_elems`). The claim, point and challenges are carried too, from a
start claim and point that are **not** from the proof (claim 0, point 0, weight `equality 0 3`):
the stored file does not hold them (they come from the block's earlier sumchecks), so the claim
values are not checked against upstream.

Writes `fixtures/k4/run<j>.json`: the cut-in and cut-out `K4Cut` cells (point length `m = n`), their
digests (`Contract.stateHash (Log.cellBytes cells)`), and per round the step's hint cells (`SH`:
message words, nonce, next chain value, drawn element), plus a summary line. Test data only.
`lake env lean slice-k4/k4_fixture.lean` from the repo root.
-/

open Lean FlashVerify.Lane.Layers.K4C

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

/-- The `K4Cut m` cells of a state (rho words as limbs, claim, point, challenges). -/
def cutCells (s : K4P) : List Nat :=
  (bytesWords s.rho).flatMap wc ++ eCells s.claim ++ s.zs.flatMap eCells ++ s.rs.flatMap eCells

structure Rnd where
  r : Nat
  entry : String
  msg : List Nat
  nonce : Nat
  K : Nat
  rho : String
  next : String
  drawn : List (List Nat)
deriving Inhabited

def rndOf (j : Json) : Except String Rnd := do
  return ⟨← j.getObjValAs? Nat "r", ← j.getObjValAs? String "entry", ← j.getObjValAs? (List Nat) "msg_words",
    ← j.getObjValAs? Nat "nonce", ← j.getObjValAs? Nat "K_blocks", ← j.getObjValAs? String "rho_hex",
    ← j.getObjValAs? String "next_hex", ← j.getObjValAs? (List (List Nat)) "drawn_elems"⟩

/-- The runs of consecutive "PSC round" rounds: (first index, length). -/
def runsOf (rs : Array Rnd) : List (Nat × Nat) := Id.run do
  let mut out : List (Nat × Nat) := []
  let mut i := 0
  while i < rs.size do
    if rs[i]!.entry == "PSC round" then
      let mut j := i
      while j < rs.size && rs[j]!.entry == "PSC round" do j := j + 1
      out := out ++ [(i, j - i)]
      i := j
    else i := i + 1
  return out

/-- Check one run with `k4Q`'s own steps: every round's next chain value and drawn element are the
stored ones. Returns the number of rounds that match. -/
def checkRun (lab : Nat) (rs : Array Rnd) (i0 n : Nat) : IO Nat := do
  let first := rs[i0]!
  let Q := k4Q lab first.r FlashVerify.Pilot.RoundFactD.K3.ePSC first.K true n
  let mut s : K4P := ⟨⟨(hexBytes first.rho.toList).toArray⟩, OnBytes.zeroE,
    List.replicate n OnBytes.zeroE, List.replicate n OnBytes.zeroE⟩
  let mut good := 0
  for k in List.range n do
    let rd := rs[i0 + k]!
    let some s' := Q.step k s (rd.msg.map UInt64.ofNat, rd.nonce) | return good
    let nxOk := bytesWords s'.rho == bytesWords ⟨(hexBytes rd.next.toList).toArray⟩
    let dOk := [eCells (s'.rs.getLast?.getD OnBytes.zeroE)] == rd.drawn
    if nxOk && dOk then good := good + 1
    s := s'
  return good

def main' : IO Unit := do
  let jr := ((← IO.getEnv "K4_RUN").bind String.toNat?).getD 0
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k4/payload.json"))
  let inst ← IO.ofExcept (j.getObjValAs? Json "instance")
  let id ← IO.ofExcept (inst.getObjValAs? String "id")
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let rsJ ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let rs ← IO.ofExcept (rsJ.mapM rndOf)
  let runs := runsOf rs
  if (← IO.getEnv "K4_ALL") == some "1" then
    let mut tot := 0
    let mut all := 0
    for (i0, n) in runs do
      let g ← checkRun lab rs i0 n
      IO.println s!"run at round {i0} (chain {rs[i0]!.r}), {n} rounds: {g} match the stored next chain value and drawn element"
      tot := tot + g
      all := all + n
    IO.println s!"all runs: {tot} of {all} PSC rounds match"
  let some (i0, n) := runs[jr]? | throw (IO.userError s!"no run {jr} (runs {runs})")
  let first := rs[i0]!
  let r0 := first.r
  let Kb := first.K
  unless (List.range n).all (fun k => rs[i0 + k]!.r == r0 + k && rs[i0 + k]!.K == Kb &&
      rs[i0 + k]!.msg.length == 6 && rs[i0 + k]!.drawn.length == 1) do
    throw (IO.userError "the run's rounds are not consecutive with one shape")
  let e := FlashVerify.Pilot.RoundFactD.K3.ePSC
  let Q := k4Q lab r0 e Kb true n
  let rho0 : ByteArray := ⟨(hexBytes first.rho.toList).toArray⟩
  let s0 : K4P := ⟨rho0, OnBytes.zeroE, List.replicate n OnBytes.zeroE, List.replicate n OnBytes.zeroE⟩
  let mut s := s0
  let mut ok := true
  let mut hints : List (List Nat) := []
  for k in List.range n do
    let rd := rs[i0 + k]!
    let some s' := Q.step k s (rd.msg.map UInt64.ofNat, rd.nonce)
      | throw (IO.userError s!"round {r0 + k} refused by k4Q")
    let nxOk := bytesWords s'.rho == bytesWords ⟨(hexBytes rd.next.toList).toArray⟩
    let rNew := s'.rs.getLast?.getD OnBytes.zeroE
    let dOk := [eCells rNew] == rd.drawn
    unless nxOk && dOk do
      IO.println s!"round {r0 + k}: next rho = stored {nxOk}, drawn = stored {dOk}"
      ok := false
    hints := hints ++ [rd.msg.flatMap wc ++ wc rd.nonce ++ (bytesWords s'.rho).flatMap wc ++ eCells rNew]
    s := s'
  let xIn := cutCells s0
  let xOut := cutCells s
  IO.println s!"{id}: run {jr} of {runs.length} ({runs.map (·.2)}), rounds {i0}..{i0 + n - 1} (chain {r0}..{r0 + n - 1}), lab {lab}, K {Kb}: {n} steps, next rho and drawn element = stored for all: {ok}; cut cells {xIn.length}"
  unless ok do throw (IO.userError "mismatch with the stored payload")
  let out := Json.mkObj [("id", toJson id), ("run", toJson jr), ("first_index", toJson i0), ("n", toJson n),
    ("m", toJson n), ("lab", toJson lab), ("r0", toJson r0), ("K", toJson Kb),
    ("x_in", toJson xIn), ("x_out", toJson xOut), ("dig_in", toJson (digestCells xIn)),
    ("dig_out", toJson (digestCells xOut)), ("step_hints", toJson hints),
    ("note", "written by slice-k4/k4_fixture.lean; start claim and point are 0 (not from the proof)")]
  IO.FS.writeFile s!"fixtures/k4/run{jr}.json" (out.compress ++ "\n")
  IO.println s!"fixtures/k4/run{jr}.json written"
  -- the harness input: public = commitment 32 ++ prompt 1 ++ output 1 ++ digIn 32 ++ digOut 32;
  -- prover = hint table k4in (the cut-in cells), then k4step rows 0..n (row 0 unused)
  let shW := 25
  let pubC := List.replicate 32 0 ++ [0] ++ [0] ++ digestCells xIn ++ digestCells xOut
  let prover := xIn ++ List.replicate shW 0 ++ hints.flatten
  unless hints.all (·.length == shW) do throw (IO.userError "step hint width")
  let inp := Json.mkObj [("public", toJson pubC), ("prover", toJson prover), ("n", toJson n),
    ("m", toJson n), ("nP", toJson 1), ("nO", toJson 1), ("id", toJson id), ("run", toJson jr),
    ("note", "written by slice-k4/k4_fixture.lean (start claim/point 0, not from the proof)")]
  IO.FS.writeFile s!"fixtures/k4/input{if jr = 0 then "" else s!"-run{jr}"}.json" (inp.compress ++ "\n")
  IO.println s!"input.json: {pubC.length} public, {prover.length} prover cells"
  -- the step padding row: a dummy round (zero message, nonce 0) at the run's first chain value and
  -- counter, computed by k4Q's own step, so its round fact is a true one
  let some sP := Q.step 0 s0 (List.replicate 6 0, 0) | throw (IO.userError "padding round refused")
  let padH := List.replicate 12 0 ++ [0, 0] ++ (bytesWords sP.rho).flatMap wc ++
    eCells (sP.rs.getLast?.getD OnBytes.zeroE)
  let padStep := [0, 1] ++ xIn ++ padH
  if (← IO.getEnv "K4_EXPORT") == some "1" then
    IO.FS.createDirAll "slice-k4/out"
    let t0 ← IO.monoMsNow
    FlashVerify.Lane.Layers.K4C.Export.exportK4 lab r0 Kb n n 1 1 padStep "slice-k4/out/k4.rs"
    IO.println s!"slice-k4/out/k4.rs written; export {(← IO.monoMsNow) - t0} ms"

set_option maxHeartbeats 0 in
#eval main'
