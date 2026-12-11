import FlashVerify.Lane.Layers.K5RunExport
import Lean.Data.Json

/-!
K5-C stored run, sequence level (test data only). From `fixtures/k5/payload.json` (`proof:c1:l1:p3`,
one K5 group step, 162 rounds), take a run of 9-word "PSC round" rounds (default: the first run,
rounds 1..17 of the block, chain rounds 2967..2983, 17 rounds, `K_blocks` 5; `K5_RUN=<j>` picks the
j-th 9-word run, 0-based; there are 7) and run `K5C.k5Q`'s own steps on the stored message words and
nonces: upstream `Chain.queryW` at `formatHash` (kind `elems`, no work, the stored `K_blocks`) and
`Fmt.drawRound` at K5's "PSC round" entry (`K5C.Export.e5` = `MaskedSum.entry "PSC round" 3 1 0`).

Honest run: for every round, the next chain value and the drawn element equal the stored ones
(`next_hex`, `drawn_elems`). The claim and the challenges are carried too, from a start claim 0 that
is **not** from the proof (the file does not hold the running claims), so claim values are not
checked against upstream.

Negatives (each must be refused or must differ):
* N1: round 3's message one word short (8 words): `k5Q` refuses the step;
* N2: round 3's first word + 1: `k5Q` steps, but the next chain value is not the stored one;
* N3: the cut-out cells with the claim's first coefficient + 1: their digest is not the run's.

Writes `fixtures/k5/run<j>.json` (cut-in / cut-out `K5Cut` cells with `m = n`, digests, per-round
step hints `SH`: message words, nonce, next chain value, drawn element) and
`fixtures/k5/input[-run<j>].json` (harness input). `K5_EXPORT=1` also writes the Rust file
`slice-k5/out/k5.rs` (`K5C.Export.exportK5`). `lake env lean slice-k5/k5_fixture.lean` from the
repository root.
-/

open Lean FlashVerify.Lane.Layers.K5C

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

/-- The `K5Cut m` cells of a state (rho words as limbs, claim, challenges). -/
def cutCells (s : K5R) : List Nat :=
  (bytesWords s.rho).flatMap wc ++ eCells s.claim ++ s.rs.flatMap eCells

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

/-- The runs of consecutive 9-word "PSC round" rounds: (first index, length). -/
def runsOf (rs : Array Rnd) : List (Nat × Nat) := Id.run do
  let isB (r : Rnd) : Bool := r.entry == "PSC round" && r.msg.length == 9
  let mut out : List (Nat × Nat) := []
  let mut i := 0
  while i < rs.size do
    if isB rs[i]! then
      let mut j := i
      while j < rs.size && isB rs[j]! do j := j + 1
      out := out ++ [(i, j - i)]
      i := j
    else i := i + 1
  return out

def main' : IO Unit := do
  let jr := ((← IO.getEnv "K5_RUN").bind String.toNat?).getD 0
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k5/payload.json"))
  let inst ← IO.ofExcept (j.getObjValAs? Json "instance")
  let id ← IO.ofExcept (inst.getObjValAs? String "id")
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let rsJ ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let rs ← IO.ofExcept (rsJ.mapM rndOf)
  let runs := runsOf rs
  let some (i0, n) := runs[jr]? | throw (IO.userError s!"no run {jr} (runs {runs})")
  let first := rs[i0]!
  let r0 := first.r
  let Kb := first.K
  unless (List.range n).all (fun k => rs[i0 + k]!.r == r0 + k && rs[i0 + k]!.K == Kb &&
      rs[i0 + k]!.msg.length == 9 && rs[i0 + k]!.drawn.length == 1) do
    throw (IO.userError "the run's rounds are not consecutive with one shape")
  let e := FlashVerify.Lane.Layers.K5C.Export.e5
  let Q := k5Q lab r0 e Kb n
  let rho0 : ByteArray := ⟨(hexBytes first.rho.toList).toArray⟩
  let s0 : K5R := ⟨rho0, OnBytes.zeroE, List.replicate n OnBytes.zeroE⟩
  let mut s := s0
  let mut ok := true
  let mut hints : List (List Nat) := []
  for k in List.range n do
    let rd := rs[i0 + k]!
    let some s' := Q.step k s (rd.msg.map UInt64.ofNat, rd.nonce)
      | throw (IO.userError s!"round {r0 + k} refused by k5Q")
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
  IO.println s!"{id}: 9-word run {jr} of {runs.length} ({runs.map (·.2)}), rounds {i0}..{i0 + n - 1} (chain {r0}..{r0 + n - 1}), lab {lab}, K {Kb}: {n} steps, next rho and drawn element = stored for all: {ok}; cut cells {xIn.length}; claim out {eCells s.claim}"
  unless ok do throw (IO.userError "mismatch with the stored payload")
  -- negatives
  let k3 := 3
  let rd3 := rs[i0 + k3]!
  let sAt3 ← (List.range k3).foldlM (init := s0) fun t k => do
    let rd := rs[i0 + k]!
    match Q.step k t (rd.msg.map UInt64.ofNat, rd.nonce) with
    | some t' => pure t'
    | none => throw (IO.userError "replay refused")
  let n1 := (Q.step k3 sAt3 ((rd3.msg.take 8).map UInt64.ofNat, rd3.nonce)).isNone
  IO.println s!"N1 (round {r0 + k3}, 8 words): k5Q refuses: {n1}"
  let msgBad := match rd3.msg with
    | w :: ws => (w + 1) % 2 ^ 64 :: ws
    | [] => []
  let n2 := match Q.step k3 sAt3 (msgBad.map UInt64.ofNat, rd3.nonce) with
    | none => true
    | some t => bytesWords t.rho != bytesWords ⟨(hexBytes rd3.next.toList).toArray⟩
  IO.println s!"N2 (round {r0 + k3}, word 0 + 1): next chain value differs from stored: {n2}"
  let sBad : K5R := { s with claim := OnBytes.addE s.claim OnBytes.oneE }
  let n3 := digestCells (cutCells sBad) != digestCells xOut
  IO.println s!"N3 (cut-out claim + 1): digest differs from the run's: {n3}"
  unless n1 && n2 && n3 do throw (IO.userError "a negative was not refused")
  let out := Json.mkObj [("id", toJson id), ("run", toJson jr), ("first_index", toJson i0), ("n", toJson n),
    ("m", toJson n), ("lab", toJson lab), ("r0", toJson r0), ("K", toJson Kb),
    ("x_in", toJson xIn), ("x_out", toJson xOut), ("dig_in", toJson (digestCells xIn)),
    ("dig_out", toJson (digestCells xOut)), ("step_hints", toJson hints),
    ("note", "written by slice-k5/k5_fixture.lean; start claim and challenges are 0 (not from the proof)")]
  IO.FS.writeFile s!"fixtures/k5/run{jr}.json" (out.compress ++ "\n")
  IO.println s!"fixtures/k5/run{jr}.json written"
  -- the harness input: public = commitment 32 ++ prompt 1 ++ output 1 ++ digIn 32 ++ digOut 32;
  -- prover = hint table k5in (the cut-in cells), then k5step rows 0..n (row 0 unused)
  let shW := 31
  let pubC := List.replicate 32 0 ++ [0] ++ [0] ++ digestCells xIn ++ digestCells xOut
  let prover := xIn ++ List.replicate shW 0 ++ hints.flatten
  unless hints.all (·.length == shW) do throw (IO.userError "step hint width")
  let inp := Json.mkObj [("public", toJson pubC), ("prover", toJson prover), ("n", toJson n),
    ("m", toJson n), ("nP", toJson 1), ("nO", toJson 1), ("id", toJson id), ("run", toJson jr),
    ("note", "written by slice-k5/k5_fixture.lean (start claim/challenges 0, not from the proof)")]
  IO.FS.writeFile s!"fixtures/k5/input{if jr = 0 then "" else s!"-run{jr}"}.json" (inp.compress ++ "\n")
  IO.println s!"input.json: {pubC.length} public, {prover.length} prover cells"
  -- the step padding row: a dummy round (zero message, nonce 0) at the run's first chain value and
  -- counter, computed by k5Q's own step, so its round fact is a true one
  let some sP := Q.step 0 s0 (List.replicate 9 0, 0) | throw (IO.userError "padding round refused")
  let padH := List.replicate 18 0 ++ [0, 0] ++ (bytesWords sP.rho).flatMap wc ++
    eCells (sP.rs.getLast?.getD OnBytes.zeroE)
  let padStep := [0, 1] ++ xIn ++ padH
  if (← IO.getEnv "K5_EXPORT") == some "1" then
    IO.FS.createDirAll "slice-k5/out"
    let t0 ← IO.monoMsNow
    FlashVerify.Lane.Layers.K5C.Export.exportK5 lab r0 Kb n n 1 1 padStep "slice-k5/out/k5.rs"
    IO.println s!"slice-k5/out/k5.rs written; export {(← IO.monoMsNow) - t0} ms"

set_option maxHeartbeats 0 in
#eval main'
