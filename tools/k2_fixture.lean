import FlashVerify.Lane.Enc.K2ChunkCells
import Lean.Data.Json

/-!
From `fixtures/k2/payload.json` (the proof's first K2 instance, `proof:c1:l1:p1`), compute chunk A's
position-chunk cells (`Lane.Enc.K2Chunk`) at a chunk cap (`cap` positions per chunk):
* each opening position's hint cells (`Lc` of them): for each opened group (the LOC round's
  openings, in order), the position and each word as two 32-bit limbs (low, high);
* the cut cells `Cut` at each cut: `tag = 1`, the record handle, the column log of the positions
  before the cut (`K2ChunkCells.logOf stateHashI`, from the empty log);
* each cut's digest, `stateHash` of the cut cells' canonical bytes.

The record handle is a **stand-in**: `stateHash` of the two rounds' message bytes. The record's own
byte form (`encO`) is the carried-state layout's, not built yet; the position chunks never read the
handle (they copy it), so the log chain and the digests below are the ones an honest run checks.
Writes `fixtures/k2/input.json` and prints a summary. Test data only.
Run from the repo root: `lake env lean tools/k2_fixture.lean`.
-/

open Lean FlashVerify.Contract FlashVerify.Lane.Enc.K2ChunkCells

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

def cellsOfNat (l : List Nat) : List (F P) := l.map fun n => ((n : ℕ) : F P)

/-- One position's hint cells: per group, the position and the words' limbs. -/
def posCells (groups : List (List Nat × List (List Nat))) (j : Nat) : List Nat :=
  groups.flatMap fun g => (g.1.getD j 0) :: ((g.2.getD j []).flatMap fun w => [w % 2 ^ 32, w / 2 ^ 32])

def cutNat (recB log : ByteArray) (frH : List Nat) : List Nat :=
  1 :: (recB.data.toList.map (·.toNat)) ++ (log.data.toList.map (·.toNat)) ++ frH

def digestNat (cells : List Nat) : List Nat :=
  (stateHash (Fmt.cat (cells.map Fmt.u64n))).data.toList.map (·.toNat)

/-- Little-endian 64-bit words of a hex string (8 bytes per word). -/
def wordsOfHex (h : String) : List Nat :=
  let bs := (hexBytes h.toList).map (·.toNat)
  (List.range (bs.length / 8)).map fun k =>
    (List.range 8).foldl (fun acc t => acc + bs.getD (8 * k + t) 0 * 256 ^ t) 0

/-- A word as its two 32-bit limb cells (low, high). -/
def limbs (w : Nat) : List Nat := [w % 2 ^ 32, w / 2 ^ 32]

/-- **The rounds chunk's round cells** (`K2ChunkRoundsInst.TH`, the parts the rounds give; the
record cells `rc` and the roots after `r'` are the carried-state layout's and are not filled):
counters, chain values, messages, nonces, drawn elements (as `Ext` cells and as the seeds' canonical
limb words `sd`), the LOC positions. -/
def roundsJson (rs : Array Json) : IO (Json × String) := do
  let r1 := rs[0]!
  let r2 := rs[1]!
  let gS (r : Json) (k : String) : IO String := IO.ofExcept (r.getObjValAs? String k)
  let gN (r : Json) (k : String) : IO Nat := IO.ofExcept (r.getObjValAs? Nat k)
  let gL (r : Json) (k : String) : IO (List Nat) := IO.ofExcept (r.getObjValAs? (List Nat) k)
  let m1n ← gL r1 "msg_words"
  let m2n ← gL r2 "msg_words"
  let esn ← IO.ofExcept (r1.getObjValAs? (List (List Nat)) "drawn_elems")
  let psn ← gL r2 "drawn_positions"
  let rho := wordsOfHex (← gS r1 "rho_hex")
  let nx1 := wordsOfHex (← gS r1 "next_hex")
  let rho2 := wordsOfHex (← gS r2 "rho_hex")
  let nx2 := wordsOfHex (← gS r2 "next_hex")
  let r0 ← gN r1 "r"
  let rL ← gN r2 "r"
  let n1 ← gN r1 "nonce"
  let n2 ← gN r2 "nonce"
  let canon := esn.all fun e => e.all (· < Code.pGold)
  let j := Json.mkObj [("seed_r", toJson r0), ("loc_r", toJson rL),
    ("rho", toJson (rho.flatMap limbs)), ("msg1", toJson (m1n.flatMap limbs)),
    ("nonce1", toJson (limbs n1)), ("nx1", toJson (nx1.flatMap limbs)),
    ("d1_elems", toJson esn.flatten), ("sd", toJson (esn.flatten.flatMap limbs)),
    ("msg2", toJson (m2n.flatMap limbs)), ("nonce2", toJson (limbs n2)),
    ("nx2", toJson (nx2.flatMap limbs)), ("d2_poss", toJson psn),
    ("missing", toJson "rc (the record's Lr cells), r' (roots after), the entry's rc and the cut handles: the carried-state layout (bf, RV) is not built")]
  let sum := s!"rounds chunk: seed round r = {r0}, {esn.length} elements (canonical: {canon}), {m1n.length} message words; LOC r = {rL}, {m2n.length} message words, {psn.length} positions; chain meets: {decide (nx1 = rho2)}, nx2 words {nx2.length}"
  pure (j, sum)

def main' (cap : Nat) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k2/payload.json"))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let r1 := rs[1]!
  let ops ← IO.ofExcept (r1.getObjValAs? (Array Json) "openings")
  let mut groups : List (List Nat × List (List Nat)) := []
  let mut roots : List Nat := []
  for o in ops do
    let rh ← IO.ofExcept (o.getObjValAs? String "root_hex")
    roots := roots ++ (hexBytes rh.toList).map (·.toNat)
    let ps ← IO.ofExcept (o.getObjValAs? (List Nat) "positions")
    let cs ← IO.ofExcept (o.getObjValAs? (List (List Nat)) "columns")
    groups := groups ++ [(ps, cs)]
  let m := (groups.headD ([], [])).1.length
  let widths := groups.map fun g => (g.2.headD []).length
  let lc := (widths.map fun w => 1 + 2 * w).foldl (· + ·) 0
  let msgs ← rs.toList.mapM fun r => IO.ofExcept (r.getObjValAs? String "msg_hex")
  let recB := stateHash ⟨(msgs.flatMap fun h => hexBytes h.toList).toArray⟩
  let pos : List (List Nat) := (List.range m).map (posCells groups)
  -- K2-Cf: the forest-roots handle `frH` = hash of the T roots' byte cells; every step row's hint
  -- row carries the roots after the position's cells (hint table `k2a`, width Lc + 32 T)
  let frH := digestNat roots
  -- cuts at positions 1, 1 + cap, …, m + 1 (sequence positions; position j reads opening j - 1)
  let nCh := (m + cap - 1) / cap
  let mut chunks : List Json := []
  let mut log := logOf stateHashI ([] : List (List (F P)))
  let mut acc : List (List (F P)) := []
  for c in List.range nCh do
    let a := c * cap
    let b := min m (a + cap)
    let xIn := cutNat recB log frH
    let steps := (pos.drop a).take (b - a)
    for s in steps do
      acc := acc ++ [cellsOfNat s]
    log := logOf stateHashI acc
    let xOut := cutNat recB log frH
    chunks := chunks ++ [Json.mkObj [("first_position", toJson (a + 1)), ("steps", toJson (b - a)),
      ("cut_in", toJson xIn), ("cut_out", toJson xOut), ("dig_in", toJson (digestNat xIn)),
      ("dig_out", toJson (digestNat xOut)), ("hints", toJson steps),
      ("public", toJson (List.replicate 34 0 ++ digestNat xIn ++ digestNat xOut)),
      ("prover", toJson (xIn ++ List.replicate (lc + roots.length) 0 ++ steps.flatMap (· ++ roots)))]]
    IO.println s!"chunk {c}: positions {a + 1}..{b}, dig_in {(digestNat xIn).take 4}…, dig_out {(digestNat xOut).take 4}…"
  let (rj, rsum) ← roundsJson rs
  IO.println rsum
  IO.println s!"{m} positions, {groups.length} groups, widths {widths}, Lc = {lc} cells per position, cap {cap}, {nCh} chunks"
  IO.FS.writeFile ((← IO.getEnv "K2_FIXTURE_OUT").getD "fixtures/k2/input.json") ((Json.mkObj [("instance", toJson "proof:c1:l1:p1"),
    ("lc", toJson lc), ("widths", toJson widths), ("positions", toJson m), ("cap", toJson cap), ("roots", toJson roots), ("frH", toJson frH),
    ("chunks", Json.arr chunks.toArray), ("rounds_chunk", rj),
    ("note", "tools/k2_fixture.lean from fixtures/k2/payload.json; record handle is a stand-in (stateHash of the rounds' message bytes); log from empty; frH = hash of the 3 groups' root_hex bytes; per chunk: public (98, nP = nO = 1) and prover (cut-in 97, then hint table k2a: row 0 zeros, row k = position k's Lc cells ++ the 96 root cells)")]).compress ++ "\n")

set_option maxHeartbeats 0 in
#eval do main' (((← IO.getEnv "K2_CAP").bind String.toNat?).getD 110)
