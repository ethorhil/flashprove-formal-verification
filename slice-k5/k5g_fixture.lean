import FlashVerify.Lane.Layers.K5GroupExport
import FlashVerify.Serial.FirstGen
import Lean.Data.Json

/-!
K5-C (the whole group step), stored run at the sequence level (test data only). From
`fixtures/k5/payload.json` (`proof:c1:l1:p3`, one K5 group step, 162 rounds, chain rounds
2966..3127) run `K5G.Q5G`'s own steps (the chain round, then the round's part of `hear`) on the
stored message words and nonces, at the stored label, chain round and work bits (`K5G.labS`, `r0S`,
`wkS`) and first ledger slot `n0 = 0` (the file does not hold the arm's ledger counter; the hear
check uses 0 too).

Honest run: every position is accepted; per position the next chain value and the drawn elements
(`K5G.chainStep`) equal the stored ones; at the end upstream's `hear K5.ownC` on the stored round
views (from a ledger of 1072 free slots, `next = 0`) returns exactly what the run's log decodes to
(`K5GroupHear.group_hear`): the heard record `heardOf5 0 (chalsOf ev)` and the ledger
`applyW {F0 with next := 1072} (writesOf ev ++ skelG 0)` (compared by their `Serial` encodings).

Negatives (each must be refused, or end in another log digest / another chain value / another
decode than hear's):
* N1 a message word (round 20, word 0 + 1); N2 a draw (round 20's drawn element + 1 fed to the
  round's `hstep`); N3 a ledger write value (the first write event of the log, value + 1);
  N4 the plan code at one position (position 1, `b` → `l`); N5 a skipped step (round 21's words fed
  at position 20).

Writes `fixtures/k5/group.json` (cut-in/out cells and digests, per-position code and hint cells),
`fixtures/k5/input-group.json` (harness input: public 98, prover = `k5gin` then per code
`k5g:<tag>`, 163 rows, row `k` = position `k - 1`), and with `K5G_EXPORT=1` the Rust file
`slice-k5/out/k5g.rs` (`K5G.Export.exportK5G`). `lake env lean --tstack=262144 slice-k5/k5g_fixture.lean`
from the repository root.
-/

open Lean FlashVerify.Lane.Layers.K5G
open FlashVerify.Pilot.K3Log (Ev writesOf)
open FlashVerify.Pilot.K3Tie (applyW)
open OnBytes (E zeroE oneE)

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

partial def wordsLE : List Nat → List Nat
  | [] => []
  | l => (l.take 8).foldr (fun b acc => b + 256 * acc) 0 :: wordsLE (l.drop 8)

def wc (w : Nat) : List Nat := [w % 2 ^ 32, w / 2 ^ 32]
def eCells (e : E) : List Nat := [e.c0.toNat, e.c1.toNat, e.c2.toNat]
def bytesWords (b : ByteArray) : List Nat := wordsLE (b.toList.map (·.toNat))
def digestCells (cells : List Nat) : List Nat :=
  (FlashVerify.Contract.stateHash (FlashVerify.Log.cellBytes cells)).toList.map (·.toNat)

/-- The log of a stream from the empty prefix: digest words, closed blocks, tail. -/
def logOf (stream : List Nat) : List Nat × Nat × List Nat :=
  let ch := FlashVerify.Log.chunks10 stream
  let dig := ch.1.foldl (fun d b => FlashVerify.Contract.stateHash (d ++ FlashVerify.Log.cellBytes b))
    (Fmt.zeroBytes 32)
  (bytesWords dig, ch.1.length, ch.2)

def streamOf (s : GS) : List Nat := s.h.ev.flatMap FlashVerify.Pilot.Ser.enc

/-- The digest words after each block of `new` appended to `prev` (whose open tail is empty): the
intermediate digests of a capped update (`HA.PullN`, one block per pull). -/
def digsAlong (prev new : List Nat) : List (List Nat) :=
  let d0 := (FlashVerify.Log.chunks10 prev).1.foldl
    (fun d b => FlashVerify.Contract.stateHash (d ++ FlashVerify.Log.cellBytes b)) (Fmt.zeroBytes 32)
  let step := fun (acc : ByteArray × List (List Nat)) (b : List Nat) =>
    let d := FlashVerify.Contract.stateHash (acc.1 ++ FlashVerify.Log.cellBytes b)
    (d, acc.2 ++ [bytesWords d])
  ((FlashVerify.Log.chunks10 new).1.foldl step (d0, [])).2

/-- The `GCut` cells of a state (chain value as limbs, claim, β, target, the 20 values, the log's
digest and closed blocks; the tail is empty at every boundary). -/
def cutCells (s : GS) : List Nat :=
  let (dig, cnt, _) := logOf (streamOf s)
  (bytesWords s.rho).flatMap wc ++ eCells s.h.claim ++ eCells s.h.beta ++ eCells s.h.tp ++
    (s.h.vw.flatMap eCells) ++ dig.flatMap wc ++ [cnt]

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

/-- `stepAt` over an explicit plan (`stepAt lab r0 wk n0 = stepWith (planG n0)`), for the plan
negative. -/
def stepWith (plan : List (FlashVerify.Pilot.ChunkVmM.PlanE NC 2)) (p : ℕ) (σ : GS) (w : List UInt64 × ℕ) : Option GS :=
  match plan[p]? with
  | none => none
  | some (s, a) =>
    if w.1.length = nWC s then
      match chainStep labS r0S wkS s p σ.rho w with
      | none => none
      | some (rho', ds) => (hstep (opC s) a[0] a[1] σ.h (FlashVerify.Pilot.K3S.elems3 w.1) ds).map fun h => ⟨rho', h⟩
    else none

/-- Run positions `0 … n-1` with the given words; the first refused position, or the end state. -/
def runAll (step : ℕ → GS → List UInt64 × ℕ → Option GS) (ws : ℕ → List UInt64 × ℕ) (n : ℕ) (σ : GS) :
    Except ℕ GS :=
  (List.range n).foldlM (init := σ) fun t k =>
    match step k t (ws k) with
    | some t' => .ok t'
    | none => .error k

def n0S : ℕ := 0

def F0 : OnBytes.Model.Fork :=
  { ns := 1072, next := n0S, vp := Array.replicate 1072 zeroE, mf := Array.replicate 1072 zeroE,
    gotF := Array.replicate 1072 false, LS := Array.replicate 1072 zeroE }

/-- The decode of a run's log, as `group_hear` states it, encoded. -/
def decodeEnc (ev : List Ev) : List ℕ × List ℕ :=
  (FlashVerify.Pilot.Ser.enc (heardOf5 n0S (FlashVerify.Lane.Layers.HA.chalsOf ev)),
    FlashVerify.Pilot.Ser.enc (applyW { F0 with next := n0S + 1072 } (writesOf ev ++ skelG n0S)))

def triples : List UInt64 → List Fmt.ItemValue
  | a :: b :: c :: l => .e (a, b, c) :: triples l
  | _ => []

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k5/payload.json"))
  let inst ← IO.ofExcept (j.getObjValAs? Json "instance")
  let id ← IO.ofExcept (inst.getObjValAs? String "id")
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let rsJ ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let rs ← IO.ofExcept (rsJ.mapM rndOf)
  let works ← IO.ofExcept (rsJ.mapM fun r => r.getObjValAs? Nat "work")
  unless lab == labS && rs[0]!.r == r0S && works.all (· == wkS) && rs.size == 162 do
    throw (IO.userError s!"stored constants differ: lab {lab}, r0 {rs[0]!.r}, works {works.toList.eraseDups}")
  let Q := Q5G labS r0S wkS n0S
  let plan := planG n0S
  let ws : ℕ → List UInt64 × ℕ := fun k => ((rs[k]!).msg.map UInt64.ofNat, (rs[k]!).nonce)
  let rho0 : ByteArray := ⟨(hexBytes rs[0]!.rho.toList).toArray⟩
  let σ0 : GS := ⟨rho0, ⟨zeroE, zeroE, zeroE, List.replicate 20 zeroE, []⟩⟩
  -- honest run
  let mut σ := σ0
  let mut acc := 0
  let mut chainOk := 0
  let mut drawOk := 0
  let mut rows : List (ℕ × List ℕ) := []
  for k in List.range 162 do
    let rd := rs[k]!
    let some (s, _) := plan[k]? | throw (IO.userError s!"no plan entry {k}")
    match chainStep labS r0S wkS s k σ.rho (ws k), Q.step k σ (ws k) with
    | some (rho', ds), some σ' =>
      acc := acc + 1
      if bytesWords rho' == bytesWords ⟨(hexBytes rd.next.toList).toArray⟩ then chainOk := chainOk + 1
      else IO.println s!"position {k}: next chain value differs"
      if ds.map eCells == rd.drawn then drawOk := drawOk + 1
      else IO.println s!"position {k}: drawn elements differ"
      let (dig, _, tl) := logOf (streamOf σ')
      unless tl.isEmpty do throw (IO.userError s!"position {k}: open log tail {tl.length}")
      let pw18 : List ℕ := if (opC s).drawn = 0 then [] else
        match opC s with
        | .bat _ _ => ((List.range 18).map fun b => (pw (ds.headD zeroE) 20).getD (b + 2) zeroE).flatMap eCells
        | _ => []
      -- every update is one pull per block (`HA.PullN`), so the hint row ends with the digests
      -- after each block but the last (`VH.mid`, `KH.mid`; none for a one-block update)
      let pre := streamOf σ
      let along := digsAlong pre ((streamOf σ').drop pre.length)
      let mids : List ℕ := along.dropLast.flatMap fun d => d.flatMap wc
      unless along.getLast? == some dig do
        throw (IO.userError s!"position {k}: the block digests do not end at the log's digest")
      let row := rd.msg.flatMap wc ++ wc rd.nonce ++ (bytesWords rho').flatMap wc ++ ds.flatMap eCells ++
        dig.flatMap wc ++ List.replicate 10 0 ++ pw18 ++ mids
      unless row.length == Export.hW s do
        throw (IO.userError s!"position {k} (code {tagC s}): {row.length} hint cells, width {Export.hW s}")
      rows := rows ++ [(s.val, row)]
      σ := σ'
    | _, _ => IO.println s!"position {k} ({rd.entry}): refused"
  IO.println s!"{id}: {acc} of 162 positions accepted; next chain value = stored {chainOk}/162; drawn = stored {drawOk}/162"
  let (digF, cntF, _) := logOf (streamOf σ)
  IO.println s!"final log: {(streamOf σ).length} cells, {cntF} blocks, digest words {digF}"
  -- hear on the stored views (drawn elements: the stored ones)
  let viewsS : List Fmt.RoundView := (List.range 162).map fun k =>
    ⟨triples (ws k).1,
      ⟨(rs[k]!).drawn.map fun t => (UInt64.ofNat t[0]!, UInt64.ofNat t[1]!, UInt64.ofNat t[2]!), [], [], none⟩⟩
  let hearOk ← match VerifiableInference.Desc.First.Att.P.hear FlashVerify.Lane.Layers.K5.ownC (F0, viewsS, 0) with
    | none => do IO.println "hear: refused"; pure false
    | some (h, G, rest, lead) =>
      let eq := (FlashVerify.Pilot.Ser.enc h, FlashVerify.Pilot.Ser.enc G) == decodeEnc σ.h.ev
      IO.println s!"hear: returns, rounds left {rest.length}, lead {lead}, slots used {G.next}; equal to the run's log decode (heard record and ledger): {eq}"
      pure (eq && rest.isEmpty && lead == 0)
  unless acc == 162 && chainOk == 162 && drawOk == 162 && hearOk do
    throw (IO.userError "honest run: mismatch")
  let honestDig := digF
  let honestRho := bytesWords σ.rho
  let honestDec := decodeEnc σ.h.ev
  -- negatives
  let differs (r : Except ℕ GS) : String × Bool := match r with
    | .error k => (s!"refused at position {k}", true)
    | .ok t =>
      let d := (logOf (streamOf t)).1
      (s!"accepted; final digest differs {d != honestDig}, chain differs {bytesWords t.rho != honestRho}, decode differs {decodeEnc t.h.ev != honestDec}",
        d != honestDig && (bytesWords t.rho != honestRho || decodeEnc t.h.ev != honestDec))
  -- N1 a message word
  let ws1 : ℕ → List UInt64 × ℕ := fun k =>
    if k = 20 then (match (ws k).1 with | w :: l => ((w + 1) :: l, (ws k).2) | [] => ws k) else ws k
  let (m1, ok1) := differs (runAll Q.step ws1 162 σ0)
  IO.println s!"N1 (position 20, message word 0 + 1): {m1}"
  -- N2 a draw: position 20's drawn element + 1 in its hstep
  let step2 : ℕ → GS → List UInt64 × ℕ → Option GS := fun k t w =>
    if k = 20 then
      match plan[k]? with
      | some (s, a) =>
        match chainStep labS r0S wkS s k t.rho w with
        | some (rho', d :: ds) =>
          (hstep (opC s) a[0] a[1] t.h (FlashVerify.Pilot.K3S.elems3 w.1) (OnBytes.addE d oneE :: ds)).map fun h => ⟨rho', h⟩
        | _ => none
      | none => none
    else Q.step k t w
  let (m2, ok2) := differs (runAll step2 ws 162 σ0)
  IO.println s!"N2 (position 20, drawn element + 1): {m2}"
  -- N3 a ledger write value: the first write event of the honest log, value + 1
  let ev3 := Id.run do
    let mut out : List Ev := []
    let mut done := false
    for e in σ.h.ev do
      match e, done with
      | .write j y m, false => out := out ++ [.write j (OnBytes.addE y oneE) m]; done := true
      | e, _ => out := out ++ [e]
    return out
  let d3 := (logOf (ev3.flatMap FlashVerify.Pilot.Ser.enc)).1
  let ok3 := d3 != honestDig && decodeEnc ev3 != honestDec
  IO.println s!"N3 (first ledger write value + 1): log digest differs {d3 != honestDig}, decode differs from hear's {decodeEnc ev3 != honestDec}"
  -- N4 the plan code at one position: position 1, b → l
  let plan4 := plan.set 1 (⟨11, by decide⟩, (plan[1]!).2)
  let (m4, ok4) := differs (runAll (stepWith plan4) ws 162 σ0)
  IO.println s!"N4 (plan code at position 1, b → l): {m4}"
  -- N5 a skipped step: position 20 gets round 21's words
  let ws5 : ℕ → List UInt64 × ℕ := fun k => if k ≥ 20 then ws (k + 1) else ws k
  let (m5, ok5) := differs (runAll Q.step ws5 161 σ0)
  IO.println s!"N5 (round 20 skipped): {m5}"
  unless ok1 && ok2 && ok3 && ok4 && ok5 do throw (IO.userError "a negative was not refused")
  IO.println "all 5 negatives refused or differ"
  -- files
  let xIn := cutCells σ0
  let xOut := cutCells σ
  unless xIn.length == 86 do throw (IO.userError s!"cut cells {xIn.length}")
  let out := Json.mkObj [("id", toJson id), ("lab", toJson labS), ("r0", toJson r0S), ("n0", toJson n0S),
    ("x_in", toJson xIn), ("x_out", toJson xOut), ("dig_in", toJson (digestCells xIn)),
    ("dig_out", toJson (digestCells xOut)), ("rows", toJson (rows.map fun (s, r) => s :: r)),
    ("note", "written by slice-k5/k5g_fixture.lean; row = [code, hint cells (HK order)]; start claim/beta/target/values 0")]
  IO.FS.writeFile "fixtures/k5/group.json" (out.compress ++ "\n")
  let mut prover : List Nat := xIn
  for s in List.finRange NC do
    let w := Export.hW s
    for k in List.range 163 do
      let row : List Nat := if k = 0 then [] else
        match rows[k - 1]? with
        | some (c, cells) => if c = s.val then cells else []
        | none => []
      prover := prover ++ (if row.isEmpty then List.replicate w 0 else row)
  unless prover.length == Export.proverW do
    throw (IO.userError s!"prover width {prover.length} ≠ {Export.proverW}")
  let pubC := List.replicate 32 0 ++ [0] ++ [0] ++ digestCells xIn ++ digestCells xOut
  let inp := Json.mkObj [("public", toJson pubC), ("prover", toJson prover), ("n", toJson 162),
    ("nP", toJson 1), ("nO", toJson 1), ("id", toJson id), ("note", "written by slice-k5/k5g_fixture.lean")]
  IO.FS.writeFile "fixtures/k5/input-group.json" (inp.compress ++ "\n")
  IO.println s!"fixtures/k5/group.json, input-group.json: {pubC.length} public, {prover.length} prover cells"
  if (← IO.getEnv "K5G_EXPORT") == some "1" then
    IO.FS.createDirAll "slice-k5/out"
    let t0 ← IO.monoMsNow
    Export.exportK5G n0S (by simp [n0S]) "slice-k5/out/k5g.rs"
    IO.println s!"slice-k5/out/k5g.rs written; export {(← IO.monoMsNow) - t0} ms"

set_option maxHeartbeats 0 in
#eval main'
