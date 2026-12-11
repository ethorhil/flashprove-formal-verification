import Johnson.Desc.First.Att.K5Returns
import Johnson.AtFull.Public.Owners
import FlashVerify.Transcript.Call
import Lean.Data.Json
/-! K5-C, value-level stored run (test data only). Runs one K5 group step on the stored rounds of
`fixtures/k5/payload.json` (`proof:c1:l1:p3`, 162 rounds) with upstream's own executables:
* per round, the chain step `Fmt.Chain.queryW Fmt.formatHash` on the stored message words, kind, work,
  nonce and verifier blocks, against the file's `next_hex`, then `Fmt.drawRound` with the round's
  declared entry (`rounds p`, `p.own` = the stored own rounds `armAW.2.1`) against `drawn_elems`;
* the declared entries against the file's round names, message sizes and draw counts;
* K5's `hear` on the 162 round views (scalars as `.e` triples, the drawn elements) from a ledger with
  room (`ns = slotsOf (script own)`, all free): it must return with every round used and no lead.
Run: `lake env lean slice-k5/k5_hear_check.lean` from the repository root. -/
open Lean
open VerifiableInference.Desc.First.Att.P

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

def hexOf (b : ByteArray) : String :=
  String.join (b.toList.map fun x => let s := String.ofList (Nat.toDigits 16 x.toNat); if s.length = 1 then "0" ++ s else s)

def kindOf : String → Fmt.Kind
  | "join" => .join
  | "elems" => .elems
  | _ => .nothing

def triples : List UInt64 → List Fmt.ItemValue
  | a :: b :: c :: l => .e (a, b, c) :: triples l
  | _ => []

def own : OnBytes.Params.AttentionRounds := OnBytes.Road.K4.Trial.AttK7Owners.armAW.2.1

def main' : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k5/payload.json"))
  let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "rounds")
  let lab ← IO.ofExcept (j.getObjValAs? Nat "lab")
  let rho0 ← IO.ofExcept (rs[0]!.getObjValAs? String "rho_hex")
  let p : Par := ⟨1, 3, 0, own, [(1, 4)]⟩
  let decl := rounds p
  IO.println s!"declared rounds {decl.length}, stored rounds {rs.size}, slots {slotsOf (script own)}"
  let r00 ← IO.ofExcept (rs[0]!.getObjValAs? Nat "r")
  let mut c : Fmt.Chain := ⟨lab, ⟨(hexBytes rho0.toList).toArray⟩, r00⟩
  let mut views : Array Fmt.RoundView := #[]
  let mut okChain := 0
  let mut okDraw := 0
  let mut okEntry := 0
  for k in [0:rs.size] do
    let rk := rs[k]!
    let ws ← IO.ofExcept (rk.getObjValAs? (List Nat) "msg_words")
    let nh ← IO.ofExcept (rk.getObjValAs? String "next_hex")
    let kd ← IO.ofExcept (rk.getObjValAs? String "kind")
    let wk ← IO.ofExcept (rk.getObjValAs? Nat "work")
    let nonce ← IO.ofExcept (rk.getObjValAs? Nat "nonce")
    let Kb ← IO.ofExcept (rk.getObjValAs? Nat "K_blocks")
    let name ← IO.ofExcept (rk.getObjValAs? String "entry")
    let de ← IO.ofExcept (rk.getObjValAs? (List (List Nat)) "drawn_elems")
    let e := (decl.getD k default).entry
    if e.name = name ∧ e.msg = 8 * ws.length ∧ e.drawE = de.length then okEntry := okEntry + 1
    else IO.println s!"round {k}: entry {e.name}/{e.msg}/{e.drawE} vs stored {name}/{8 * ws.length}/{de.length}"
    let w64 := ws.map UInt64.ofNat
    match Fmt.Chain.queryW (m := Id) Fmt.formatHash c (FlashVerify.Transcript.Call.wordsBA w64) (kindOf kd) wk nonce Kb with
    | none => IO.println s!"round {k}: chain refused"; return
    | some (c', blocks) =>
      if hexOf c'.rho = nh then okChain := okChain + 1 else IO.println s!"round {k}: rho differs"
      let d := Fmt.drawRound .two e (kindOf kd) (Fmt.rowOf blocks)
      let deS := de.map fun t => (UInt64.ofNat t[0]!, UInt64.ofNat t[1]!, UInt64.ofNat t[2]!)
      if d.elems = deS then okDraw := okDraw + 1 else IO.println s!"round {k}: draws differ"
      views := views.push ⟨triples w64, d⟩
      c := c'
  IO.println s!"chain ok {okChain}/{rs.size}; draws ok {okDraw}/{rs.size}; entries ok {okEntry}/{rs.size}"
  let n := slotsOf (script own)
  let F0 : OnBytes.Model.Fork := { ns := n, next := 0, vp := Array.replicate n OnBytes.zeroE, mf := Array.replicate n OnBytes.zeroE, gotF := Array.replicate n false, LS := Array.replicate n OnBytes.zeroE }
  match hear own (F0, views.toList, 0) with
  | none => IO.println "hear: refused"
  | some (h, G, rest, lead) =>
    IO.println s!"hear: returns; rounds left {rest.length}; lead {lead}; slots used {G.next}; scores {h.scores.size}; point {h.point.size}; key.sEnd {h.key.sEnd}"
    let shown := (List.range n).filter fun i => G.gotF.getD i false
    IO.println s!"slots filled {shown.length}"
  -- the same views with one scalar dropped from round 19 (a shape change) must be refused
  let bad := views.modify 19 fun r => { r with vals := r.vals.drop 1 }
  match hear own (F0, bad.toList, 0) with
  | none => IO.println "negative (one scalar short at round 19): refused"
  | some _ => IO.println "negative (one scalar short at round 19): ACCEPTED (unexpected)"

set_option maxHeartbeats 0 in
#eval main'
