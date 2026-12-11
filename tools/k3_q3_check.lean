import FlashVerify.Pilot.K3S
import Lean.Data.Json
/-! Runs `Pilot.K3S.q3` (the tie's three rounds) on the stored rounds of `fixtures/k3/tie-rounds.json`
and prints, per step, whether it returns, the chain value against the file's `next_hex`, the
drawn challenge and the slot counter. Test data only. `lake env lean tools/k3_q3_check.lean`. -/
open Lean FlashVerify.Pilot.K3S

def hexBytes : List Char → List UInt8
  | a :: b :: rest =>
    let d (c : Char) : Nat := if c ≤ '9' then c.toNat - 48 else c.toNat - 87
    UInt8.ofNat (16 * d a + d b) :: hexBytes rest
  | _ => []

def hexOf (b : ByteArray) : String :=
  String.join (b.toList.map fun x => let s := (Nat.toDigits 16 x.toNat).asString; if s.length = 1 then "0" ++ s else s)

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
  let mut s : K3S := ⟨0, OnBytes.zeroE, OnBytes.zeroE, OnBytes.zeroE, ⟨(hexBytes rho0.toList).toArray⟩, rr,
    OnBytes.E.ofTriple (UInt64.ofNat a[0]!, UInt64.ofNat a[1]!, UInt64.ofNat a[2]!), []⟩
  for k in [0, 1, 2] do
    let rk := rs[k + 2]!
    let ws ← IO.ofExcept (rk.getObjValAs? (List Nat) "msg_words")
    let nh ← IO.ofExcept (rk.getObjValAs? String "next_hex")
    match Q.step k s (ws.map UInt64.ofNat, 0) with
    | none => IO.println s!"step {k}: refused"; return
    | some s' =>
      IO.println s!"step {k}: ok; rho = next_hex: {decide (hexOf s'.rho = nh)}; r {s'.r}; next {s'.next}; eps {s'.eps.c0}; last {s'.last.c0}; events {s'.ev.length}"
      s := s'

set_option maxHeartbeats 0 in
#eval main'
