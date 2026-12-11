import OnBytes.Model.VerifyLinks
import OnBytes.Model.Verify
import Johnson.Desc.First.Look.Via.Via
import OnBytes.Desc.First.K4.Plain
import Lean.Data.Json

/- Runtime audit, not an AIR theorem or acceptance test. Rebuild the first
   link's K3a/K4-front claims from the public plan with fabricated messages
   and challenges. Never reads a proof and never writes upstream. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open OnBytes OnBytes.Model Lean
open VerifiableInference.Desc.First.Look

def needO {α : Type} (what : String) : Option α → IO α
  | some x => pure x
  | none => throw (IO.userError s!"refused: {what}")

def needE {ε α : Type} (what : String) : Except ε α → IO α
  | .ok x => pure x
  | .error _ => throw (IO.userError s!"refused: {what}")

def skel (a : Aff) : List Nat :=
  [0, a.ents.size, a.slots.size, 0] ++
  a.ents.toList.flatMap (fun e => [e.tree, e.row, e.idx]) ++ a.slots.toList.map (·.1)

def eCells (e : E) : List Nat := [e.c0.toNat, e.c1.toNat, e.c2.toNat]

def vals (a : Aff) : List Nat :=
  eCells a.const ++ a.ents.toList.flatMap (fun e => eCells e.coef) ++
    a.slots.toList.flatMap (fun s => eCells s.2)

def view (sent coin : E) (e : Fmt.Entry) : Fmt.RoundView :=
  ⟨List.replicate (e.msg / 24) (.e (sent.c0, sent.c1, sent.c2)),
    ⟨List.replicate e.drawE (coin.c0, coin.c1, coin.c2), [], [], none⟩⟩

def audit (X : Verify.Public) (sent coin : E) (token : Nat) : IO Json := do
  let place ← needO "public K3a place" (lookAt X 0 false)
  let p := P.ofPlace (Params.settingOf X.P.frame) false place
  let es ← needO "public K3a entries" p.entries
  let (fo, F) ← needO "K3a hearing" (VerifiableInference.Desc.K3.Law.hearVia p place.F
    (es.map (view sent coin)))
  IO.eprintln s!"K3a rebuilt: {fo.rows.size}"
  let hp ← needO "first layer plan" X.G[0]?
  let pub := { X.layers with tokv := Array.replicate X.T token }
  let tape := (OnBytes.Desc.First.K4.rounds pub hp 0).map fun d =>
    ({ name := some d.name.name, nz := d.notZero, rows := d.rows,
       sent := List.replicate d.sent sent, drawn := List.replicate d.drawn coin } : OnBytes.K.Kc.FlatRound)
  let (own, G, rest) ← needO "K4 hearing" (OnBytes.Desc.First.K4.hearFl pub hp 0 fo F tape)
  unless rest.isEmpty do throw (IO.userError "K4 tape not consumed")
  let (forms, _) ← needO "K4-front claims" (OnBytes.Desc.First.K4.formsFrontNoRows pub 0 own G)
  IO.eprintln s!"K4-front rebuilt: {forms.size}"
  let fs := fo.rows.toList ++ forms.toList
  unless fs.length == 532 do throw (IO.userError s!"expected 532 claims, got {fs.length}")
  pure (Json.mkObj [("sent", toJson (eCells sent)), ("coin", toJson (eCells coin)),
    ("token", toJson token), ("skeletons", toJson (fs.map skel)),
    ("values", toJson (fs.map vals))])

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "usage: --run tools/k8_bc_skeleton.lean OUTPUT.json")
  let rd (s : String) := IO.FS.readBinFile ("../upstream/FlashProve/examples/full-size/" ++ s)
  let pol ← rd "config/policy.txt"
  let lay ← rd "config/layout.txt"
  let kl ← rd "config/KL.bin"
  let p ← needE "public planner" (Verify.planned pol kl (some lay))
  IO.eprintln "public plan loaded; no proof read"
  let a ← audit p.X zeroE oneE 0
  let b ← audit p.X (ofNat 7) (ofNat 2) 1
  let c ← audit p.X ⟨11, 13, 17⟩ ⟨3, 5, 7⟩ 2
  IO.FS.writeFile output ((Json.mkObj [("cases", toJson [a, b, c])]).compress ++ "\n")
  IO.println s!"WROTE {output}: three plan-only reconstructions"
