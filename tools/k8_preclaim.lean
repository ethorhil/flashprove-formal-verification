import Johnson.Desc.ProofFile.OnlineDescription
import Lean.Data.Json

/- Runtime fixture extraction only. No theorem imports this file. Uses the same
strict reader as the original out/job4/Extract.lean (commit 9a6362d), then the
actual descriptor's blocks and ordered claim runs. All writes are local. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.TailClaims Lean

#eval IO.eprintln "K8 checkpoint imports loaded"

instance : ToJson E where
  toJson e := toJson [e.c0.toNat, e.c1.toNat, e.c2.toNat]

deriving instance ToJson for TMat, HFun, HRow, HKind, HTree, Ent, Aff, Owed, Fork,
  Run2, Claim, ShP, PlaceF, T2Foreign, T2Map, Call, Forest.Shape, OnBytes.Model.Piece,
  CallZ, OnBytes.Psc.Weight, Psc, Forest.Heard, HTailF2, K8Part

#eval IO.eprintln "K8 checkpoint JSON codecs compiled"

def need {ε α : Type} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError s!"refused: {what}")
def needO {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError s!"refused: {what}")
def checked (what : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError s!"FAILED: {what}")
  IO.eprintln s!"CHECK {what}: ok"

def needS {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def ledgerLengths (F : Fork) : Array (Array Nat) :=
  F.trees.map fun X => X.rows.map fun r => r.L.size

def withoutLedger (F : Fork) : Fork :=
  { F with trees := F.trees.map fun X => { X with rows := X.rows.map fun r => { r with L := #[] } }, LS := #[] }

def main : IO Unit := do
  let rd (s : String) := IO.FS.readBinFile ("../upstream/FlashProve/examples/full-size/" ++ s)
  let pol ← rd "config/policy.txt"
  let lay ← rd "config/layout.txt"
  let kl ← rd "config/KL.bin"
  let p ← need "planner" (Verify.planned pol kl (some lay))
  IO.eprintln "planned"
  let req ← rd "example.req"
  let y ← rd "example.y"
  let proof ← rd "example.proof"
  let so ← need "request and reply" (Head.stFromCall (Verify.words32 req) (Verify.words32 y) p.X.T)
  let cov ← need "covered" (Head.coveredOf so p.X.T p.X.P.h.V)
  let item ← needO "request item" (Proof.requestItem pol kl req)
  let links ← need "links" (Verify.linksOf p.X cov)
  let lk := Stages.runLinksH (p.built.links.zipWith (fun b l => { b with run := l.run }) links)
    p.chains.proof.first p.X.layers.wsLay
  let block := Proof.firstBlock p.chains.proof.first lk (Model.ofNat so.y)
  let ent ← rd "ivk/leaf/0.bin"
  let q := p.chains.link
  let i ← need "entry head" (Proof.readHead q.given.plan.field .entry ent)
  let (table,_) ← need "entry table" (readTable q.given.plan.field (q.link.table.rows*q.link.table.answers) ent i)
  let copy ← need "copy" (Verify.cpProofHead proof)
  let Z ← need "public descriptor" (ProofFile.pubPlain secondHashFunction pol lay kl)
  let parts ← need "descriptor parts" (ProofFile.partsOf Z (ProofFile.pureSeat secondHashFunction Z))
  let base ← need "descriptor base" parts.base
  let chain ← need "first chain" (ProofFile.chainBy Z base parts.frames parts.road)
  IO.eprintln "descriptor built"
  let bs := chain.blocksInOrder
  let stop ← needO "first link batch block" (bs.findIdx? fun b =>
    b.place.link == some 0 && b.place.piece == 8)
  let needed := ((bs.take stop).map fun b => b.rounds.length).sum + 1
  let (rounds, _) ← needO "dry first chain" (block.dryRun (Proof.firstStart p.chains.proof.first))
  let spec ← needO "first description" (p.chains.proof.first.describe table copy item req rounds)
  checked "full strict-reader description" (specXOk spec)
  let (madeOn, byte0) ← need "proof head" (Proof.readProofHead p.chains.proof.first.given.plan.field proof)
  checked "proof copy" (madeOn == copy)
  -- The same strict reader's prefix, with the full description validated first.
  -- No later link is needed to produce this checkpoint. No whole-file acceptance
  -- is claimed by this prefix extraction.
  let prefixSpec := { spec with base := { spec.base with rounds := spec.base.rounds.take needed }, stored := spec.stored.take needed }
  let (out, _) ← needO "strict-reader prefix" (restK Keeper.indexed queryH formatHashFastForm
    prefixSpec [] proof (some (proof.extract byte0 (byte0+32))) (byte0+32))
  checked "prefix rounds" (out.rounds.size == needed)
  IO.eprintln s!"strict prefix read complete: {needed} rounds"
  let v := viewOf prefixSpec out
  let start := Z.s₀.withReq (Verify.words32 req)
  checked "request state" (start.reqOk Z.p.X.T Z.p.X.P.h.V)
  let (s, rs, _) ← needS "prefix blocks" (foldBlocks 0 (bs.take stop) start v.rounds v.opened)
  IO.eprintln s!"replayed {stop} blocks before first batch"
  let link ← needO "first link" chain.links.head?
  let batchWhere ← needO "batch numbers" (ProofFile.k9Where (ProofFile.k9Stretches Z) 0)
  let r ← needO "batch round" rs.head?
  let current0 ← needS "batch draw" ((K9.drawAlone (Cl := Claim) K9.atS batchWhere).decide s [r] [])
  let mut current := current0
  let mut gathered : List Claim := []
  let mut checkpoint : Json := .null
  let mut foundK8 := false
  let mut populations : Array Json := #[]
  for order in link.order do
    let run ← needO s!"claim {order}" ((link.hear[order.1]?).bind fun b => b.claims.lookup order.2)
    if order.2 == "K8.equations" then
      checked "unique K8 claim site" (!foundK8)
      foundK8 := true
      let pre ← needO "K8 part" (k8PartP.get? current)
      IO.eprintln s!"preclaim: {gathered.length} prior claims, {pre.tl.NM} matrices, {pre.tl.cfF.size} trits"
      let payload ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k8/payload.json"))
      let rounds ← IO.ofExcept (payload.getObjValAs? (Array Json) "rounds")
      let trits ← IO.ofExcept (rounds[0]!.getObjValAs? (Array Int) "drawn_trits")
      checked "preclaim matrix = every stored strict-reader trit" (pre.tl.cfF == trits)
      checked "preclaim ledger zero" (K9.ledgerEmpty pre.F)
      let compactPre := { pre with tl := { pre.tl with cfF := #[] }, F := withoutLedger pre.F }
      checkpoint := Json.mkObj [
        ("instance", toJson "proof:c1:l0:p5"), ("base", toJson gathered.length),
        ("source", toJson "original full-size proof; upstream strict-reader prefix and descriptor prefix, before K8.equations"),
        ("preclaim", toJson compactPre), ("preceding_claim_count", toJson gathered.length),
        ("encoding", Json.mkObj [("cfF", toJson "payload.json:rounds[0].drawn_trits"),
          ("zero_L_lengths", toJson (ledgerLengths pre.F)), ("zero_LS_length", toJson pre.F.LS.size)])]
      IO.FS.writeFile "fixtures/k8/preclaim.json" ((Json.mkObj [("checkpoint", checkpoint),
        ("checks", toJson ["strict-reader-prefix", "descriptor-prefix", "all-fixture-trits", "preclaim-ledger-zero"])]).compress ++ "\n")
      IO.eprintln "WROTE preclaim checkpoint (add/after checks pending)"
    let (ys, next) ← needS s!"claim run {order}" (run gathered.length current)
    let _ ← needS s!"each {order}" (link.each order ys next)
    IO.eprintln s!"{order}: {ys.length} claims"
    populations := populations.push (Json.mkObj [("site", toJson order),
      ("base", toJson gathered.length), ("claims", toJson ys)])
    gathered := gathered ++ ys
    current := next
  IO.eprintln s!"total {gathered.length} claims"
  checked "K8 checkpoint found" foundK8
  let F ← needO "gathered fork" current.fork?
  let G ← needS "addList" (K9.addList F gathered)
  let added ← need "put gathered fork" (current.putFork? G)
  let done ← needS "ordered after runs, including K8.tests" (afterIn link.hear link.orderAfter added)
  let final ← needO "final K8 part" (k8PartP.get? done)
  checked "all claims added" (G.nClaim == G.planClaimsF)
  checked "K8.tests recheck" (testsP final.tl.nUF final.tl final.F).isOk
  let data := Json.mkObj [("checkpoint", checkpoint), ("claim_runs", toJson populations),
    ("nU", toJson final.tl.nUF), ("after_order", toJson link.orderAfter),
    ("checks", toJson ["strict-reader-prefix", "descriptor-prefix", "all-fixture-trits",
      "each", "ordered-addList", "ordered-after", "K8.tests"]),
    ("after_fork", Json.mkObj [("nClaim", toJson final.F.nClaim), ("planClaimsF", toJson final.F.planClaimsF),
      ("ns", toJson final.F.ns), ("L_lengths", toJson (ledgerLengths final.F))]),
    ("after_tail", toJson { final.tl with cfF := #[] })]
  IO.FS.writeFile "fixtures/k8/preclaim.json" (data.compress ++ "\n")
  IO.println "WROTE fixtures/k8/preclaim.json; complete first-link claim/after pass accepted"

#eval main
