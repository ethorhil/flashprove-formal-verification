import Johnson.Desc.ProofFile.OnlineDescription
import FlashVerify.Lane.Lookup.K8SelfCompose
import Lean.Data.Json

/- Runtime cross-check of the independent preclaim dense replay against the
original verifier path. Read-only: never writes preclaim.json or proof data. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.TailClaims Lean
open FlashVerify.Lane.Lookup.K8Claims

def selfNeed {ε α : Type} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError s!"refused: {what}")
def selfNeedO {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError s!"refused: {what}")
def selfChecked (what : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError s!"FAILED: {what}")
  IO.eprintln s!"CHECK {what}: ok"

def selfSample (xs : List E) : Array (List Nat) := Id.run do
  let mut out := #[]
  let mut n := 0
  let mut last := none
  for x in xs do
    if n < 8 || n % 8191 == 0 then
      out := out.push [x.c0.toNat, x.c1.toNat, x.c2.toNat]
    last := some x
    n := n+1
  if let some x := last then out := out.push [x.c0.toNat, x.c1.toNat, x.c2.toNat]
  return out

def selfReplay : IO Unit := do
  let some fixture ← IO.getEnv "K8_SELF_FIXTURE"
    | throw (IO.userError "Set K8_SELF_FIXTURE to the Python streaming checker output")
  let samples ← IO.ofExcept (Json.parse (← IO.FS.readFile fixture))
  let cats ← IO.ofExcept (samples.getObjVal? "categories")
  let rd (s : String) := IO.FS.readBinFile ("../upstream/FlashProve/examples/full-size/" ++ s)
  let pol ← rd "config/policy.txt"
  let lay ← rd "config/layout.txt"
  let kl ← rd "config/KL.bin"
  let p ← selfNeed "planner" (Verify.planned pol kl (some lay))
  let req ← rd "example.req"
  let y ← rd "example.y"
  let proof ← rd "example.proof"
  let so ← selfNeed "request and reply" (Head.stFromCall (Verify.words32 req) (Verify.words32 y) p.X.T)
  let cov ← selfNeed "covered" (Head.coveredOf so p.X.T p.X.P.h.V)
  let item ← selfNeedO "request item" (Proof.requestItem pol kl req)
  let links ← selfNeed "links" (Verify.linksOf p.X cov)
  let lk := Stages.runLinksH (p.built.links.zipWith (fun b l => { b with run := l.run }) links)
    p.chains.proof.first p.X.layers.wsLay
  let block := Proof.firstBlock p.chains.proof.first lk (Model.ofNat so.y)
  let ent ← rd "ivk/leaf/0.bin"
  let q := p.chains.link
  let i ← selfNeed "entry head" (Proof.readHead q.given.plan.field .entry ent)
  let (table,_) ← selfNeed "entry table" (readTable q.given.plan.field (q.link.table.rows*q.link.table.answers) ent i)
  let copy ← selfNeed "copy" (Verify.cpProofHead proof)
  let Z ← selfNeed "public descriptor" (ProofFile.pubPlain secondHashFunction pol lay kl)
  let parts ← selfNeed "descriptor parts" (ProofFile.partsOf Z (ProofFile.pureSeat secondHashFunction Z))
  let base ← selfNeed "descriptor base" parts.base
  let chain ← selfNeed "first chain" (ProofFile.chainBy Z base parts.frames parts.road)
  IO.eprintln "self replay: descriptor built"
  let bs := chain.blocksInOrder
  let stop ← selfNeedO "first link batch block" (bs.findIdx? fun b =>
    b.place.link == some 0 && b.place.piece == 8)
  let needed := ((bs.take stop).map fun b => b.rounds.length).sum + 1
  let (rounds, _) ← selfNeedO "dry first chain" (block.dryRun (Proof.firstStart p.chains.proof.first))
  let spec ← selfNeedO "first description" (p.chains.proof.first.describe table copy item req rounds)
  selfChecked "full strict-reader description" (specXOk spec)
  let (madeOn, byte0) ← selfNeed "proof head" (Proof.readProofHead p.chains.proof.first.given.plan.field proof)
  selfChecked "proof copy" (madeOn == copy)
  let prefixSpec := { spec with base := { spec.base with rounds := spec.base.rounds.take needed }, stored := spec.stored.take needed }
  let (out, _) ← selfNeedO "strict-reader prefix" (restK Keeper.indexed queryH formatHashFastForm
    prefixSpec [] proof (some (proof.extract byte0 (byte0+32))) (byte0+32))
  selfChecked "prefix rounds" (out.rounds.size == needed)
  let v := viewOf prefixSpec out
  let start := Z.s₀.withReq (Verify.words32 req)
  selfChecked "request state" (start.reqOk Z.p.X.T Z.p.X.P.h.V)
  let (s, rs, _) ← selfNeed "prefix blocks" (foldBlocks 0 (bs.take stop) start v.rounds v.opened)
  let link ← selfNeedO "first link" chain.links.head?
  let batchWhere ← selfNeedO "batch numbers" (ProofFile.k9Where (ProofFile.k9Stretches Z) 0)
  let r ← selfNeedO "batch round" rs.head?
  let current0 ← selfNeed "batch draw" ((K9.drawAlone (Cl := Claim) K9.atS batchWhere).decide s [r] [])
  let mut current := current0
  let mut gathered : List Claim := []
  for order in link.order do
    let run ← selfNeedO s!"claim {order}" ((link.hear[order.1]?).bind fun b => b.claims.lookup order.2)
    let (ys, next) ← selfNeed s!"claim run {order}" (run gathered.length current)
    let _ ← selfNeed s!"each {order}" (link.each order ys next)
    gathered := gathered ++ ys
    current := next
  selfChecked "803 ordered claims" (gathered.length == 803)
  let F ← selfNeedO "gathered fork" current.fork?
  let G ← selfNeed "addList" (K9.addList F gathered)
  let added ← selfNeed "put gathered fork" (current.putFork? G)
  let done ← selfNeed "ordered after runs" (afterIn link.hear link.orderAfter added)
  let final ← selfNeedO "final K8 part" (k8PartP.get? done)
  selfChecked "upstream K8.tests" (testsP final.tl.nUF final.tl final.F).isOk
  selfChecked "complete first self-test extraction" (Self.selfValid final.tl final.tl.nUF final.F &&
    (Self.selfPlan final.tl final.tl.nUF final.F).check)
  let plans := [("units", Self.units final.tl final.tl.nUF final.F),
    ("digits", Self.digits final.tl final.F), ("linked", Self.linked final.tl final.F),
    ("planes", Self.planes final.tl final.F), ("symbols", Self.symbols final.tl final.F)]
  for (name, plan) in plans do
    let cat ← IO.ofExcept (cats.getObjVal? name)
    let expected ← IO.ofExcept (cat.getObjValAs? (Array (List Nat)) "samples")
    let count ← IO.ofExcept (cat.getObjValAs? Nat "checked")
    selfChecked s!"{name}: all addresses counted and every Python sample matches upstream"
      (plan.words.length == count && selfSample plan.words == expected)
  let sw ← IO.ofExcept (samples.getObjVal? "slot_window")
  let expected ← IO.ofExcept (sw.getObjValAs? (Array (List Nat)) "samples")
  let slots := Self.slotWindow final.tl final.F
  let selected := slots.extract 0 8 ++ slots.extract (slots.size-8) slots.size
  selfChecked "Python saved-slot samples equal upstream"
    (selected.map (fun x => [x.c0.toNat, x.c1.toNat, x.c2.toNat]) == expected)
  IO.println "PASS: source verifier/addList/ordered after-tests, full self-test address counts, Python/CLean sample operands. No checkpoint was written."

-- Audit in the same process as the source replay, so the wide verifier
-- import closure is loaded once. These are also in the Lookup axiom file.
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.allFrom_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.guard_next_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.first_ok_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_empty
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_join
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_collect
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_interval
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_single
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_units
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_digits
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_linked
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_planes
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_symbols
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.check_selfPlan
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.nonzero_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.toE_readExt
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.same_soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.same_completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.soundness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.completeness
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.list_nonzero_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.array_reads_iff
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.spec_iff_selfTest
#print axioms FlashVerify.Lane.Lookup.K8Claims.Self.consume_of_self_rows

#eval selfReplay
