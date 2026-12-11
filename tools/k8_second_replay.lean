import Johnson.Desc.ProofFile.OnlineDescription
import Lean.Data.Json

/- Replay the stored proof prefix, 803 claims and ordered after-tests upstream.
Export second-test operands for comparison with the ignored preclaim fixture.
Imports only upstream runtime modules and JSON, with no CLean proof modules.
Never writes preclaim.json or proof data. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.TailClaims Lean

#eval IO.eprintln "second replay: imports loaded"

def secondNeed {ε α : Type} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError s!"refused: {what}")
def secondNeedO {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError s!"refused: {what}")
def secondChecked (what : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError s!"FAILED: {what}")
  IO.eprintln s!"CHECK {what}: ok"

def secondReplay : IO Unit := do
  IO.eprintln "second replay: starting"
  let rd (s : String) := IO.FS.readBinFile ("../upstream/FlashProve/examples/full-size/" ++ s)
  let pol ← rd "config/policy.txt"
  let lay ← rd "config/layout.txt"
  let kl ← rd "config/KL.bin"
  let p ← secondNeed "planner" (Verify.planned pol kl (some lay))
  IO.eprintln "second replay: planned"
  let req ← rd "example.req"
  let y ← rd "example.y"
  let proof ← rd "example.proof"
  let so ← secondNeed "request and reply" (Head.stFromCall (Verify.words32 req) (Verify.words32 y) p.X.T)
  let cov ← secondNeed "covered" (Head.coveredOf so p.X.T p.X.P.h.V)
  let item ← secondNeedO "request item" (Proof.requestItem pol kl req)
  let links ← secondNeed "links" (Verify.linksOf p.X cov)
  let lk := Stages.runLinksH (p.built.links.zipWith (fun b l => { b with run := l.run }) links)
    p.chains.proof.first p.X.layers.wsLay
  let block := Proof.firstBlock p.chains.proof.first lk (Model.ofNat so.y)
  let ent ← rd "ivk/leaf/0.bin"
  let q := p.chains.link
  let i ← secondNeed "entry head" (Proof.readHead q.given.plan.field .entry ent)
  let (table,_) ← secondNeed "entry table" (readTable q.given.plan.field (q.link.table.rows*q.link.table.answers) ent i)
  let copy ← secondNeed "copy" (Verify.cpProofHead proof)
  let Z ← secondNeed "public descriptor" (ProofFile.pubPlain secondHashFunction pol lay kl)
  let parts ← secondNeed "descriptor parts" (ProofFile.partsOf Z (ProofFile.pureSeat secondHashFunction Z))
  let base ← secondNeed "descriptor base" parts.base
  let chain ← secondNeed "first chain" (ProofFile.chainBy Z base parts.frames parts.road)
  IO.eprintln "second replay: descriptor built"
  let bs := chain.blocksInOrder
  let stop ← secondNeedO "first link batch block" (bs.findIdx? fun b =>
    b.place.link == some 0 && b.place.piece == 8)
  let needed := ((bs.take stop).map fun b => b.rounds.length).sum + 1
  let (rounds, _) ← secondNeedO "dry first chain" (block.dryRun (Proof.firstStart p.chains.proof.first))
  let spec ← secondNeedO "first description" (p.chains.proof.first.describe table copy item req rounds)
  secondChecked "full strict-reader description" (specXOk spec)
  let (madeOn, byte0) ← secondNeed "proof head" (Proof.readProofHead p.chains.proof.first.given.plan.field proof)
  secondChecked "proof copy" (madeOn == copy)
  let prefixSpec := { spec with base := { spec.base with rounds := spec.base.rounds.take needed }, stored := spec.stored.take needed }
  let (out, _) ← secondNeedO "strict-reader prefix" (restK Keeper.indexed queryH formatHashFastForm
    prefixSpec [] proof (some (proof.extract byte0 (byte0+32))) (byte0+32))
  secondChecked "prefix rounds" (out.rounds.size == needed)
  let v := viewOf prefixSpec out
  let start := Z.s₀.withReq (Verify.words32 req)
  secondChecked "request state" (start.reqOk Z.p.X.T Z.p.X.P.h.V)
  let (s, rs, _) ← secondNeed "prefix blocks" (foldBlocks 0 (bs.take stop) start v.rounds v.opened)
  let link ← secondNeedO "first link" chain.links.head?
  let batchWhere ← secondNeedO "batch numbers" (ProofFile.k9Where (ProofFile.k9Stretches Z) 0)
  let r ← secondNeedO "batch round" rs.head?
  let current0 ← secondNeed "batch draw" ((K9.drawAlone (Cl := Claim) K9.atS batchWhere).decide s [r] [])
  let mut current := current0
  let mut gathered : List Claim := []
  for order in link.order do
    let run ← secondNeedO s!"claim {order}" ((link.hear[order.1]?).bind fun b => b.claims.lookup order.2)
    let (ys, next) ← secondNeed s!"claim run {order}" (run gathered.length current)
    let _ ← secondNeed s!"each {order}" (link.each order ys next)
    gathered := gathered ++ ys
    current := next
  secondChecked "803 ordered claims" (gathered.length == 803)
  let F ← secondNeedO "gathered fork" current.fork?
  let G ← secondNeed "addList" (K9.addList F gathered)
  let added ← secondNeed "put gathered fork" (current.putFork? G)
  let done ← secondNeed "ordered after runs" (afterIn link.hear link.orderAfter added)
  let final ← secondNeedO "final K8 part" (k8PartP.get? done)
  secondChecked "upstream K8.tests" (testsP final.tl.nUF final.tl final.F).isOk
  -- Optional second-computation samples, written only to the caller's supplied
  -- scratch path. Values come from this actual verifier run, not Python.
  if let some output ← IO.getEnv "K8_SECOND_FIXTURE" then
    let g ← secondNeedO "second-test challenges" final.tl.heard
    let (nbW,_) ← secondNeedO "second-test tiling" final.tl.wants
    secondChecked "second-test challenge point" (final.tl.pointsHeld g)
    let T := final.F.trees.getD final.tl.ix.ZZ {}
    let c4 := (T.rows.getD (2*nbW) {}).coef
    let c5 := (T.rows.getD (2*nbW+1) {}).coef
    secondChecked "second-test power arrays" ((List.range final.tl.tau).all fun u =>
      c4.getD u zeroE == powE final.F.theta u && c5.getD u zeroE == c4.getD u zeroE)
    let word (x : E) := toJson [x.c0.toNat,x.c1.toNat,x.c2.toNat]
    let words (xs : Array E) := toJson (xs.map word)
    let eqPoints := #[g.zk.getD 0 #[], g.zk.getD 1 #[],
      g.zb0.extract 0 5, g.zb1.extract 0 5,
      g.zb0.extract 5 g.zb0.size, g.zb1.extract 5 g.zb1.size]
    let eqSamples := eqPoints.map fun z => Json.mkObj [
      ("z",words z), ("cases",toJson ((#[0,1,3,2^z.size-1,2^z.size]).map fun idx =>
        Json.mkObj [("idx",toJson idx),("expected",word (eqPlainF z idx))]))]
    let data := Json.mkObj [("schema",toJson (1 : Nat)),
      ("source_sha256",toJson "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2"),
      ("n",toJson final.tl.z1.call.n),("lidb",toJson final.tl.lidb),
      ("e",words g.e),("zy",words g.zy),("zx",words g.zx),
      ("zk",toJson (g.zk.map words)),("theta",word final.F.theta),
      ("c4",words c4),("c5",words c5),("eq_samples",toJson eqSamples)]
    IO.FS.writeFile output (data.pretty ++ "\n")
    IO.eprintln s!"WROTE second-computation fixture: {output}"
  if let some output ← IO.getEnv "K8_PLANES_FIXTURE" then
    let g ← secondNeedO "plane challenges" final.tl.heard
    let jo ← secondNeedO "plane join index" final.tl.joinObj9
    secondChecked "second-test all plane weights" (final.tl.planesWeightsHeld final.F g jo)
    let B := final.F.trees.getD final.tl.ix.BZ {}
    let word (x : E) := toJson [x.c0.toNat,x.c1.toNat,x.c2.toNat]
    let words (xs : Array E) := toJson (xs.map word)
    let data := Json.mkObj [("schema",toJson (1 : Nat)),
      ("source_sha256",toJson "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2"),
      ("jo",toJson jo),("k",toJson B.K),("theta",word final.F.theta),
      ("bitFactor",word final.tl.bitFactor9),("zb0",words g.zb0),("zb1",words g.zb1),
      ("c0",words (B.rows.getD 0 {}).coef),("c1",words (B.rows.getD 1 {}).coef),
      ("c2",words (B.rows.getD 2 {}).coef),("L0",words (B.rows.getD 0 {}).L),
      ("L1",words (B.rows.getD 1 {}).L),("L2",words (B.rows.getD 2 {}).L)]
    IO.FS.writeFile output (data.pretty ++ "\n")
    IO.eprintln s!"WROTE all plane operands: {output}"
  if let some output ← IO.getEnv "K8_READ_FIXTURE" then
    let (nbW,_) ← secondNeedO "read/tie tiling" final.tl.wants
    let tl := final.tl
    let F := final.F
    let T := F.trees.getD tl.ix.ZZ {}
    let L4 := (T.rows.getD (2*nbW) {}).L
    let L5 := (T.rows.getD (2*nbW+1) {}).L
    secondChecked "all second-test read weights" (tl.readWeightsHeld F L4)
    secondChecked "all second-test tie weights" ((List.range tl.NM).all (tl.tieWeightsHeld F L5))
    let word (x : E) := toJson [x.c0.toNat,x.c1.toNat,x.c2.toNat]
    let indices (n stride : Nat) (extra : List Nat) :=
      (extra ++ (List.range n).filter (fun j => j % stride == 0)).mergeSort (fun a b => decide (a ≤ b)) |>.eraseDups
    let reads := (indices (2*tl.mz) 32767 [0,1,2,tl.mz-1,tl.mz,2*tl.mz-1]).map fun j =>
      Json.mkObj [("x",toJson j),("value",word (L4.getD j zeroE))]
    let ties := (List.range tl.NM).map fun mu =>
      let s := tl.shp.getD mu {}
      let row := (F.trees.getD (tl.gtTree.getD mu 0) {}).rows.getD 0 {}
      let cs := (indices row.coef.size 8191 [0,row.coef.size-1]).map fun r =>
        Json.mkObj [("r",toJson r),("value",word (row.coef.getD r zeroE))]
      let columns := ([0,s.k-1,s.k/2].mergeSort (fun a b => decide (a ≤ b)) |>.eraseDups).map fun c =>
        Json.mkObj [("c",toJson c),("gamma",word ((tl.gamX.getD mu #[]).getD c zeroE)),
          ("value",word (row.L.getD c zeroE))]
      Json.mkObj [("mu",toJson mu),("exponent",toJson (F.planClaimsF+tl.firstAgain mu)),
        ("count",toJson row.coef.size),("coef",toJson cs),("columns",toJson columns)]
    let pairs := (List.range tl.NM).foldl (fun a mu =>
      let n := (tl.rowX.getD mu #[]).size
      a+n*(n-1)/2) 0
    IO.FS.writeFile output ((Json.mkObj [("schema",toJson (1 : Nat)),
      ("source_sha256",toJson "b2f5c152f72804d33b265a92aca23c0242c9cd01ad6f4f458de2f5cde9bea1e2"),
      ("theta",word F.theta),("tau",toJson tl.tau),("np2",toJson (HTailF2.pow2Again tl.tau)),
      ("mz",toJson tl.mz),("nm",toJson tl.NM),("segments",toJson tl.nX4Laid),
      ("reads",toJson reads),("ties",toJson ties),("distinct_pairs",toJson pairs)]).pretty ++ "\n")
    IO.eprintln s!"WROTE read/tie operands: {output}"
  IO.println "PASS: strict-reader prefix, 803 source claims/addList/ordered after-tests, second-test operands. No checkpoint was written."

#eval secondReplay

