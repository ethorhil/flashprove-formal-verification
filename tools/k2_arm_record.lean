import Johnson.Desc.ProofFile.OnlineDescription
import FlashVerify.Lane.Enc.K2RecordSplit
import FlashVerify.Lane.Batch.MaskCarry
import Lean.Data.Json

/- K2-XR: the honest arm record at the entry of the first K2 switch (`proof:c1:l1:p1`, A0:1,
chain index 16, rounds 1980–1981). Runtime fixture extraction only; no theorem imports this file.

The route is `tools/k8_preclaim.lean`'s (the strict reader of the original full-size proof, the
public descriptor's first chain), but the descriptor prefix runs through `foldBlocks` up to the K2
block (16 blocks, K9/K10 batch blocks included), not by hand. From the state `s` there and the
rounds left `rs`, it writes `fixtures/k2/arm_record.json`:
* `cells`: K2's record cells `(k2PartsB tailOf ts).cells s` (5,374: d[0] handle, rest handle,
  657 generator-row handles, 6 core fields, 96 root bytes), with `tailOf := fun _ _ _ => #[]`
  (any recipe is honest; with this one a record whose rows carry tails goes whole into the rest
  blob: `canon` says which path was taken);
* `ts`: the opened trees (book indices whose `given` root is the LOC openings' `root_hex`);
* `rec_pre` = H(encS s) (the rounds chunk's cut-in handle), `rec_open` = H(encO (s, rs.take 2))
  (the cut-out handle, which the position chunks copy), `frH` = frS s;
* sizes and timings (also on stderr as it goes).
Run from the repo root (build server; the full verify needs 9–16 GB):
`lake env lean -j1 --tstack=262144 tools/k2_arm_record.lean`. `K2_FULLSIZE` overrides the
full-size example folder (default `../upstream/FlashProve/examples/full-size/`), `K2_ARM_OUT`
the output file. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open OnBytes OnBytes.Model VerifiableInference.Desc
open VerifiableInference.Desc.First.TailClaims Lean

def needA {ε α : Type} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError s!"refused: {what}")
def needOA {α : Type} (what : String) : Option α → IO α
  | some a => pure a
  | none => throw (IO.userError s!"refused: {what}")
def needSA {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")
def checkedA (what : String) (b : Bool) : IO Unit := do
  unless b do throw (IO.userError s!"FAILED: {what}")
  IO.eprintln s!"CHECK {what}: ok"

def hexOf (b : ByteArray) : String :=
  String.join (b.data.toList.map fun x =>
    let d (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.mk [d (x.toNat / 16), d (x.toNat % 16)])

def stamp (t0 : Nat) (what : String) : IO Unit := do
  let t ← IO.monoMsNow
  IO.eprintln s!"[{(t - t0) / 1000} s] {what}"

def armMain : IO Unit := do
  let t0 ← IO.monoMsNow
  if (← IO.getEnv "K2_DRY").isSome then
    IO.eprintln "K2_DRY: compiled, not run"
    return
  let dir := (← IO.getEnv "K2_FULLSIZE").getD "../upstream/FlashProve/examples/full-size/"
  let rd (s : String) := IO.FS.readBinFile (dir ++ s)
  let pol ← rd "config/policy.txt"
  let lay ← rd "config/layout.txt"
  let kl ← rd "config/KL.bin"
  let p ← needA "planner" (Verify.planned pol kl (some lay))
  stamp t0 "planned"
  let req ← rd "example.req"
  let y ← rd "example.y"
  let proof ← rd "example.proof"
  let so ← needA "request and reply" (Head.stFromCall (Verify.words32 req) (Verify.words32 y) p.X.T)
  let cov ← needA "covered" (Head.coveredOf so p.X.T p.X.P.h.V)
  let item ← needOA "request item" (Proof.requestItem pol kl req)
  let links ← needA "links" (Verify.linksOf p.X cov)
  let lk := Stages.runLinksH (p.built.links.zipWith (fun b l => { b with run := l.run }) links)
    p.chains.proof.first p.X.layers.wsLay
  let block := Proof.firstBlock p.chains.proof.first lk (Model.ofNat so.y)
  let ent ← rd "ivk/leaf/0.bin"
  let q := p.chains.link
  let i ← needA "entry head" (Proof.readHead q.given.plan.field .entry ent)
  let (table, _) ← needA "entry table" (readTable q.given.plan.field (q.link.table.rows*q.link.table.answers) ent i)
  let copy ← needA "copy" (Verify.cpProofHead proof)
  let Z ← needA "public descriptor" (ProofFile.pubPlain secondHashFunction pol lay kl)
  let parts ← needA "descriptor parts" (ProofFile.partsOf Z (ProofFile.pureSeat secondHashFunction Z))
  let base ← needA "descriptor base" parts.base
  let chain ← needA "first chain" (ProofFile.chainBy Z base parts.frames parts.road)
  stamp t0 "descriptor built"
  let bs := chain.blocksInOrder
  let stop ← needOA "K2 block l1:p1" (bs.findIdx? fun b => b.place.link == some 1 && b.place.piece == 1)
  checkedA s!"K2 block is chain index 16 (got {stop})" (stop == 16)
  let before := ((bs.take stop).map fun b => b.rounds.length).sum
  checkedA s!"rounds before the K2 block = 1980 (got {before})" (before == 1980)
  let needed := before + 2
  let (rounds, _) ← needOA "dry first chain" (block.dryRun (Proof.firstStart p.chains.proof.first))
  let spec ← needOA "first description" (p.chains.proof.first.describe table copy item req rounds)
  checkedA "full strict-reader description" (specXOk spec)
  let (madeOn, byte0) ← needA "proof head" (Proof.readProofHead p.chains.proof.first.given.plan.field proof)
  checkedA "proof copy" (madeOn == copy)
  let prefixSpec := { spec with base := { spec.base with rounds := spec.base.rounds.take needed },
    stored := spec.stored.take needed }
  let (out, _) ← needOA "strict-reader prefix" (restK Keeper.indexed queryH formatHashFastForm
    prefixSpec [] proof (some (proof.extract byte0 (byte0+32))) (byte0+32))
  checkedA "prefix rounds" (out.rounds.size == needed)
  stamp t0 s!"strict prefix read: {needed} rounds"
  let v := viewOf prefixSpec out
  let start := Z.s₀.withReq (Verify.words32 req)
  checkedA "request state" (start.reqOk Z.p.X.T Z.p.X.P.h.V)
  let (s, rs, _) ← needSA "prefix blocks" (foldBlocks 0 (bs.take stop) start v.rounds v.opened)
  stamp t0 s!"replayed {stop} blocks; {rs.length} rounds left"
  checkedA "the K2 block's two rounds are left" (rs.length == 2)
  -- the opened trees: book indices whose root is each LOC opening's root
  let payload ← IO.ofExcept (Json.parse (← IO.FS.readFile "fixtures/k2/payload.json"))
  let prs ← IO.ofExcept (payload.getObjValAs? (Array Json) "rounds")
  let ops ← IO.ofExcept ((prs[1]!).getObjValAs? (Array Json) "openings")
  let nT := s.book.trees.size
  let roots := (List.range nT).map fun t => hexOf (FlashVerify.Lane.Enc.K2RecordSplit.treeRoot s t)
  IO.eprintln s!"book: {nT} trees; roots {roots}"
  let mut tsL : List Nat := []
  for o in ops do
    let rh ← IO.ofExcept (o.getObjValAs? String "root_hex")
    let t ← needOA s!"tree with root {rh}" (roots.findIdx? (· == rh))
    tsL := tsL ++ [t]
  checkedA s!"three opened trees {tsL}" (tsL.length == 3)
  let ts : Fin 3 → Nat := fun k => tsL.getD k.val 0
  -- the record's parts
  let gi := FlashVerify.Lane.Enc.SwitchSizes.nSeg
  let off := FlashVerify.Lane.Enc.SwitchSizes.nCarried
  let gRows := ((s.st.groups[gi]?).map fun G => G.rows.size).getD 0
  let d0 := s.check.frame.rows.d.getD 0 #[]
  IO.eprintln s!"group {gi}: {gRows} rows (generator rows from {off}); d[0]: {d0.size} elements; groups {s.st.groups.size}"
  let tailOf : First.S → Nat → OnBytes.Row → Array OnBytes.F := fun _ _ _ => #[]
  let pk := FlashVerify.Lane.Enc.K2RecordSplit.k2Parts FlashVerify.Lane.Batch.MaskCarry.d0Blob tailOf ts
  let canon := FlashVerify.Lane.Enc.K2RecordSplit.canonOf FlashVerify.Lane.Enc.K2RecordSplit.d0OfS
    (FlashVerify.Lane.Enc.K2RecordSplit.genOfS gi off FlashVerify.Lane.Enc.SwitchSizes.nPosRows)
    (FlashVerify.Lane.Enc.K2RecordSplit.eraseS gi off FlashVerify.Lane.Enc.SwitchSizes.nPosRows)
    (FlashVerify.Lane.Enc.K2RecordSplit.rebuildS gi off FlashVerify.Lane.Enc.SwitchSizes.nPosRows tailOf) s
  stamp t0 s!"canon (rest = erased record): {canon}"
  let cells := pk.cells s
  let cellsN := cells.map fun c => c.val
  stamp t0 s!"record cells: {cellsN.length}"
  checkedA "LrK = 5374 cells" (cellsN.length == 5374)
  let encS := FlashVerify.Lane.Enc.K2ChunkRounds.encS pk.form s
  let recPre := FlashVerify.Contract.stateHashI.hash encS
  let rs2 := rs.take 2
  let encO := FlashVerify.Lane.Enc.K2ChunkRounds.encO pk.form
    FlashVerify.Lane.Enc.K2RecordInst.plK2.sd FlashVerify.Lane.Enc.K2RecordInst.plK2.need 0
    FlashVerify.Lane.Enc.K2RecordInst.e2A.poss (s, rs2)
  let recOpen := FlashVerify.Contract.stateHashI.hash encO
  let frH := FlashVerify.Lane.Enc.K2ChunkRounds.frS pk.form 3 FlashVerify.Lane.Enc.K2RecordSplit.iFK s
  stamp t0 s!"handles: pre {hexOf recPre}, open {hexOf recOpen}, frH {hexOf frH}"
  let outP := (← IO.getEnv "K2_ARM_OUT").getD "fixtures/k2/arm_record.json"
  IO.FS.writeFile outP ((Json.mkObj [
    ("instance", toJson "proof:c1:l1:p1"), ("chain_index", toJson stop), ("rounds_before", toJson before),
    ("source", toJson "original full-size proof; strict-reader prefix, foldBlocks over the first 16 blocks"),
    ("tailOf", toJson "fun _ _ _ => #[]"), ("canon", toJson canon), ("ts", toJson tsL),
    ("book_roots", toJson roots), ("group_rows", toJson gRows), ("d0_len", toJson d0.size),
    ("encS_bytes", toJson encS.size), ("encO_bytes", toJson encO.size),
    ("rec_pre", toJson (hexOf recPre)), ("rec_open", toJson (hexOf recOpen)), ("frH", toJson (hexOf frH)),
    ("cells", toJson cellsN)]).compress ++ "\n")
  stamp t0 s!"WROTE {outP}"

#eval armMain
