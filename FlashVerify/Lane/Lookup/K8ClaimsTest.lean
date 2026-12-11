import FlashVerify.Lane.Lookup.K8Claims
import FlashVerify.Lane.Prep.KindCounts
import OnBytes.Model.TestTailRun
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Claims.Test
open FlashVerify.E3 FlashVerify.Lane.Batch
open OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc VerifiableInference.Desc.First.TailClaims

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

-- Existing kernel census: these are sites, not numbers of scalar claims.
example : ((FlashVerify.Lane.Prep.Kinds.siteKinds false).filter (· == some .K8)).length = 25 ∧
    ((FlashVerify.Lane.Prep.Kinds.siteKinds true).filter (· == some .K8)).length = 50 :=
  FlashVerify.Lane.Prep.Kinds.sites_K8

def must {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def check (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

def refuses {α : Type} (x : Except String α) (why : String) : IO Unit :=
  match x with
  | .error e => check (e == why) s!"expected {why}, got {e}"
  | .ok _ => throw (IO.userError s!"guard {why} accepted")

def fromE (x : E) : Ext (ZMod Code.pGold) := ⟨x.c0.toNat, x.c1.toNat, x.c2.toNat⟩

def holds (ops : List (FlatOperation (ZMod Code.pGold))) (r : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray r (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

def run : IO Unit := do
  -- The upstream example contains real equations, runs, entries, slots and all
  -- after guards, but is synthetic; it is not a stored full-size proof.
  let (tl0, F0) ← must TestTailRun.planned
  let p : K8Part := ⟨TestTailRun.afterMessages tl0, TestTailRun.funs false,
    TestTailRun.afterDraw tl0 F0⟩
  let g := TestTailRun.heard false tl0
  let pre : List Claim := g.rows.toList.map fun a => { form := a }
  let (ys, q) ← must (claimRun pre.length p)
  refuses (claimRun pre.length { p with tl := { p.tl with funClosed := false } })
    "internal-f-fun-closed"
  refuses (claimRun pre.length { p with funs := p.funs.push {} }) "internal-f-fun-closed"
  refuses (claimRun pre.length { p with tl := { p.tl with heard := none } }) "objectsF:1048"
  let shortHeard := { g with rows := g.rows.pop }
  refuses (claimRun pre.length { p with tl := { p.tl with heard := some shortHeard } })
    "internal-f-exist"
  let added ← must (gatherAdd pre [] p)
  let expected ← must (VerifiableInference.Desc.K9.addList q.F (pre ++ ys))
  check (added.F.nClaim == pre.length + ys.length && added.F.nClaim == added.F.planClaimsF)
    "claim count or plan mismatch"
  check (added.F.c0 == expected.c0 && added.F.LS == expected.LS) "direct addList mismatch"
  let done ← must (finish #[0,0,4] (fun x => .ok x) added)
  check ((testsP #[0,0,4] done.tl done.F).toOption.isSome) "full after tests failed"
  check (done.tl.cfF == p.tl.cfF) "claim/test pass changed the matrix"
  refuses (testsP #[0,0,5] done.tl done.F) "selfTestF:1156"
  refuses (rkSelfTestP { done.tl with heard := none } done.F) "tileSelfTestF:1590"
  refuses (rkSelfTestP { done.tl with joinObj9 := none } done.F) "tileSelfTestF:1591"
  refuses (coefficientsP { done.tl with heard := none } done.F) "coefficientsF:1193"
  refuses (rkSelfTestP { done.tl with gamX := #[] } done.F)
    "internal-f-tie-weights tileSelfTestF:1603"
  let badZZRows := done.F.trees.modify done.tl.ix.ZZ fun T => { T with rows := T.rows.pop }
  refuses (rkSelfTestP done.tl { done.F with trees := badZZRows })
    "internal-t2f-untiled tileSelfTestF:1594"
  let badReadShape := done.F.trees.modify done.tl.ix.ZZ fun T =>
    { T with rows := T.rows.modify done.tl.zzRowReads fun R => { R with L := #[] } }
  refuses (rkSelfTestP done.tl { done.F with trees := badReadShape })
    "internal-f-read-weights tileSelfTestF:1621"
  let badReadValue := done.F.trees.modify done.tl.ix.ZZ fun T =>
    { T with rows := T.rows.modify done.tl.zzRowReads fun R =>
      { R with L := R.L.modify 0 (fun a => addE a oneE) } }
  refuses (rkSelfTestP done.tl { done.F with trees := badReadValue })
    "internal-f-read-weights tileSelfTestF:1622"
  -- The preceding digit claims must not be added before equations are gathered.
  let early ← must (VerifiableInference.Desc.K9.addList p.F pre)
  check ((claimRun 0 { p with F := early }).toOption.isNone) "early digit addition was accepted"
  check ((finish #[0,0,4] (fun _ => .error "middle-refused") added).toOption.isNone)
    "intervening after-run refusal was ignored"
  let wrongGamma : K8Part := { done with tl := { done.tl with
    gamX := done.tl.gamX.modify 0 (fun a => a.modify 0 (fun x => addE x oneE)) } }
  check (((k8Tests #[0,0,4]).2 wrongGamma).toOption.isNone) "altered gamma passed K8.tests"
  let tree := done.tl.gtTree.getD 0 0
  let badTrees := done.F.trees.modify tree fun X =>
    let rows := X.rows.modify 0 fun r => { r with L := r.L.modify 0 (fun x => addE x oneE) }
    { X with rows := rows }
  let wrongL : K8Part := { done with F := { done.F with trees := badTrees } }
  check (((k8Tests #[0,0,4]).2 wrongL).toOption.isNone) "altered dense L passed K8.tests"
  let wrongSlots : K8Part := { done with tl := { done.tl with lsTail := #[] } }
  check (((k8Tests #[0,0,4]).2 wrongSlots).toOption.isNone) "altered lsTail passed K8.tests"
  check (decide (canonCls ys)) "generated K8 claims are not canonical"
  let items := encClaims ys
  check ((decClaims ys.length items).any fun z =>
    encClaims z.1 == items && z.2.isEmpty && z.1.length == ys.length) "K8 count decoder mismatch"
  check ((decAllClaims items).map encClaims == some items) "K8 all-claims decoder mismatch"
  check ((decClaims (ys.length+1) items).isNone) "wrong count decoded"
  check ((decAllClaims (items.dropLast)).map encClaims != some items) "truncated claim stream decoded"
  check ((decAllClaims (items ++ [0])).map encClaims != some items) "extra cell ignored by decoder"
  let ledger : ClaimLedger := ⟨encClaims pre, pre.length, 7⟩
  let msg : ClaimAppend := ⟨7, pre.length, ys.length, []⟩
  let after := ledger.pushB false msg
  check (after.log == ledger.log && after.nCl == pre.length + ys.length && after.run == 8)
    "bypass changed the stream or failed to count claims"
  check ((ledger.pushB false { msg with items := items }).log == ledger.log)
    "bypass leaked items onto channel"
  let pos : ClaimPos (ZMod Code.pGold) := ⟨ledger.log.length, ledger.nCl, ledger.run⟩
  check (pos.off.val == ledger.log.length && pos.nCl.val == pre.length) "ClaimPos mismatch"
  check (doorBase pos == msg.base && doorBase pos == pre.length) "door base binding failed"
  check ((pre.drop (doorBase pos)).isEmpty) "empty-suffix case failed"
  let combined := pre ++ ys
  let middleLog := pre ++ ys.drop 1
  check (encClaims (middleLog.take (doorBase pos) ++ ys.take 1 ++ middleLog.drop (doorBase pos)) ==
    encClaims combined) "middle splice changed claim order"
  check (encClaims (middleLog.take (doorBase pos + 1) ++ ys.take 1 ++
    middleLog.drop (doorBase pos + 1)) != encClaims combined) "wrong base went undetected"
  IO.println s!"Synthetic full pass: {pre.length} preceding claims, {ys.length} K8 claims; {items.length} bypassed codec cells; add kernels {addKernelCells ys} cells (excludes powers/routing). Five ordering/after negatives; codec/count/channel checks passed."

  let pairVars : Var Pair (ZMod Code.pGold) := varFromOffset Pair 0
  let eqOps := ((nonzeroEqMain pairVars).operations 6).toFlat
  let neOps := ((differentMain pairVars).operations 6).toFlat
  for ops in [eqOps, neOps] do
    check ((FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3)) "guard degree exceeded"
    check ((FlatOperation.interactions ops).isEmpty) "guard unexpectedly sends messages"
  check (((nonzeroEqMain pairVars).operations 6).lookups.isEmpty &&
    ((differentMain pairVars).operations 6).lookups.isEmpty) "guard unexpectedly uses lookups"
  let mut guardCases := 0
  let mut guardNegatives := 0
  for a in [oneE, ofNat 17, E.mk3 2 3 5] do
    let same : Pair (ZMod Code.pGold) := ⟨fromE a, fromE a⟩
    let diff : Pair (ZMod Code.pGold) := ⟨fromE a, fromE (addE a oneE)⟩
    let ew := FlatOperation.witgen (.empty _) default eqOps (toElements same).toArray
    let nw := FlatOperation.witgen (.empty _) default neOps (toElements diff).toArray
    check (holds eqOps ew && holds neOps nw) "honest guard refused"
    for k in [6,7,8] do
      check (!(holds eqOps (ew.set! k (ew[k]!+1)))) "altered equal inverse accepted"
      check (!(holds neOps (nw.set! k (nw[k]!+1)))) "altered different inverse accepted"
      guardNegatives := guardNegatives + 2
    for k in [3,4,5] do
      check (!(holds eqOps (ew.set! k (ew[k]!+1)))) "altered expected coefficient accepted"
      guardNegatives := guardNegatives + 1
    check (!(holds eqOps (FlatOperation.witgen (.empty _) default eqOps
      (toElements diff).toArray))) "unequal nonzero coefficients accepted"
    check (!(holds neOps (FlatOperation.witgen (.empty _) default neOps
      (toElements same).toArray))) "equal neighbours accepted"
    guardNegatives := guardNegatives + 2
    guardCases := guardCases + 2
  let zero : Pair (ZMod Code.pGold) := ⟨fromE zeroE, fromE zeroE⟩
  check (!(holds eqOps (FlatOperation.witgen (.empty _) default eqOps
    (toElements zero).toArray))) "zero coefficient accepted"
  IO.println s!"K8-7b guards: {guardCases} honest cases, {guardNegatives+1} constraint negatives; 12 exact named-guard refusals and splice positions passed."

  let j ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/draw-words.json"))
  let words ← must (j.getObjValAs? (Array Nat) "words")
  let C := words.size / 4
  let vars : Var Column (ZMod Code.pGold) := varFromOffset Column 0
  let circ := columnMain vars
  let ops := (circ.operations 15).toFlat
  check (circ.localLength == 3 && (FlatOperation.constraints ops).length == 12)
    "column size changed"
  check ((FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3) &&
    (FlatOperation.interactions ops).all (fun m => m.msg.toList.all (fun e => e.degreeBound ≤ 2)))
    "column degree limit exceeded"
  check ((FlatOperation.interactions ops).isEmpty && (circ.operations 15).lookups.isEmpty)
    "unexpected column lookup"
  let add := E3.maddMain (varFromOffset Triple 0)
  let addOps := (add.operations 9).toFlat
  check ((FlatOperation.constraints addOps).all (fun e => e.degreeBound ≤ 3)) "add degree exceeded"
  let mut checked := 0
  let mut negatives := 0
  for theta in [ofNat 2, ofNat 17, E.mk3 2 3 5] do
    let weights := (Array.range 128).map (powE theta)
    for c in (0 :: (C-1) :: ((List.range 64).map fun k => k * C / 64)) do
      let ws := (words.toList.drop (4*c)).take 4
      let cf := (Fmt.tritsOf (ws.map UInt64.ofNat) 128).toArray
      let gam := foldColumn cf 0 128 weights
      let again := sumAgain cf 0 weights 128 0 zeroE
      check (gam == again) "fixture foldColumn/sumAgain mismatch"
      let minus := subE zeroE (powE theta (13+c))
      let row := mulE minus gam
      let input : Column (ZMod Code.pGold) :=
        ⟨fromE gam, fromE gam, fromE gam, fromE minus, fromE row⟩
      let witness := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
      check (holds ops witness) "honest column circuit refused"
      for k in [3,4,5,6,7,8,12,13,14,15,16,17] do
        check (!(holds ops (witness.set! k (witness[k]! + 1)))) "tampered column constraint passed"
        negatives := negatives + 1
      let old := E.mk3 7 11 13
      let ai : Triple (ZMod Code.pGold) := ⟨fromE old, fromE minus, fromE gam⟩
      let addTrace := FlatOperation.witgen (.empty _) default addOps (toElements ai).toArray
      check (holds addOps addTrace) "honest dense update refused"
      let env := (ProverEnvironment.fromArray addTrace (.empty _) default).toEnvironment
      let got := ProvableStruct.eval env (add.output 9)
      let want := fromE (addE old row)
      check (got.c0 == want.c0 && got.c1 == want.c1 && got.c2 == want.c2) "dense update differs"
      for k in [9,10,11] do
        check (!(holds addOps (addTrace.set! k (addTrace[k]!+1)))) "tampered add output passed"
        negatives := negatives + 1
      checked := checked + 1
  check (foldColumn #[2] 0 1 #[ofNat 7] != sumAgain #[2] 0 #[ofNat 7] 1 0 zeroE)
    "invalid-trit regression no longer distinguishes the algorithms"
  IO.println s!"K8-7 PASS: {checked} fixture column + add cases, {negatives} constraint negatives; degree caps checked. {C} full-size columns: {3*C} column-check local cells, {12*C} constraints, zero added compressions."

#eval run
end FlashVerify.Lane.Lookup.K8Claims.Test
