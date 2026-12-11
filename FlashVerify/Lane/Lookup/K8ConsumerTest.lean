import FlashVerify.Lane.Lookup.K8Consumer
import Lean.Data.Json

namespace FlashVerify.Lane.Lookup.K8Consumer.Test
open FlashVerify.E3 FlashVerify.Narrow FlashVerify.Transcript
set_option maxRecDepth 8000

def must {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

def hexBytes (s : String) : ByteArray := Id.run do
  let chars := s.toLower.toList.toArray
  let mut b := ByteArray.empty
  for k in [:chars.size / 2] do
    let a := chars[2*k]!
    let c := chars[2*k+1]!
    b := b.push (UInt8.ofNat (16 * a.toNat - 16 * (if a.isDigit then 48 else 87) +
      c.toNat - (if c.isDigit then 48 else 87)))
  return b

def holds (ops : List (FlatOperation (F P))) (r : Array (F P)) : Bool :=
  let env := (ProverEnvironment.fromArray r (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun e => e.eval env == 0

def fromE (x : OnBytes.E) : Ext (F P) := ⟨x.c0.toNat, x.c1.toNat, x.c2.toNat⟩
def sameE (x : Ext (F P)) (y : OnBytes.E) : Bool :=
  x.c0.val == y.c0.toNat && x.c1.val == y.c1.toNat && x.c2.val == y.c2.toNat

def expected (ws : List UInt64) (theta : OnBytes.E) : OnBytes.E :=
  OnBytes.Model.HTailF2.foldColumn (Fmt.tritsOf ws 128).toArray 0 128
    ((Array.range 128).map (OnBytes.powE theta))

def run : IO Unit := do
  let wordsJson ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/draw-words.json"))
  let payload ← must (Lean.Json.parse (← IO.FS.readFile "fixtures/k8/payload.json"))
  let rounds ← must (payload.getObjValAs? (Array Lean.Json) "rounds")
  let round := rounds[0]!
  let lab ← must (wordsJson.getObjValAs? Nat "lab")
  let r ← must (wordsJson.getObjValAs? Nat "r")
  let words ← must (wordsJson.getObjValAs? (Array Nat) "words")
  let rho := hexBytes (← must (round.getObjValAs? String "rho_hex"))
  let rhoC : Cut (F P) := Vector.ofFn fun k => GPull.splitV (Fmt.wordAt rho (8*k.val))
  let p : Schedule := ⟨lab, r, 0, 0, 128 * 8⟩
  let cf := matrix p rhoC
  let wanted := Fmt.tritsOf ((words.toList.take 32).map UInt64.ofNat) p.count
  unless cf.toList == wanted do throw (IO.userError "recipe differs from fixture trits")
  let some (_, bs) := Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r⟩
      ByteArray.empty .entries 0 0 8 | throw (IO.userError "query refused")
  unless (Fmt.drawTrits p.count (Fmt.rowOf bs) 0).1.toArray == cf do
    throw (IO.userError "query/draw recipe mismatch")
  unless !used p 0 0 && used p 0 1 && used p 4 0 && !used p 4 1 do
    throw (IO.userError "chain/final-half selection mismatch")
  let some nonce := Fmt.leastNonce lab rho (r+1) ByteArray.empty .entries 1 64 |
    throw (IO.userError "no small test nonce")
  for work in [0, 1] do
    for n in [0, 1, 31, 32, 33, 127, 128, 129] do
      let pn : Schedule := ⟨lab, r, work, if work == 0 then 0 else nonce, n⟩
      let some (_, bn) := Fmt.Chain.queryW (m := Id) Fmt.formatHash ⟨lab, rho, r⟩
        ByteArray.empty .entries work pn.nonce ((n+127)/128) |
        throw (IO.userError "boundary query refused")
      unless (Fmt.drawTrits n (Fmt.rowOf bn) 0).1.toArray == matrix pn rhoC do
        throw (IO.userError "work/partial-column recipe mismatch")
  for c in [0, 1, 2, 7, 8, 63, words.size / 4 - 1] do
    unless (columnWords p rhoC c).toList ==
        ((words.toList.drop (4*c)).take 4).map UInt64.ofNat do
      throw (IO.userError s!"recipe column {c} differs from fixture")
  let theta : OnBytes.E := OnBytes.E.mk3 2 3 5
  let weights := (Array.range 128).map (OnBytes.powE theta)
  let tl : OnBytes.Model.HTailF2 :=
    { NM := 2, tau := 128, mats := #[{ k := 3 }, { k := 5 }], cfFirst := #[0, 3],
      cfF := cf, vp := weights, vt := weights, gamX := #[#[], #[]], gamV := #[#[], #[]],
      foldTakenF := #[false, false] }
  let some t0 := tl.foldSums 0 | throw (IO.userError "first fold refused")
  let some t1 := t0.foldSums 1 | throw (IO.userError "second fold refused")
  unless t1.foldAllTakenF && (t1.foldSums 0).isNone && (tl.foldSums 2).isNone do
    throw (IO.userError "fold flags/bounds mismatch")
  for mu in [:2] do
    for c in [:(tl.mats.getD mu {}).k] do
      let g := expected (columnWords p rhoC (tl.cfFirst.getD mu 0 + c)).toList theta
      unless (t1.gamX.getD mu #[]).getD c OnBytes.zeroE == g &&
          (t1.gamV.getD mu #[]).getD c OnBytes.zeroE == g do
        throw (IO.userError "foldSums offset or gamma mismatch")
  let vars : Var (K8Call.Input 0) (F P) := varFromOffset (K8Call.Input 0) 0
  let mut checks := 0
  let mut negatives := 0
  for flags in [(false, false), (false, true), (true, false), (true, true)] do
    let circ := main lab (r+1) 0 1 flags.1 flags.2 vars
    let ops := (circ.operations 13).toFlat
    let inp := callInput p rhoC (fromE theta)
    let witness := FlatOperation.witgen (.empty _) default ops (toElements inp).toArray
    unless holds ops witness do throw (IO.userError "honest consumer rejected")
    let env := (ProverEnvironment.fromArray witness (.empty _) default).toEnvironment
    let o := ProvableStruct.eval env (circ.output 13)
    unless sameE o.first (expected (columnWords p rhoC 1).toList theta) &&
        sameE o.second (expected (columnWords p rhoC 2).toList theta) do
      throw (IO.userError "consumer gamma mismatch")
    unless (FlatOperation.constraints ops).all (fun e => e.degreeBound ≤ 3) &&
        (FlatOperation.interactions ops).all (fun v =>
          v.msg.toList.all (fun e => e.degreeBound ≤ 2)) do
      throw (IO.userError "degree cap exceeded")
    unless (FlatOperation.interactions ops).length == 5 do
      throw (IO.userError "expected one hash call and four xor pulls")
    unless (circ.operations 13).lookups.isEmpty do
      throw (IO.userError "unexpected legacy lookup")
    let n := (if flags.1 then 3 else 0) + (if flags.2 then 3 else 0)
    unless circ.localLength == 944 + n do throw (IO.userError "unexpected consumer size")
    for k in [957:957+n] do
      if holds ops (witness.set! k (witness[k]! + 1)) then
        throw (IO.userError "altered inverse accepted")
      negatives := negatives + 1
    checks := checks + 1
  -- At theta=0, fixture column 1 has zero constant coefficient. It is
  -- accepted if discarded and rejected if selected for a read.
  unless Fmt.tritAt (UInt64.ofNat words[4]!) 0 == 0 do
    throw (IO.userError "zero-column fixture changed")
  for enabled in [false, true] do
    let circ := main lab (r+1) 0 1 enabled false vars
    let ops := (circ.operations 13).toFlat
    let witness := FlatOperation.witgen (.empty _) default ops
      (toElements (callInput p rhoC (fromE OnBytes.zeroE))).toArray
    unless holds ops witness == !enabled do
      throw (IO.userError "zero-column selection gate failed")
  IO.println s!"K8-5 PASS: 1024 fixture trits, 7 selected fixture columns, 16 work/length boundary queries, chain/final-half selection, 2 matrices / 8 foldSums columns, repeat/out-of-range refusal, {checks} consumer variants, {negatives} inverse negatives, zero selected/discarded checks; degree caps and 5 pulls per call."

#eval run
end FlashVerify.Lane.Lookup.K8Consumer.Test
