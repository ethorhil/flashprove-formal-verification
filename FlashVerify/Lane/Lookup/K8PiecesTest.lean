import FlashVerify.Lane.Lookup.K8Pieces

namespace FlashVerify.Lane.Lookup.K8Claims.Weights.PieceTest
open FlashVerify.E3 OnBytes OnBytes.Model Arith Checks
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option stderrAsMessages false

def check (b : Bool) (what : String) : IO Unit :=
  unless b do throw (IO.userError what)
def holds (ops : List (FlatOperation (ZMod Code.pGold))) (a : Array (ZMod Code.pGold)) : Bool :=
  let env := (ProverEnvironment.fromArray a (.empty _) default).toEnvironment
  (FlatOperation.constraints ops).all fun c => c.eval env == 0

def pack (p : PieceValues E) : Array E := PieceValues.pack p
def routes (p : PieceValues E) : PieceValues (Term (pack p).size) := PieceValues.routes p
def sample (call : Nat) : PieceValues E :=
  let theta : E := ⟨3,5,7⟩
  let zy0 : E := ⟨11,13,17⟩
  let z := #[ofNat 2,ofNat 3,ofNat 4]
  let ka := mulE (t2fKappaByText theta 2) (if call == 0 then subE oneE zy0 else zy0)
  let mk := subE zeroE ka
  let cv := #[zeroE,eqPlainF (z.extract 0 1) 0,eqPlainF (z.extract 0 1) 1,zeroE]
  let L := #[zeroE]++(Array.range 3).map (fun j => mulE mk (eqPlainF (z.extract 1 3) j))++#[zeroE]
  ⟨theta,zy0,z,cv,L⟩

def run : IO Unit := do
  let mut negatives := 0
  for call in [0,1] do
    let p := sample call
    let w : HTailF2.Want := ⟨call,0,0,1,2,1,3⟩
    let pool := pack p
    let r := routes p
    check (r.word pool.toVector == p) "piece source binding differs"
    check (pieceHeld p w 0 4 2) "honest complete piece guard refused"
    let rs := pieceRules r w 0 4 2
    let vars := varFromOffset (Inputs pool.size) 0
    let ops := (((Checks.circuit rs).main vars).operations (3*pool.size)).toFlat
    let input : Inputs pool.size (ZMod Code.pGold) := pool.toVector.map Self.readExt
    let row := FlatOperation.witgen (.empty _) default ops (toElements input).toArray
    check (holds ops row) "honest piece constraints refused"
    check ((FlatOperation.constraints ops).all (·.degreeBound ≤ 3) &&
      (FlatOperation.interactions ops).isEmpty) "piece degree/message regression"
    for j in [0:row.size] do
      check (!(holds ops (row.set! j (row[j]!+1)))) s!"piece source/witness {j} passed"
      negatives := negatives+1
    -- Actual record mutations are encoded again, not patched witnesses.
    for bad in [ { p with theta := zeroE },
                 { p with cv := p.cv.set! 0 oneE },
                 { p with cv := p.cv.set! 1 zeroE },
                 { p with L := p.L.modify 3 (addE · oneE) },
                 { p with L := p.L.set! 4 oneE },
                 { p with L := #[] } ] do
      check (!(pieceHeld bad w 0 4 2)) "piece record negative passed upstream guard"
      let bp := pack bad
      let br := routes bad
      let bvars := varFromOffset (Inputs bp.size) 0
      let bops := (((Checks.circuit (pieceRules br w 0 4 2)).main bvars).operations (3*bp.size)).toFlat
      let bi : Inputs bp.size (ZMod Code.pGold) := bp.toVector.map Self.readExt
      let bw := FlatOperation.witgen (.empty _) default bops (toElements bi).toArray
      check (!(holds bops bw)) "piece record negative passed constraints"
      negatives := negatives+1
  IO.println s!"PASS complete low/high piece guards, padding/corner/zero/shape negatives: {negatives} constraint negatives"

#eval run
end FlashVerify.Lane.Lookup.K8Claims.Weights.PieceTest
