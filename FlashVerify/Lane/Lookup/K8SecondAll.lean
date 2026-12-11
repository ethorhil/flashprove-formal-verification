import FlashVerify.Lane.Lookup.K8SecondRows
import FlashVerify.Lane.Lookup.K8Ties

/-! A single arithmetic circuit for all value guards in the second self-test.
The fixed plan supplies array shapes, options and tiling; no value guard is a
premise. The binding is to source words and to authenticated consumer column
outputs, not a successful self-test. Equation generation and coefficient
updates are separate stages. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2 Arith Checks
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

@[ext] structure PointValues (α : Type) where
  e : Array α
  zy : Array α
  zx : Array α
  zk0 : Array α
  zk1 : Array α
deriving BEq
def PointValues.word {n : Nat} (xs : Vector E n) (p : PointValues (Term n)) : PointValues E :=
  ⟨termsWord xs p.e,termsWord xs p.zy,termsWord xs p.zx,
    termsWord xs p.zk0,termsWord xs p.zk1⟩
def pointData (g : Forest.Heard) : PointValues E := ⟨g.e,g.zy,g.zx,g.zk.getD 0 #[],g.zk.getD 1 #[]⟩
def expectedTerms {n : Nat} (p : PointValues (Term n)) (dim lidb : Nat) : Array (Term n) :=
  (Array.range dim).map fun i => if i < dim-min dim lidb then p.zy.getD (1+i) (.literal 0)
    else p.zx.getD (i-(dim-min dim lidb)) (.literal 0)
def pointRules {n : Nat} (p : PointValues (Term n)) (dim lidb : Nat) : List (Rule n) :=
  [Checks.equal (p.e.getD 0 (.literal 0)) (.sub (.literal 1) (p.zy.getD 0 (.literal 0)))] ++
  [Checks.equal (p.e.getD 1 (.literal 0)) (p.zy.getD 0 (.literal 0))] ++
  arrayEqualRules dim p.zk0 (expectedTerms p dim lidb) ++
  arrayEqualRules dim p.zk1 (expectedTerms p dim lidb)

theorem point_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : PointValues (Term n))
    (tl : HTailF2) (g : Forest.Heard) (binds : p.word xs = pointData g) :
    Holds (pointRules p tl.z1.call.n tl.lidb) (xs.map Self.readExt) ↔ tl.pointsHeld g = true := by
  have he := fun a b => equal_words a b xs (word_ok xs hx a) (word_ok xs hx b)
  have be := congrArg PointValues.e binds
  have by' := congrArg PointValues.zy binds
  have bx := congrArg PointValues.zx binds
  have b0 := congrArg PointValues.zk0 binds
  have b1 := congrArg PointValues.zk1 binds
  change termsWord xs p.e = g.e at be
  change termsWord xs p.zy = g.zy at by'
  change termsWord xs p.zx = g.zx at bx
  change termsWord xs p.zk0 = g.zk.getD 0 #[] at b0
  change termsWord xs p.zk1 = g.zk.getD 1 #[] at b1
  have expected (i : Nat) (hi : i < tl.z1.call.n) :
      (termsWord xs (expectedTerms p tl.z1.call.n tl.lidb)).getD i zeroE =
        Second.expectedPoint tl g i := by
    by_cases h : i < tl.z1.call.n-min tl.z1.call.n tl.lidb
    · have atIndex : (expectedTerms p tl.z1.call.n tl.lidb).getD i (.literal 0) =
          p.zy.getD (1+i) (.literal 0) := by simp [expectedTerms, Array.getD, hi, h]
      rw [termsWord_getD, atIndex, ← termsWord_getD, by']
      simp only [Second.expectedPoint, h, ite_true]
    · have atIndex : (expectedTerms p tl.z1.call.n tl.lidb).getD i (.literal 0) =
          p.zx.getD (i-(tl.z1.call.n-min tl.z1.call.n tl.lidb)) (.literal 0) := by
        simp [expectedTerms, Array.getD, hi, h]
      rw [termsWord_getD, atIndex, ← termsWord_getD, bx]
      simp only [Second.expectedPoint, h, ite_false]
  rw [pointRules, holds_append, holds_append, holds_append, he, he,
    arrayEqualRules_iff xs hx, arrayEqualRules_iff xs hx]
  simp only [Term.word]
  have ho : E.ofTriple (Slice.ofE (1 : Cb.Gl.E)) = oneE := rfl
  simp only [ho, ← termsWord_getD, be, by', b0, b1]
  unfold pointsHeld
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    allBelow, Self.allFrom_iff, Nat.zero_add, List.all_eq_true, List.mem_range,
    callWeightAgain, Nat.reduceBEq, ite_true]
  simp +contextual only [expected, Second.expectedPoint, Bool.false_eq_true, ite_false, and_assoc]
  simp only [and_assoc, and_left_comm, and_comm]

def powersRules {n : Nat} (theta : Term n) (c4 c5 : Array (Term n)) (tau : Nat) : List (Rule n) :=
  arrayEqualRules tau c4 ((Array.range tau).map (powTerm theta)) ++ arrayEqualRules tau c5 c4
theorem powersRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (theta : Term n) (c4 c5 : Array (Term n)) (tau : Nat) :
    Holds (powersRules theta c4 c5 tau) (xs.map Self.readExt) ↔
      (List.range tau).all (fun u => (termsWord xs c4).getD u zeroE == powE (theta.word xs) u &&
        (termsWord xs c5).getD u zeroE == (termsWord xs c4).getD u zeroE) = true := by
  rw [powersRules, holds_append, arrayEqualRules_iff xs hx, arrayEqualRules_iff xs hx]
  simp only [allBelow, Self.allFrom_iff, Nat.zero_add, List.all_eq_true,
    List.mem_range, Bool.and_eq_true]
  have atIndex (u : Nat) (hu : u < tau) :
      (termsWord xs ((Array.range tau).map (powTerm theta))).getD u zeroE = powE (theta.word xs) u := by
    simp [termsWord, Array.getD, hu, powTerm_word]
  constructor
  · intro h u hu
    exact ⟨by simpa only [atIndex u hu] using h.1 u hu,h.2 u hu⟩
  · intro h
    exact ⟨fun u hu => by simpa only [atIndex u hu] using (h u hu).1,
      fun u hu => (h u hu).2⟩

structure SecondPlan (n : Nat) where
  points : PointValues (Term n)
  planes : Planes (Term n)
  pieces : Want → PieceValues (Term n)
  ties : Nat → TieValues (Term n)
  theta : Term n
  c4 : Array (Term n)
  c5 : Array (Term n)
  fs : List (ReadFunction (Term n))
  L4 : Array (Term n)

def shapeGuards (tl : HTailF2) (F : Fork) (g : Forest.Heard) (nbW : Nat) (W : List Want) : Bool :=
  ((F.trees.getD tl.ix.ZZ {}).rows.size == 2*nbW+2 && tl.forestHeld g &&
    [0,1].all (tl.callHeld g nbW)) && tl.piecesTile F W &&
  (let T := F.trees.getD tl.ix.ZZ {}
   (T.rows.getD (2*nbW) {}).coef.size == tl.tau &&
   (T.rows.getD (2*nbW+1) {}).coef.size == tl.tau &&
   (T.rows.getD (2*nbW+1) {}).L.size == 2*tl.mz &&
   tl.gamX.size == tl.NM && tl.gamV.size == tl.NM &&
   (List.range tl.NM).all (tl.tieShapeHeld F) &&
   tl.shp.foldl (fun n s => n+s.m) 0 == tl.mz && tl.planesShapeHeld F g) &&
  tl.readShapeHeld (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L)

def secondRules {n : Nat} (p : SecondPlan n) (tl : HTailF2) (F : Fork) (g : Forest.Heard)
    (jo nbW : Nat) (W : List Want) : List (Rule n) :=
  staticRules (shapeGuards tl F g nbW W) ++
  pointRules p.points tl.z1.call.n tl.lidb ++ powersRules p.theta p.c4 p.c5 tl.tau ++
  weightRules tl W jo (F.trees.getD tl.ix.BZ {}).K p.planes p.pieces ++
  (List.range tl.NM).flatMap (fun mu =>
    tieRules (p.ties mu) tl.tau (F.planClaimsF+tl.firstAgain mu)
      (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
      (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz) ++
  readRules tl p.theta F.planClaimsF p.fs p.L4

/-- Source encoding obligations; gamma words are the consumer's outputs and
must be connected to K8Consumer.Spec by the enclosing recomputation rows. -/
structure SecondBinding {n : Nat} (xs : Vector E n) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (nbW : Nat) (W : List Want) : Prop where
  points : p.points.word xs = pointData g
  planes : p.planes.word xs = planesData tl F g
  pieces : ∀ w ∈ W, (p.pieces w).word xs = pieceData tl F g w
  ties : ∀ mu < tl.NM, (p.ties mu).word xs =
    tieData tl F (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).L) mu
  theta : p.theta.word xs = F.theta
  c4 : termsWord xs p.c4 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).coef
  c5 : termsWord xs p.c5 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).coef
  fs : p.fs.map (ReadFunction.word xs) = tl.funs.toList.map readFunction
  L4 : termsWord xs p.L4 = ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L

theorem second_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo) (hw : tl.wants = some (nbW,W))
    (binds : SecondBinding xs p tl F g nbW W) :
    Holds (secondRules p tl F g jo nbW W) (xs.map Self.readExt) ↔ rkSelfTestP tl F = .ok () := by
  have ht : Holds ((List.range tl.NM).flatMap fun mu =>
      tieRules (p.ties mu) tl.tau (F.planClaimsF+tl.firstAgain mu)
        (tl.shp.getD mu {}).R (tl.shp.getD mu {}).m (tl.shp.getD mu {}).mS
        (tl.shp.getD mu {}).k (tl.off.getD mu 0) tl.mz) (xs.map Self.readExt) ↔
      (List.range tl.NM).all (tl.tieWeightsHeld F
        (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).L)) = true := by
    rw [holds_flatMap, List.all_eq_true]
    exact forall_congr' fun mu => imp_congr_right fun hm =>
      tie_rows_iff xs hx (p.ties mu) tl F _ mu (binds.ties mu (List.mem_range.mp hm))
  simp only [secondRules, holds_append, staticRules_iff, point_rows_iff xs hx _ tl g binds.points,
    powersRules_iff xs hx, weightRules_iff xs hx tl F g W jo p.planes p.pieces binds.planes binds.pieces,
    ht, read_rows_iff xs hx tl F _ p.theta p.fs p.L4 binds.theta binds.fs binds.L4,
    binds.theta, binds.c4, binds.c5]
  unfold rkSelfTestP
  simp only [hg, hj, hw, bind, Except.bind, pure, Except.pure]
  have lastGuard (b : Bool) (e : String) :
      (if b then (.ok () : Except String Unit) else throw e) = .ok () ↔ b = true := by
    cases b <;> simp
  simp only [Self.guard_next_iff, lastGuard, shapeGuards, Bool.and_eq_true]
  -- Both sides are conjunctions of the same Bool atoms in different orders.
  -- Split them and match atoms syntactically: AC `simp` and default-transparency
  -- `assumption` unfold the large guard functions and time out.
  constructor <;> intro h <;> casesm* _ ∧ _ <;> and_intros <;> with_reducible assumption

def secondCircuit {n : Nat} (p : SecondPlan n) (tl : HTailF2) (F : Fork) (g : Forest.Heard)
    (jo nbW : Nat) (W : List Want) := Checks.circuit (secondRules p tl F g jo nbW W)

theorem second_soundness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo) (hw : tl.wants = some (nbW,W))
    (binds : SecondBinding xs p tl F g nbW W)
    {o : Ext (ZMod Code.pGold)} {d : ProverData (ZMod Code.pGold)}
    (h : (secondCircuit p tl F g jo nbW W).Spec (xs.map Self.readExt) o d) :
    rkSelfTestP tl F = .ok () :=
  (second_rows_iff xs hx p tl F g jo nbW W hg hj hw binds).1 (Checks.circuit_spec _ h)
theorem second_completeness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : SecondPlan n)
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo) (hw : tl.wants = some (nbW,W))
    (binds : SecondBinding xs p tl F g nbW W)
    (d : ProverData (ZMod Code.pGold)) (hint : ProverHint (ZMod Code.pGold))
    (h : rkSelfTestP tl F = .ok ()) :
    (secondCircuit p tl F g jo nbW W).ProverAssumptions (xs.map Self.readExt) d hint :=
  Checks.circuit_assumptions _ _ d hint ((second_rows_iff xs hx p tl F g jo nbW W hg hj hw binds).2 h)

end FlashVerify.Lane.Lookup.K8Claims.Weights
