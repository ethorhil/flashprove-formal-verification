import FlashVerify.Lane.Lookup.K8Weights

/-! The entire piece-weight guard, including the iterator's first column,
first row, far corner, nonzero checks and zero padding on every side.
All challenge and ledger operands are routed from the shared source vector. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2
open Arith Checks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

def runPlan {n : Nat} (z : Array (Term n)) (first count : Nat)
    (f : Nat → Term n → List (Rule n)) : List (Rule n) :=
  ((valuesLoop count (startTerms z first)).zipIdx).flatMap fun p => f p.2 p.1
theorem runPlan_iff {n : Nat} (xs : Vector E n)
    (z : Array (Term n)) (first count : Nat) (f : Nat → Term n → List (Rule n))
    (test : Nat → E → Bool)
    (bridge : ∀ j t, Holds (f j t) (xs.map Self.readExt) ↔ test j (t.word xs) = true) :
    Holds (runPlan z first count f) (xs.map Self.readExt) ↔
      EqRun.all (termsWord xs z) first count test = true := by
  unfold runPlan EqRun.all
  rw [← startTerms_word xs z first, valuesLoop_all]
  simp only [holds_flatMap, List.all_eq_true]
  apply forall_congr'
  intro p
  exact imp_congr_right (fun _ => bridge p.2 p.1)

def productRules {n : Nat} (a b expected : Term n) : List (Rule n) :=
  [Checks.nonzero expected] ++ [Checks.equal (.mul a b) expected]
theorem productRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (a b expected : Term n) :
    Holds (productRules a b expected) (xs.map Self.readExt) ↔
      (!isZeroE (expected.word xs) && mulE (a.word xs) (b.word xs) == expected.word xs) = true := by
  rw [productRules, holds_append,
    nonzero_words _ xs (word_ok xs hx _),
    equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _)]
  simp only [Term.word, Bool.and_eq_true]

def zeroRules {n : Nat} (actual : Array (Term n)) (first count : Nat) : List (Rule n) :=
  (List.range count).flatMap fun j => [Checks.equal (actual.getD (first+j) (.literal 0)) (.literal 0)]
theorem zeroRules_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (actual : Array (Term n)) (first count : Nat) :
    Holds (zeroRules actual first count) (xs.map Self.readExt) ↔
      allFrom (fun j => isZeroE ((termsWord xs actual).getD j zeroE)) count first = true := by
  simp only [zeroRules, holds_flatMap, List.mem_range, Self.allFrom_iff]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  rw [holds_equal]
  simp only [Term.value]
  rw [← word_value]
  simpa only [termsWord_getD] using
    (OnBytes.Slice.isZeroE_iff _ (word_ok xs hx (actual.getD (first+j) (.literal 0)))).symm

@[ext] structure PieceValues (α : Type) where
  theta : α
  zy0 : α
  zk : Array α
  cv : Array α
  L : Array α
deriving BEq
def PieceValues.word {n : Nat} (xs : Vector E n) (p : PieceValues (Term n)) : PieceValues E :=
  ⟨p.theta.word xs,p.zy0.word xs,termsWord xs p.zk,termsWord xs p.cv,termsWord xs p.L⟩
def pieceData (tl : HTailF2) (F : Fork) (g : Forest.Heard) (w : Want) : PieceValues E :=
  let row := (F.trees.getD tl.ix.ZZ {}).rows.getD w.row {}
  ⟨F.theta,g.zy.getD 0 zeroE,g.zk.getD w.call #[],row.coef,row.L⟩

def pieceKa {n : Nat} (p : PieceValues (Term n)) (w : Want) (jo : Nat) : Term n :=
  .mul (kappaTerm p.theta jo)
    (if w.call == 0 then .sub (.literal 1) p.zy0 else p.zy0)
def pieceRules {n : Nat} (p : PieceValues (Term n)) (w : Want) (off CP jo : Nat) : List (Rule n) :=
  let ka := pieceKa p w jo
  let mk := Term.sub (.literal 0) ka
  let cv0 := p.cv.getD w.r0 (.literal 0)
  let L0 := p.L.getD w.c0 (.literal 0)
  [Checks.nonzero ka] ++ [Checks.nonzero cv0] ++ [Checks.nonzero L0] ++
  runPlan p.zk off w.Cp (fun cc e =>
    productRules cv0 (p.L.getD (w.c0+cc) (.literal 0)) (.mul mk e)) ++
  (List.range w.Rp).flatMap (fun r =>
    productRules (p.cv.getD (w.r0+r) (.literal 0)) L0
      (.mul mk (eqPlainTerm p.zk (off+r*CP)))) ++
  [Checks.equal (.mul (p.cv.getD (w.r0+w.Rp-1) (.literal 0))
      (p.L.getD (w.c0+w.Cp-1) (.literal 0)))
    (.mul mk (eqPlainTerm p.zk (off+(w.Rp-1)*CP+(w.Cp-1))))] ++
  zeroRules p.cv 0 w.r0 ++ zeroRules p.cv (w.r0+w.Rp) (p.cv.size-(w.r0+w.Rp)) ++
  zeroRules p.L 0 w.c0 ++ zeroRules p.L (w.c0+w.Cp) (p.L.size-(w.c0+w.Cp))

def pieceHeld (p : PieceValues E) (w : Want) (off CP jo : Nat) : Bool :=
  let ka := mulE (t2fKappaByText p.theta jo)
    (if w.call == 0 then subE oneE p.zy0 else p.zy0)
  let mk := subE zeroE ka
  let cv0 := p.cv.getD w.r0 zeroE
  let L0 := p.L.getD w.c0 zeroE
  !isZeroE ka && !isZeroE cv0 && !isZeroE L0 &&
    (EqRun.all p.zk off w.Cp fun cc e =>
      let v := mulE mk e
      !isZeroE v && mulE cv0 (p.L.getD (w.c0+cc) zeroE) == v) &&
    ((List.range w.Rp).all fun r =>
      let v := mulE mk (eqPlainF p.zk (off+r*CP))
      !isZeroE v && mulE (p.cv.getD (w.r0+r) zeroE) L0 == v) &&
    mulE (p.cv.getD (w.r0+w.Rp-1) zeroE) (p.L.getD (w.c0+w.Cp-1) zeroE) ==
      mulE mk (eqPlainF p.zk (off+(w.Rp-1)*CP+(w.Cp-1))) &&
    allFrom (fun r => isZeroE (p.cv.getD r zeroE)) w.r0 0 &&
    allFrom (fun r => isZeroE (p.cv.getD r zeroE)) (p.cv.size-(w.r0+w.Rp)) (w.r0+w.Rp) &&
    allFrom (fun cc => isZeroE (p.L.getD cc zeroE)) w.c0 0 &&
    allFrom (fun cc => isZeroE (p.L.getD cc zeroE)) (p.L.size-(w.c0+w.Cp)) (w.c0+w.Cp)

theorem pieceKa_word {n : Nat} (xs : Vector E n) (p : PieceValues (Term n)) (w : Want) (jo : Nat) :
    (pieceKa p w jo).word xs = mulE (t2fKappaByText (p.theta.word xs) jo)
      (if w.call == 0 then subE oneE (p.zy0.word xs) else p.zy0.word xs) := by
  unfold pieceKa
  simp only [Term.word, kappaTerm_word]
  split <;> rfl

theorem pieceRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (p : PieceValues (Term n)) (w : Want) (off CP jo : Nat) :
    Holds (pieceRules p w off CP jo) (xs.map Self.readExt) ↔
      pieceHeld (p.word xs) w off CP jo = true := by
  have run := runPlan_iff xs p.zk off w.Cp
    (fun cc e => productRules (p.cv.getD w.r0 (.literal 0))
      (p.L.getD (w.c0+cc) (.literal 0)) (.mul (.sub (.literal 0) (pieceKa p w jo)) e))
    (fun cc e => !isZeroE (mulE (subE zeroE ((pieceKa p w jo).word xs)) e) &&
      mulE ((termsWord xs p.cv).getD w.r0 zeroE)
        ((termsWord xs p.L).getD (w.c0+cc) zeroE) ==
          mulE (subE zeroE ((pieceKa p w jo).word xs)) e)
    (fun cc e => by
      simpa only [Term.word, literal_zero_word, termsWord_getD] using productRules_iff xs hx
        (p.cv.getD w.r0 (.literal 0)) (p.L.getD (w.c0+cc) (.literal 0))
        (.mul (.sub (.literal 0) (pieceKa p w jo)) e))
  have hn := fun a => nonzero_words a xs (word_ok xs hx a)
  have he := fun a b => equal_words a b xs (word_ok xs hx a) (word_ok xs hx b)
  simp only [pieceRules, holds_append, run, holds_flatMap,
    productRules_iff xs hx, zeroRules_iff xs hx, hn, he]
  simp only [pieceHeld, PieceValues.word, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, termsWord_getD, Term.word, eqPlainTerm_word,
    pieceKa_word, termsWord_size]
  have hz : E.ofTriple (Slice.ofE (0 : Cb.Gl.E)) = zeroE := rfl
  simp only [hz, and_assoc]

theorem pieceHeld_upstream (tl : HTailF2) (F : Fork) (g : Forest.Heard) (w : Want) (jo : Nat) :
    pieceHeld (pieceData tl F g w) w ((tl.zOf w.call).pieces.getD w.i {}).off
      ((tl.zOf w.call).pieces.getD w.i {}).CP jo =
      tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo) w := by
  rfl

theorem piece_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : PieceValues (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (w : Want) (jo : Nat)
    (binds : p.word xs = pieceData tl F g w) :
    Holds (pieceRules p w ((tl.zOf w.call).pieces.getD w.i {}).off
      ((tl.zOf w.call).pieces.getD w.i {}).CP jo) (xs.map Self.readExt) ↔
      tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo) w = true := by
  rw [pieceRules_iff xs hx, binds, pieceHeld_upstream]

def pieceCircuit {n : Nat} (p : PieceValues (Term n)) (w : Want) (off CP jo : Nat) :=
  Checks.circuit (pieceRules p w off CP jo)

theorem piece_soundness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : PieceValues (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (w : Want) (jo : Nat)
    (binds : p.word xs = pieceData tl F g w) {o : Ext (ZMod Code.pGold)}
    {d : ProverData (ZMod Code.pGold)}
    (h : (pieceCircuit p w ((tl.zOf w.call).pieces.getD w.i {}).off
      ((tl.zOf w.call).pieces.getD w.i {}).CP jo).Spec (xs.map Self.readExt) o d) :
    tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo) w = true :=
  (piece_rows_iff xs hx p tl F g w jo binds).1 (Checks.circuit_spec _ h)

theorem piece_completeness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : PieceValues (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (w : Want) (jo : Nat)
    (binds : p.word xs = pieceData tl F g w)
    (d : ProverData (ZMod Code.pGold)) (hint : ProverHint (ZMod Code.pGold))
    (h : tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo) w = true) :
    (pieceCircuit p w ((tl.zOf w.call).pieces.getD w.i {}).off
      ((tl.zOf w.call).pieces.getD w.i {}).CP jo).ProverAssumptions
      (xs.map Self.readExt) d hint :=
  Checks.circuit_assumptions _ _ d hint ((piece_rows_iff xs hx p tl F g w jo binds).2 h)

def PieceValues.pack (p : PieceValues E) : Array E := #[p.theta,p.zy0]++p.zk++p.cv++p.L
def PieceValues.routes (p : PieceValues E) : PieceValues (Term p.pack.size) :=
  let n := p.pack.size
  ⟨Arith.coord n 0,Arith.coord n 1,route n 2 p.zk.size,
    route n (2+p.zk.size) p.cv.size,route n (2+p.zk.size+p.cv.size) p.L.size⟩

theorem piece_routes_word (p : PieceValues E) : p.routes.word p.pack.toVector = p := by
  have ht : #[p.theta,p.zy0].size = 2 := rfl
  apply PieceValues.ext <;> dsimp only [PieceValues.routes, PieceValues.word]
  · rw [coord_word]
    simp only [PieceValues.pack, Array.append_assoc, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left (by simp)]
    rfl
  · rw [coord_word]
    simp only [PieceValues.pack, Array.append_assoc, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left (by simp)]
    rfl
  · apply route_select
    intro j hj
    simpa only [PieceValues.pack, Array.append_assoc, Array.size_append, ht, Nat.add_assoc] using
      getD_segment #[p.theta,p.zy0] p.zk (p.cv++p.L) j hj
  · apply route_select
    intro j hj
    simpa only [PieceValues.pack, Array.append_assoc, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.zy0]++p.zk) p.cv p.L j hj
  · apply route_select
    intro j hj
    simpa only [PieceValues.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht,
      Nat.add_assoc] using getD_segment (#[p.theta,p.zy0]++p.zk++p.cv) p.L #[] j hj

end FlashVerify.Lane.Lookup.K8Claims.Weights
