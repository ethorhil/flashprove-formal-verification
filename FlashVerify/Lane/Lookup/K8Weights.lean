import FlashVerify.Lane.Lookup.K8Checks
import FlashVerify.Lane.Lookup.K8EqRun

/-! Arithmetic row plans for K8's second computation. EqRun is executed
symbolically in its original overwrite order, not supplied as expected values.
All source words have an explicit canonical encoding premise. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Weights
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2
open Arith Checks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem add_ok (a b : E) : okE (addE a b) = true := by
  simp only [okE_triple, addE_triple, Fmt.Fld.okE, Fmt.Fld.addE, Fmt.Fld.ok_add, Bool.and_self]
theorem sub_ok (a b : E) : okE (subE a b) = true := by
  simp only [okE_triple, subE_triple, Fmt.Fld.okE, Fmt.Fld.subE, Fmt.Fld.ok_sub, Bool.and_self]
theorem mul_ok (a b : E) : okE (mulE a b) = true := by
  simp only [okE_triple, mulE_triple, Fmt.Fld.okE, Fmt.Fld.mulE, Fmt.Fld.ok_add, Bool.and_self]
theorem scale_ok (s : F) (a : E) : okE (scaleE s a) = true := by
  simp only [okE_triple, scaleE_triple, Fmt.Fld.okE, Fmt.Fld.scaleE, Fmt.Fld.ok_mul, Bool.and_self]

theorem word_ok {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (t : Term n) : okE (t.word xs) = true := by
  induction t with
  | source j => exact hx j
  | literal x =>
    change Fmt.Fld.two.okE (OnBytes.Slice.ofE x) = true
    exact FlashVerify.E3.okE_ofE x
  | add a b _ _ => exact add_ok _ _
  | sub a b _ _ => exact sub_ok _ _
  | mul a b _ _ => exact mul_ok _ _

def scalarTerm {n : Nat} (v : Nat) : Term n := .literal (OnBytes.Slice.readE (OnBytes.Model.ofNat v))
def scaleTerm {n : Nat} (a : Term n) (v : Nat) : Term n := .mul (scalarTerm v) a

theorem scaleTerm_word {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (a : Term n) (v : Nat) : (scaleTerm a v).word xs = scaleNat (a.word xs) v := by
  apply OnBytes.Slice.readE_inj _ _ (word_ok xs hx _) (scale_ok _ _)
  rw [word_value]
  simp only [scaleTerm, scalarTerm, Term.value, OnBytes.Model.ofNat,
    OnBytes.Slice.readE_ofF, OnBytes.Slice.readE_scale, Algebra.smul_def]
  rw [word_value]

def runRules {n : Nat} (z : Array (Term n)) (first count : Nat)
    (factor : Term n) (actual : Array (Term n)) : List (Rule n) :=
  ((valuesLoop count (startTerms z first)).zipIdx).flatMap fun p =>
    [Checks.equal (actual.getD p.2 (.literal 0)) (.mul factor p.1)]

theorem runRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (z : Array (Term n)) (first count : Nat) (factor : Term n) (actual : Array (Term n)) :
    Holds (runRules z first count factor actual) (xs.map Self.readExt) ↔
      EqRun.all (termsWord xs z) first count
        (fun j e => (termsWord xs actual).getD j zeroE == mulE (factor.word xs) e) = true := by
  unfold runRules EqRun.all
  rw [← startTerms_word xs z first, valuesLoop_all]
  simp only [holds_flatMap, List.all_eq_true]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _)]
  simp only [Term.word, termsWord_getD]

def plainRules {n : Nat} (z : Array (Term n)) (count : Nat) (actual : Array (Term n)) :
    List (Rule n) :=
  (List.range count).flatMap fun r =>
    [Checks.equal (actual.getD r (.literal 0)) (eqPlainTerm z r)]
theorem plainRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (z : Array (Term n)) (count : Nat) (actual : Array (Term n)) :
    Holds (plainRules z count actual) (xs.map Self.readExt) ↔
      (List.range count).all (fun r =>
        (termsWord xs actual).getD r zeroE == eqPlainF (termsWord xs z) r) = true := by
  simp only [plainRules, holds_flatMap, List.all_eq_true]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  rw [equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _), eqPlainTerm_word,
    termsWord_getD]

def onesRules {n : Nat} (actual : Array (Term n)) : List (Rule n) :=
  actual.toList.flatMap fun a => [Checks.equal a (.literal 1)]
theorem onesRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (actual : Array (Term n)) :
    Holds (onesRules actual) (xs.map Self.readExt) ↔
      (termsWord xs actual).all (· == oneE) = true := by
  simp only [onesRules, holds_flatMap, termsWord, ← Array.all_toList,
    Array.toList_map, List.all_map, List.all_eq_true, Function.comp_def]
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  rw [equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _), literal_one_word]

@[ext] structure Planes (α : Type) where
  theta : α
  bitFactor : α
  zb0 : Array α
  zb1 : Array α
  c0 : Array α
  c1 : Array α
  c2 : Array α
  L0 : Array α
  L1 : Array α
  L2 : Array α
deriving BEq

def Planes.word {n : Nat} (xs : Vector E n) (p : Planes (Term n)) : Planes E :=
  ⟨p.theta.word xs, p.bitFactor.word xs, termsWord xs p.zb0, termsWord xs p.zb1,
    termsWord xs p.c0, termsWord xs p.c1, termsWord xs p.c2,
    termsWord xs p.L0, termsWord xs p.L1, termsWord xs p.L2⟩

def rowRules {n : Nat} (z coef L : Array (Term n)) (factor : Term n) (k : Nat) :
    List (Rule n) :=
  plainRules (z.extract 0 5) 32 coef ++
    runRules (z.extract 5 z.size) 0 k factor L
def rowHeld (z coef L : Array E) (factor : E) (k : Nat) : Bool :=
  (List.range 32).all (fun r => coef.getD r zeroE == eqPlainF (z.extract 0 5) r) &&
    EqRun.all (z.extract 5 z.size) 0 k (fun x e => L.getD x zeroE == mulE factor e)
theorem termsWord_extract {n : Nat} (xs : Vector E n) (ts : Array (Term n)) (a b : Nat) :
    termsWord xs (ts.extract a b) = (termsWord xs ts).extract a b := by
  simp [termsWord, Array.map_extract]
theorem rowRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (z coef L : Array (Term n)) (factor : Term n) (k : Nat) :
    Holds (rowRules z coef L factor k) (xs.map Self.readExt) ↔
      rowHeld (termsWord xs z) (termsWord xs coef) (termsWord xs L) (factor.word xs) k = true := by
  rw [rowRules, holds_append, plainRules_iff xs hx, runRules_iff xs hx]
  simp only [rowHeld, Bool.and_eq_true, termsWord_extract, termsWord_size]

def scaledRules {n : Nat} (kappa : Term n) (L : Array (Term n)) (k : Nat) : List (Rule n) :=
  (List.range k).flatMap fun x =>
    [Checks.equal (L.getD x (.literal 0)) (scaleTerm kappa (2^(x%32)))]
theorem scaledRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (kappa : Term n) (L : Array (Term n)) (k : Nat) :
    Holds (scaledRules kappa L k) (xs.map Self.readExt) ↔
      allBelow k (fun x => (termsWord xs L).getD x zeroE ==
        scaleNat (kappa.word xs) (2^(x%32))) = true := by
  simp only [scaledRules, holds_flatMap, List.mem_range, allBelow, Self.allFrom_iff, Nat.zero_add]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  rw [equal_words _ _ xs (word_ok xs hx _) (word_ok xs hx _),
    scaleTerm_word xs hx, termsWord_getD]

def planesRules {n : Nat} (p : Planes (Term n)) (jo k : Nat) : List (Rule n) :=
  onesRules p.c2 ++
  rowRules p.zb0 p.c0 p.L0 (.mul (kappaTerm p.theta (jo+1)) p.bitFactor) k ++
  rowRules p.zb1 p.c1 p.L1 (.mul (kappaTerm p.theta (jo+2)) (.sub (.literal 0) (.literal 1))) k ++
  scaledRules (kappaTerm p.theta (jo+3)) p.L2 k

def planesHeld (p : Planes E) (jo k : Nat) : Bool :=
  p.c2.all (· == oneE) &&
    (rowHeld p.zb0 p.c0 p.L0 (mulE (t2fKappaByText p.theta (jo+1)) p.bitFactor) k &&
     rowHeld p.zb1 p.c1 p.L1 (mulE (t2fKappaByText p.theta (jo+2)) (subE zeroE oneE)) k) &&
    allBelow k (fun x => p.L2.getD x zeroE == scaleNat (t2fKappaByText p.theta (jo+3)) (2^(x%32)))

theorem planesRules_iff {n : Nat} (xs : Vector E n) (hx : ∀ j : Fin n, okE xs[j] = true)
    (p : Planes (Term n)) (jo k : Nat) :
    Holds (planesRules p jo k) (xs.map Self.readExt) ↔ planesHeld (p.word xs) jo k = true := by
  simp only [planesRules, holds_append, onesRules_iff xs hx, rowRules_iff xs hx,
    scaledRules_iff xs hx, Planes.word, planesHeld, Bool.and_eq_true,
    Term.word, kappaTerm_word]
  tauto

def planesData (tl : HTailF2) (F : Fork) (g : Forest.Heard) : Planes E :=
  let B := F.trees.getD tl.ix.BZ {}
  ⟨F.theta, tl.bitFactor9, g.zb0, g.zb1,
    (B.rows.getD 0 {}).coef, (B.rows.getD 1 {}).coef, (B.rows.getD 2 {}).coef,
    (B.rows.getD 0 {}).L, (B.rows.getD 1 {}).L, (B.rows.getD 2 {}).L⟩

theorem planesHeld_upstream (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo : Nat) :
    planesHeld (planesData tl F g) jo (F.trees.getD tl.ix.BZ {}).K =
      tl.planesWeightsHeld F g jo := by
  simp [planesHeld, planesData, rowHeld, planesWeightsHeld, Forest.Heard.zb,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, Nat.add_assoc]

/-- The exact word-level plane guard, from one circuit over shared sources.
The binding equates routed arrays/operands, not guard truth or computed weights. -/
theorem planes_rows_iff {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : Planes (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo : Nat)
    (binds : p.word xs = planesData tl F g) :
    Holds (planesRules p jo (F.trees.getD tl.ix.BZ {}).K) (xs.map Self.readExt) ↔
      tl.planesWeightsHeld F g jo = true := by
  rw [planesRules_iff xs hx, binds, planesHeld_upstream]

def planesCircuit {n : Nat} (p : Planes (Term n)) (jo k : Nat) :=
  Checks.circuit (planesRules p jo k)

theorem planes_soundness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : Planes (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo : Nat)
    (binds : p.word xs = planesData tl F g) {o : Ext (ZMod Code.pGold)}
    {d : ProverData (ZMod Code.pGold)}
    (h : (planesCircuit p jo (F.trees.getD tl.ix.BZ {}).K).Spec (xs.map Self.readExt) o d) :
    tl.planesWeightsHeld F g jo = true :=
  (planes_rows_iff xs hx p tl F g jo binds).1 (Checks.circuit_spec _ h)

theorem planes_completeness {n : Nat} (xs : Vector E n)
    (hx : ∀ j : Fin n, okE xs[j] = true) (p : Planes (Term n))
    (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo : Nat)
    (binds : p.word xs = planesData tl F g)
    (d : ProverData (ZMod Code.pGold)) (hint : ProverHint (ZMod Code.pGold))
    (h : tl.planesWeightsHeld F g jo = true) :
    (planesCircuit p jo (F.trees.getD tl.ix.BZ {}).K).ProverAssumptions
      (xs.map Self.readExt) d hint :=
  Checks.circuit_assumptions _ _ d hint ((planes_rows_iff xs hx p tl F g jo binds).2 h)

def Planes.pack (p : Planes E) : Array E :=
  #[p.theta,p.bitFactor] ++ p.zb0 ++ p.zb1 ++ p.c0 ++ p.c1 ++ p.c2 ++ p.L0 ++ p.L1 ++ p.L2
def route (n first count : Nat) : Array (Term n) :=
  (Array.range count).map fun j => Arith.coord n (first+j)
def Planes.routes (p : Planes E) : Planes (Term p.pack.size) :=
  let n := p.pack.size
  let z0 := 2
  let z1 := z0+p.zb0.size
  let c0 := z1+p.zb1.size
  let c1 := c0+p.c0.size
  let c2 := c1+p.c1.size
  let L0 := c2+p.c2.size
  let L1 := L0+p.L0.size
  let L2 := L1+p.L1.size
  ⟨Arith.coord n 0, Arith.coord n 1, route n z0 p.zb0.size, route n z1 p.zb1.size,
    route n c0 p.c0.size, route n c1 p.c1.size, route n c2 p.c2.size,
    route n L0 p.L0.size, route n L1 p.L1.size, route n L2 p.L2.size⟩

theorem coord_word (pool : Array E) (j : Nat) :
    (Arith.coord pool.size j).word pool.toVector = pool.getD j zeroE := by
  by_cases hj : j < pool.size
  · simp [Arith.coord, Term.word, Array.getD, hj]
  · simp [Arith.coord, Array.getD, hj, literal_zero_word]

theorem route_word (pool : Array E) (first count : Nat) :
    termsWord pool.toVector (route pool.size first count) =
      (Array.range count).map (fun j => pool.getD (first+j) zeroE) := by
  simp only [route, termsWord, Array.map_map, Function.comp_def, coord_word]

theorem getD_segment (a b c : Array E) (j : Nat) (hj : j < b.size) :
    (a++b++c).getD (a.size+j) zeroE = b[j] := by
  rw [← Array.getElem_eq_getD (h := by simp only [Array.size_append]; omega)]
  rw [Array.getElem_append_left (by simp only [Array.size_append]; omega)]
  rw [Array.getElem_append_right (by omega)]
  simp

theorem route_select (pool actual : Array E) (first : Nat)
    (select : ∀ j, (hj : j < actual.size) → pool.getD (first+j) zeroE = actual[j]) :
    termsWord pool.toVector (route pool.size first actual.size) = actual := by
  rw [route_word]
  apply Array.ext
  · simp
  · intro j _ hj
    simpa only [Array.getElem_map, Array.getElem_range] using select j hj

theorem route_segment (a b c : Array E) :
    termsWord (a++b++c).toVector (route (a++b++c).size a.size b.size) = b :=
  route_select _ b a.size (getD_segment a b c)

set_option maxHeartbeats 200000 in
theorem routes_word (p : Planes E) : p.routes.word p.pack.toVector = p := by
  have ht : #[p.theta,p.bitFactor].size = 2 := rfl
  apply Planes.ext <;> dsimp only [Planes.routes, Planes.word]
  · rw [coord_word]
    simp only [Planes.pack, Array.append_assoc, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left (by simp)]
    rfl
  · rw [coord_word]
    simp only [Planes.pack, Array.append_assoc, Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_append_left (by simp)]
    rfl
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]) p.zb0 (p.zb1++p.c0++p.c1++p.c2++p.L0++p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0) p.zb1 (p.c0++p.c1++p.c2++p.L0++p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1) p.c0 (p.c1++p.c2++p.L0++p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1++p.c0) p.c1 (p.c2++p.L0++p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1++p.c0++p.c1) p.c2 (p.L0++p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1++p.c0++p.c1++p.c2) p.L0 (p.L1++p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1++p.c0++p.c1++p.c2++p.L0) p.L1 (p.L2) j hj
  · apply route_select
    intro j hj
    simpa only [Planes.pack, Array.append_assoc, Array.append_empty, Array.size_append, ht, Nat.add_assoc] using
      getD_segment (#[p.theta,p.bitFactor]++p.zb0++p.zb1++p.c0++p.c1++p.c2++p.L0++p.L1) p.L2 (#[]) j hj
end FlashVerify.Lane.Lookup.K8Claims.Weights
