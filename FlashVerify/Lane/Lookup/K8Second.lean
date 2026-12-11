import FlashVerify.Lane.Lookup.K8Self

/-! Circuit components of rkSelfTestP. The challenge point routes below are
computed from upstream's indices; in particular the common point starts at
zy[1], not zy[0]. Call weights are computed inside the circuit. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Second
open FlashVerify.E3 OnBytes OnBytes.Model OnBytes.Model.HTailF2
open VerifiableInference.Desc.First.TailClaims
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
set_option Elab.async false

structure Points (n : Nat) (F : Type) where
  e0 : Ext F
  e1 : Ext F
  zy0 : Ext F
  p0 : Vector (Ext F) n
  p1 : Vector (Ext F) n
  expected : Vector (Ext F) n
deriving ProvableStruct

def pairs {n : Nat} (i : Var (Points n) (ZMod Code.pGold)) :
    Vector (Var Pair (ZMod Code.pGold)) n :=
  i.p0.zipWith (fun a b => (⟨a,b⟩ : Var Pair (ZMod Code.pGold))) i.expected
def pairs1 {n : Nat} (i : Var (Points n) (ZMod Code.pGold)) :
    Vector (Var Pair (ZMod Code.pGold)) n :=
  i.p1.zipWith (fun a b => (⟨a,b⟩ : Var Pair (ZMod Code.pGold))) i.expected

def pointsMain {n : Nat} (i : Var (Points n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let _ ← Self.sameCircuit ⟨i.e0, subV ⟨1,0,0⟩ i.zy0⟩
  let _ ← Self.sameCircuit ⟨i.e1, i.zy0⟩
  let _ ← Circuit.map (pairs i) fun p => Self.sameCircuit p
  let _ ← Circuit.map (pairs1 i) fun p => Self.sameCircuit p
  return i.zy0
instance pointsElaborated {n : Nat} :
    ElaboratedCircuit (ZMod Code.pGold) (Points n) Ext pointsMain := by
  elaborate_circuit
def PointsSpec {n : Nat} (i : Points n (ZMod Code.pGold)) : Prop :=
  toE i.e0 = 1 - toE i.zy0 ∧ toE i.e1 = toE i.zy0 ∧
    (∀ j : Fin n, toE i.p0[j] = toE i.expected[j]) ∧
    ∀ j : Fin n, toE i.p1[j] = toE i.expected[j]
theorem points_soundness {n : Nat} :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (pointsMain (n := n))
      (fun _ _ => True) (fun i _ _ => PointsSpec i) := by
  circuit_proof_start [pointsMain, Self.sameCircuit]
  obtain ⟨h0,h1,hp0,hp1⟩ := h_holds
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,hz,_,_,_⟩ := h_input
    simp_all [subV, toE, Code.Cubic.ext_iff, circuit_norm, explicit_provable_type]
  · exact h1
  · intro j
    simpa [pairs, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hp0 j
  · intro j
    simpa [pairs1, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hp1 j
theorem points_completeness {n : Nat} :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (pointsMain (n := n))
      (fun i _ _ => PointsSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [pointsMain, Self.sameCircuit]
  obtain ⟨h0,h1,hp0,hp1⟩ := h_assumptions
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,hz,_,_,_⟩ := h_input
    simp_all [subV, toE, Code.Cubic.ext_iff, circuit_norm, explicit_provable_type]
  · exact h1
  · intro j
    simpa [pairs, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hp0 j
  · intro j
    simpa [pairs1, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hp1 j
def pointsCircuit {n : Nat} : GeneralFormalCircuit (ZMod Code.pGold) (Points n) Ext where
  main := pointsMain
  Spec i _ _ := PointsSpec i
  ProverAssumptions i _ _ := PointsSpec i
  soundness := points_soundness
  completeness := points_completeness

def expectedPoint (tl : HTailF2) (g : Forest.Heard) (i : Nat) : E :=
  let n := tl.z1.call.n
  let io := n - min n tl.lidb
  if i < io then g.zy.getD (1+i) zeroE else g.zx.getD (i-io) zeroE
def pointsInput (tl : HTailF2) (g : Forest.Heard) :
    Points tl.z1.call.n (ZMod Code.pGold) where
  e0 := Self.readExt (g.e.getD 0 zeroE)
  e1 := Self.readExt (g.e.getD 1 zeroE)
  zy0 := Self.readExt (g.zy.getD 0 zeroE)
  p0 := Vector.ofFn fun j => Self.readExt ((g.zk.getD 0 #[]).getD j.val zeroE)
  p1 := Vector.ofFn fun j => Self.readExt ((g.zk.getD 1 #[]).getD j.val zeroE)
  expected := Vector.ofFn fun j => Self.readExt (expectedPoint tl g j.val)

def PointsCanon (tl : HTailF2) (g : Forest.Heard) : Prop :=
  ∀ q ∈ [0,1], okE (g.e.getD q zeroE) = true ∧
    okE (callWeightAgain g q) = true ∧
    ∀ j, j < tl.z1.call.n →
      okE ((g.zk.getD q #[]).getD j zeroE) = true ∧ okE (expectedPoint tl g j) = true

theorem beq_read (a b : E) (ca : okE a = true) (cb : okE b = true) :
    (a == b) = true ↔ K8Word.readE a = K8Word.readE b :=
  OnBytes.Slice.beq_iff_readE a b ca cb

theorem points_iff (tl : HTailF2) (g : Forest.Heard) (hc : PointsCanon tl g) :
    PointsSpec (pointsInput tl g) ↔ tl.pointsHeld g = true := by
  have h0 := hc 0 (by simp)
  have h1 := hc 1 (by simp)
  have weights0 : K8Word.readE (callWeightAgain g 0) =
      1 - K8Word.readE (g.zy.getD 0 zeroE) := by
    simp only [callWeightAgain, Nat.reduceBEq, ite_true]
    change OnBytes.Slice.readE (subE oneE _) = 1 - OnBytes.Slice.readE _
    rw [OnBytes.Slice.readE_sub]
    rfl
  have weights1 : K8Word.readE (callWeightAgain g 1) =
      K8Word.readE (g.zy.getD 0 zeroE) := rfl
  unfold PointsSpec pointsInput
  simp only [Self.toE_readExt, Fin.getElem_fin, Vector.getElem_ofFn]
  unfold pointsHeld
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  rw [beq_read _ _ h0.1 h0.2.1, beq_read _ _ h1.1 h1.2.1, weights0, weights1]
  have at0 : ((List.range tl.z1.call.n).all fun i =>
      (g.zk.getD 0 #[]).getD i zeroE == expectedPoint tl g i) = true ↔
      ∀ j : Fin tl.z1.call.n, K8Word.readE ((g.zk.getD 0 #[]).getD j.val zeroE) =
        K8Word.readE (expectedPoint tl g j.val) := by
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h j
      exact (beq_read _ _ (h0.2.2 _ j.isLt).1 (h0.2.2 _ j.isLt).2).1 (h _ j.isLt)
    · intro h j hj
      exact (beq_read _ _ (h0.2.2 _ hj).1 (h0.2.2 _ hj).2).2 (h ⟨j,hj⟩)
  have at1 : ((List.range tl.z1.call.n).all fun i =>
      (g.zk.getD 1 #[]).getD i zeroE == expectedPoint tl g i) = true ↔
      ∀ j : Fin tl.z1.call.n, K8Word.readE ((g.zk.getD 1 #[]).getD j.val zeroE) =
        K8Word.readE (expectedPoint tl g j.val) := by
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h j
      exact (beq_read _ _ (h1.2.2 _ j.isLt).1 (h1.2.2 _ j.isLt).2).1 (h _ j.isLt)
    · intro h j hj
      exact (beq_read _ _ (h1.2.2 _ hj).1 (h1.2.2 _ hj).2).2 (h ⟨j,hj⟩)
  change _ ↔ (_ ∧ ((List.range _).all fun i =>
    (g.zk.getD 0 #[]).getD i zeroE == expectedPoint tl g i) = true) ∧
    (_ ∧ ((List.range _).all fun i =>
    (g.zk.getD 1 #[]).getD i zeroE == expectedPoint tl g i) = true)
  rw [at0, at1]
  tauto

structure Product (F : Type) where
  a : Ext F
  b : Ext F
  c : Ext F
deriving ProvableStruct
def productMain (i : Var Product (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) :=
  Self.sameCircuit ⟨i.c, mulExpr i.a i.b⟩
instance productElaborated :
    ElaboratedCircuit (ZMod Code.pGold) Product Ext productMain := by elaborate_circuit
def ProductSpec (i : Product (ZMod Code.pGold)) : Prop := toE i.c = toE i.a * toE i.b
theorem product_soundness : GeneralFormalCircuit.Soundness (ZMod Code.pGold) productMain
    (fun _ _ => True) (fun i _ _ => ProductSpec i) := by
  circuit_proof_start [productMain, Self.sameCircuit]
  obtain ⟨ha,hb,hc⟩ := h_input
  simp_all [ProductSpec, toE, Code.Cubic.ext_iff, mulExpr, circuit_norm,
    explicit_provable_type]
theorem product_completeness : GeneralFormalCircuit.Completeness (ZMod Code.pGold) productMain
    (fun i _ _ => ProductSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [productMain, Self.sameCircuit]
  obtain ⟨ha,hb,hc⟩ := h_input
  simp_all [ProductSpec, toE, Code.Cubic.ext_iff, mulExpr, circuit_norm,
    explicit_provable_type]
def productCircuit : GeneralFormalCircuit (ZMod Code.pGold) Product Ext where
  main := productMain
  Spec i _ _ := ProductSpec i
  ProverAssumptions i _ _ := ProductSpec i
  soundness := product_soundness
  completeness := product_completeness

structure Powers (n : Nat) (F : Type) where
  theta : Ext F
  c4 : Vector (Ext F) n
  c5 : Vector (Ext F) n
deriving ProvableStruct
def powerSteps {n : Nat} (i : Var (Powers (n+1)) (ZMod Code.pGold)) :
    Vector (Var Product (ZMod Code.pGold)) n :=
  Vector.ofFn fun j => ⟨i.c4[j.val], i.theta, i.c4[j.val+1]⟩
def powerCopies {n : Nat} (i : Var (Powers n) (ZMod Code.pGold)) :
    Vector (Var Pair (ZMod Code.pGold)) n :=
  i.c5.zipWith (fun a b => (⟨a,b⟩ : Var Pair (ZMod Code.pGold))) i.c4

def powersMain {n : Nat} (i : Var (Powers (n+1)) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let _ ← Self.sameCircuit ⟨i.c4[0], ⟨1,0,0⟩⟩
  let _ ← Circuit.map (powerSteps i) fun p => productCircuit p
  let _ ← Circuit.map (powerCopies i) fun p => Self.sameCircuit p
  return i.theta
instance powersElaborated {n : Nat} :
    ElaboratedCircuit (ZMod Code.pGold) (Powers (n+1)) Ext powersMain := by
  elaborate_circuit
def PowersSpec {n : Nat} (i : Powers n (ZMod Code.pGold)) : Prop :=
  (∀ j : Fin n, toE i.c4[j] = toE i.theta ^ j.val) ∧
    ∀ j : Fin n, toE i.c5[j] = toE i.c4[j]

theorem powers_soundness {n : Nat} :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (powersMain (n := n))
      (fun _ _ => True) (fun i _ _ => PowersSpec i) := by
  circuit_proof_start [powersMain, Self.sameCircuit, productCircuit]
  obtain ⟨h0, hs, hc⟩ := h_holds
  change (∀ j : Fin (n+1), toE input_c4[j.val] =
    toE (⟨input_theta_c0,input_theta_c1,input_theta_c2⟩ : Ext _) ^ j.val) ∧
    (∀ j : Fin (n+1), toE input_c5[j.val] = toE input_c4[j.val])
  have hz : toE input_c4[0] = 1 := by
    simpa [toE, Code.Cubic.ext_iff, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using h0
  have hstep : ∀ j (hj : j < n), toE input_c4[j+1] = toE input_c4[j] *
      toE ⟨input_theta_c0, input_theta_c1, input_theta_c2⟩ := by
    intro j hj
    have hh := hs ⟨j,hj⟩
    simpa [powerSteps, ProductSpec, circuit_norm, explicit_provable_type,
      ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using hh
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [hstep j (by omega), ih (by omega), pow_succ]
  · intro j
    simpa [powerCopies, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hc j

theorem powers_completeness {n : Nat} :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (powersMain (n := n))
      (fun i _ _ => PowersSpec i) (fun _ _ _ => True) := by
  circuit_proof_start [powersMain, Self.sameCircuit, productCircuit]
  change (∀ j : Fin (n+1), toE input_c4[j.val] =
    toE (⟨input_theta_c0,input_theta_c1,input_theta_c2⟩ : Ext _) ^ j.val) ∧
    (∀ j : Fin (n+1), toE input_c5[j.val] = toE input_c4[j.val]) at h_assumptions
  obtain ⟨hp,hc⟩ := h_assumptions
  refine ⟨?_, ?_, ?_⟩
  · have hh := hp ⟨0,by omega⟩
    simpa [toE, Code.Cubic.ext_iff, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hh
  · intro j
    have h0 := hp ⟨j.val,by omega⟩
    have h1 := hp ⟨j.val+1,by omega⟩
    have hh : toE input_c4[j.val+1] = toE input_c4[j.val] *
        toE ⟨input_theta_c0,input_theta_c1,input_theta_c2⟩ := by rw [h1,h0,pow_succ]
    simpa [powerSteps, ProductSpec, circuit_norm, explicit_provable_type,
      ← h_input, eval_vector, ProvableStruct.eval_eq_eval] using hh
  · intro j
    simpa [powerCopies, circuit_norm, explicit_provable_type, ← h_input, eval_vector,
      ProvableStruct.eval_eq_eval] using hc j
def powersCircuit {n : Nat} : GeneralFormalCircuit (ZMod Code.pGold) (Powers (n+1)) Ext where
  main := powersMain
  Spec i _ _ := PowersSpec i
  ProverAssumptions i _ _ := PowersSpec i
  soundness := powers_soundness
  completeness := powers_completeness

def powersInput (tl : HTailF2) (F : Fork) (nbW : Nat) :
    Powers tl.tau (ZMod Code.pGold) where
  theta := Self.readExt F.theta
  c4 := Vector.ofFn fun j => Self.readExt
    (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).coef.getD j.val zeroE)
  c5 := Vector.ofFn fun j => Self.readExt
    (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).coef.getD j.val zeroE)

def PowersCanon (tl : HTailF2) (F : Fork) (nbW : Nat) : Prop :=
  ∀ j, j < tl.tau →
    okE (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).coef.getD j zeroE) = true ∧
    okE (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).coef.getD j zeroE) = true ∧
    okE (powE F.theta j) = true

theorem powers_iff (tl : HTailF2) (F : Fork) (nbW : Nat) (hc : PowersCanon tl F nbW) :
    PowersSpec (powersInput tl F nbW) ↔
      (let T := F.trees.getD tl.ix.ZZ {}
       let c4 := (T.rows.getD (2*nbW) {}).coef
       let c5 := (T.rows.getD (2*nbW+1) {}).coef
       (List.range tl.tau).all fun u =>
         c4.getD u zeroE == powE F.theta u && c5.getD u zeroE == c4.getD u zeroE) = true := by
  unfold PowersSpec powersInput
  simp only [Self.toE_readExt, Fin.getElem_fin, Vector.getElem_ofFn,
    List.all_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨hp,he⟩ j hj
    refine ⟨?_, ?_⟩
    · apply (beq_read _ _ (hc j hj).1 (hc j hj).2.2).2
      exact (hp ⟨j,hj⟩).trans (OnBytes.Slice.readE_pow F.theta j).symm
    · exact (beq_read _ _ (hc j hj).2.1 (hc j hj).1).2 (he ⟨j,hj⟩)
  · intro h
    constructor <;> intro j
    · have hh := (beq_read _ _ (hc j.val j.isLt).1 (hc j.val j.isLt).2.2).1 (h j.val j.isLt).1
      exact hh.trans (OnBytes.Slice.readE_pow F.theta j.val)
    · exact (beq_read _ _ (hc j.val j.isLt).2.1 (hc j.val j.isLt).1).1 (h j.val j.isLt).2

/-! The unimplemented guards remain visible at composition. In particular this
is not a semantic success bit supplied as a circuit input. Each field predicate
below still needs its own proved rows before whole-K8 completion. -/
def Other (tl : HTailF2) (F : Fork) (g : Forest.Heard) (jo nbW : Nat)
    (W : List Want) : Prop :=
  ((F.trees.getD tl.ix.ZZ {}).rows.size == 2*nbW+2 && tl.forestHeld g &&
    [0,1].all (tl.callHeld g nbW)) = true ∧
  tl.piecesTile F W = true ∧
  W.all (tl.pieceWeightsHeld F g (t2fKappaByText F.theta jo)) = true ∧
  (let T := F.trees.getD tl.ix.ZZ {}
   (T.rows.getD (2*nbW) {}).coef.size == tl.tau &&
   (T.rows.getD (2*nbW+1) {}).coef.size == tl.tau &&
   (T.rows.getD (2*nbW+1) {}).L.size == 2*tl.mz &&
   tl.gamX.size == tl.NM && tl.gamV.size == tl.NM &&
   (List.range tl.NM).all (tl.tieShapeHeld F) &&
   tl.shp.foldl (fun n s => n+s.m) 0 == tl.mz && tl.planesShapeHeld F g) = true ∧
  (let L5 := ((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW+1) {}).L
   (List.range tl.NM).all (tl.tieWeightsHeld F L5) && tl.planesWeightsHeld F g jo) = true ∧
  tl.readShapeHeld (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L) = true ∧
  tl.readWeightsHeld F (((F.trees.getD tl.ix.ZZ {}).rows.getD (2*nbW) {}).L) = true

/-- Exact separation of the two proved guard circuits from the remaining
second-test obligations. No remaining guard is claimed to be checked here. -/
theorem rk_iff_components (tl : HTailF2) (F : Fork) (g : Forest.Heard)
    (jo nbW : Nat) (W : List Want)
    (hg : tl.heard = some g) (hj : tl.joinObj9 = some jo)
    (hw : tl.wants = some (nbW,W))
    (cp : PointsCanon tl g) (cc : PowersCanon tl F nbW) :
    rkSelfTestP tl F = .ok () ↔ Other tl F g jo nbW W ∧
      PointsSpec (pointsInput tl g) ∧ PowersSpec (powersInput tl F nbW) := by
  rw [points_iff tl g cp, powers_iff tl F nbW cc]
  unfold rkSelfTestP Other
  simp only [hg, hj, hw, bind, Except.bind, pure, Except.pure]
  have lastGuard (b : Bool) (e : String) :
      (if b then (.ok () : Except String Unit) else throw e) = .ok () ↔ b = true := by
    cases b <;> simp
  simp only [Self.guard_next_iff, Bool.and_eq_true, lastGuard]
  tauto

end FlashVerify.Lane.Lookup.K8Claims.Second
