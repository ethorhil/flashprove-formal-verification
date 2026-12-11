import FlashVerify.Tables.TokenRead
import FlashVerify.Tables.DenseClaim
import OnBytes.Model.Look
import FlashVerify.Tables.TableAtTie

/-!
# The lookup's table values at one K3 place

`Forest.pad` (`OnBytes/Model/Look.lean:369`) reads each call's table as a multilinear polynomial at
the row point, `tT[q] = tableAt calls[q] (zb0.extract (kT − k) kT)` (Look.lean:414), and joins them
at the call coordinates: `joinedTableAt h theta tT zc = Σ_{c < 2^cK} eqTab(zc)[c] ·
(tT[c'] + c'·theta)` with c' = min c (NC − 1) (Look.lean:297).

* `RangeAt k`: a range table (`tau = none`), Σ_i 2^(k−1−i)·u_i, linear: 3 cells (`DotConst`).
  `rangeAt_of_spec`: the output reads as `Forest.tableAt c u`.
* `JoinAt NC cK`: `EqTable cK` on zc, 2^cK products, one sum. `joinAt_of_spec`: the output reads as
  `Forest.joinedTableAt`.
* `PlaceAt`: one shared `EqTable kT` on the row point, a `DotConst` per explicit table, the range
  closed form per range table, then `JoinAt`. `placeAt_of_spec`: the output reads as
  `joinedTableAt` of FlashProve's `tT`.
-/

namespace FlashVerify.Tables.Join
open FlashVerify.E3

/-! ## Range tables -/

/-- The words of a range table's closed form: coordinate i has weight 2^(k−1−i). -/
def rangeW (k : ℕ) : Fin k → F P := fun i => ((2 ^ (k - 1 - i.val) : ℕ) : F P)

/-- **A range table at a point** (FlashProve's `tableAt` with `tau = none`): Σ_i 2^(k−1−i) u_i,
3 cells. -/
def RangeAt (k : ℕ) : FormalCircuit (F P) (ProvableVector Ext k) Ext := DotConst k (rangeW k)

theorem readE_foldl_range (k : ℕ) (u : Array OnBytes.E) : ∀ (L : List ℕ) (s : OnBytes.E),
    OnBytes.Slice.readE (L.foldl (fun s i =>
      OnBytes.addE s (OnBytes.scaleE (2 ^ (k - 1 - i)).toUInt64 (u.getD i OnBytes.zeroE))) s) =
      OnBytes.Slice.readE s + (L.map fun i => OnBytes.Slice.toF (2 ^ (k - 1 - i)).toUInt64 •
        OnBytes.Slice.readV u i).sum
  | [], s => by simp
  | i :: L, s => by
    rw [List.foldl_cons, readE_foldl_range k u L, OnBytes.Slice.readE_add, OnBytes.Slice.readE_scale,
      List.map_cons, List.sum_cons, add_assoc]
    rfl

theorem toF_pow (m : ℕ) (hm : m < 64) :
    OnBytes.Slice.toF (2 ^ m : ℕ).toUInt64 = ((2 ^ m : ℕ) : Cb.Gl.F) := by
  unfold OnBytes.Slice.toF
  congr 1
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by norm_num) hm

/-- **The range gadget computes `Forest.tableAt`** for a call without a stored table, k ≤ 64. -/
theorem rangeAt_of_spec (k : ℕ) (hk : k ≤ 64) (c : OnBytes.Model.Call) (hτ : c.tau = none)
    (hck : c.k = k) (u : Array OnBytes.E) (v : Vector (Ext (F P)) k)
    (hv : ∀ j (hj : j < k), toE v[j] = OnBytes.Slice.readL u.toList j) (o : Ext (F P))
    (h : (RangeAt k).Spec v o) :
    toE o = OnBytes.Slice.readE (OnBytes.Model.Forest.tableAt c u) := by
  unfold OnBytes.Model.Forest.tableAt
  rw [hτ, hck]
  dsimp only
  rw [readE_foldl_range, OnBytes.Slice.readE_zero, zero_add]
  refine h.trans ?_
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp, rangeW]
  have e : toE v[t] = OnBytes.Slice.readL u.toList t.val := hv t.val t.isLt
  rw [toF_pow _ (by omega), e, OnBytes.Slice.readV_eq_readL]

/-! ## The joined table -/

structure JIn (cK NC : ℕ) (F : Type) where
  zc : Vector (Ext F) cK
  theta : Ext F
  tT : Vector (Ext F) NC
deriving ProvableStruct

/-- c · x for a constant c, coordinate-wise. -/
def scaleC (c : ℕ) (x : Var Ext (F P)) : Var Ext (F P) :=
  ⟨Expression.const ((c : ℕ) : F P) * x.c0, Expression.const ((c : ℕ) : F P) * x.c1,
   Expression.const ((c : ℕ) : F P) * x.c2⟩

/-- The call whose table row number c reads: c itself, or the last call. -/
def cPrime (NC c : ℕ) : ℕ := min c (NC - 1)

theorem cPrime_lt (NC c : ℕ) [NeZero NC] : cPrime NC c < NC := by
  have := NeZero.pos NC; unfold cPrime; omega

def joinPairs (cK NC : ℕ) [NeZero NC] (EC : Vector (Var Ext (F P)) (2 ^ cK))
    (i : Var (JIn cK NC) (F P)) : Vector (Var Pair (F P)) (2 ^ cK) :=
  Vector.ofFn fun c => ⟨EC[c], addV (i.tT[cPrime NC c.val]'(cPrime_lt NC c.val))
    (scaleC (cPrime NC c.val) i.theta)⟩

def onesW (n : ℕ) : Fin n → F P := fun _ => 1

def joinMain (cK NC : ℕ) [NeZero NC] (i : Var (JIn cK NC) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let EC ← EqTable cK i.zc.reverse
  let M ← Circuit.map (joinPairs cK NC EC i) fun p => E3.Mul p
  DotConst (2 ^ cK) (onesW (2 ^ cK)) M

instance joinElaborated (cK NC : ℕ) [NeZero NC] :
    ElaboratedCircuit (F P) (JIn cK NC) Ext (joinMain cK NC) := by
  elaborate_circuit

def joinSpec (cK NC : ℕ) [NeZero NC] (i : JIn cK NC (F P)) (o : Ext (F P)) : Prop :=
  toE o = ((List.finRange (2 ^ cK)).map fun c =>
    OnBytes.Slice.eqW cK (revPt cK i.zc) c.val *
      (toE (i.tT[cPrime NC c.val]'(cPrime_lt NC c.val)) +
        ((cPrime NC c.val : ℕ) : Cb.Gl.F) • toE i.theta)).sum

theorem toE_scaleC (env : Environment (F P)) (c : ℕ) (x : Var Ext (F P)) :
    toE (ProvableStruct.eval env (scaleC c x)) = ((c : ℕ) : Cb.Gl.F) • toE (ProvableStruct.eval env x) := by
  apply Code.Cubic.ext <;> simp [toE, scaleC, circuit_norm, explicit_provable_type]

theorem toE_addV (env : Environment (F P)) (a b : Var Ext (F P)) :
    toE (ProvableStruct.eval env (addV a b)) =
      toE (ProvableStruct.eval env a) + toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [toE, addV, circuit_norm, explicit_provable_type]

theorem join_soundness (cK NC : ℕ) [NeZero NC] :
    Soundness (F P) (joinMain cK NC) (fun _ => True) (joinSpec cK NC) := by
  circuit_proof_start [joinMain, E3.Mul, mulSpec, DotConst, dotSpec]
  obtain ⟨hz, hth, htT⟩ := h_input
  obtain ⟨hT, hM, hD⟩ := h_holds
  have hrev : eval env (Vector.reverse input_var_zc) = input_zc.reverse := by
    rw [← hz, eval_vector, eval_vector]
    ext i hi
    simp
  have hTs := eqTable_spec cK (hT (eqTable_assumptions cK _))
  rw [hrev] at hTs
  have hth' : toE (ProvableStruct.eval env
      (⟨input_var_theta_c0, input_var_theta_c1, input_var_theta_c2⟩ : Var Ext (F P))) =
      toE ⟨input_theta_c0, input_theta_c1, input_theta_c2⟩ := by
    obtain ⟨h0, h1, h2⟩ := hth
    simp [circuit_norm, explicit_provable_type, h0, h1, h2]
  refine ⟨?_, Or.inr (eqTable_assumptions cK _)⟩
  unfold joinSpec
  refine hD.trans ?_
  congr 1
  apply List.map_congr_left
  intro c _
  rw [onesW, one_smul]
  have hm := hM c
  simp only [joinPairs, Vector.getElem_ofFn, DenseC.eval_pair_a, DenseC.eval_pair_b, Fin.getElem_fin] at hm
  rw [toE_addV, toE_scaleC, hth', ← ProvableStruct.eval_eq_eval,
    getElem_eval_vector _ _ _ c.isLt, hTs c.val c.isLt,
    ← ProvableStruct.eval_eq_eval, getElem_eval_vector _ _ _ (cPrime_lt NC c.val), htT] at hm
  refine Eq.trans ?_ hm
  rw [← getElem_eval_vector _ _ _ c.isLt, Vector.getElem_mapIdx]
  simp [circuit_norm, explicit_provable_type]

theorem join_completeness (cK NC : ℕ) [NeZero NC] :
    Completeness (F P) (joinMain cK NC) (fun _ => True) := by
  circuit_proof_start [joinMain, E3.Mul, DotConst]
  exact eqTable_assumptions cK _

/-- **The joined table at the call coordinates** zc: Σ_c eqTab(zc)[c] · (tT[c'] + c'·theta), with the
call values tT given. 3·2^cK + 3·2^cK + 3 cells. -/
def JoinAt (cK NC : ℕ) [NeZero NC] : FormalCircuit (F P) (JIn cK NC) Ext where
  main := joinMain cK NC
  Spec := joinSpec cK NC
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [joinMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP cK).2.2.2]
  soundness := join_soundness cK NC
  completeness := join_completeness cK NC

/-- The circuit's point, reversed, read as FlashProve's point reversed. -/
theorem revPt_eq (k : ℕ) (v : Vector (Ext (F P)) k) (u : Array OnBytes.E) (hu : u.size = k)
    (hv : ∀ j (hj : j < k), toE v[j] = OnBytes.Slice.readL u.toList j) (j : ℕ) (hj : j < k) :
    revPt k v j = OnBytes.Slice.readL u.toList.reverse j := by
  unfold revPt
  rw [List.getD_eq_getElem _ _ (by simp; omega), Vector.getElem_toList, Vector.getElem_reverse,
    hv _ (by omega)]
  unfold OnBytes.Slice.readL
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_reverse]
  congr 2
  simp; omega

theorem toF_nat (n : ℕ) (hn : n < 2 ^ 64) : OnBytes.Slice.toF n.toUInt64 = ((n : ℕ) : Cb.Gl.F) := by
  unfold OnBytes.Slice.toF
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem readE_foldl_join (NC : ℕ) (theta : OnBytes.E) (tT ec : Array OnBytes.E) :
    ∀ (L : List ℕ) (s : OnBytes.E),
    OnBytes.Slice.readE (L.foldl (fun s c =>
      OnBytes.addE s (OnBytes.mulE (ec.getD c OnBytes.zeroE)
        (OnBytes.addE (tT.getD (min c (NC - 1)) OnBytes.zeroE)
          (OnBytes.scaleE (min c (NC - 1)).toUInt64 theta)))) s) =
      OnBytes.Slice.readE s + (L.map fun c => OnBytes.Slice.readV ec c *
        (OnBytes.Slice.readV tT (min c (NC - 1)) +
          OnBytes.Slice.toF (min c (NC - 1)).toUInt64 • OnBytes.Slice.readE theta)).sum
  | [], s => by simp
  | c :: L, s => by
    rw [List.foldl_cons, readE_foldl_join NC theta tT ec L, OnBytes.Slice.readE_add,
      OnBytes.Slice.readE_mul, OnBytes.Slice.readE_add, OnBytes.Slice.readE_scale, List.map_cons,
      List.sum_cons, add_assoc]
    rfl

/-- **The circuit computes `Forest.joinedTableAt`.** -/
theorem joinAt_of_spec (cK NC : ℕ) [NeZero NC] (hNC : NC < 2 ^ 64) (h : OnBytes.Model.Forest.Shape)
    (hcK : h.cK = cK) (hN : h.NC = NC) (i : JIn cK NC (F P)) (o : Ext (F P))
    (hs : (JoinAt cK NC).Spec i o) (zc : Array OnBytes.E) (hzs : zc.size = cK)
    (hz : ∀ j (hj : j < cK), toE i.zc[j] = OnBytes.Slice.readL zc.toList j)
    (tT : Array OnBytes.E) (htT : ∀ q (hq : q < NC), toE i.tT[q] = OnBytes.Slice.readV tT q)
    (theta : OnBytes.E) (hth : toE i.theta = OnBytes.Slice.readE theta) :
    toE o = OnBytes.Slice.readE (OnBytes.Model.Forest.joinedTableAt h theta tT zc) := by
  unfold OnBytes.Model.Forest.joinedTableAt
  dsimp only
  rw [readE_foldl_join, OnBytes.Slice.readE_zero, zero_add, hcK, hN]
  refine hs.trans ?_
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp]
  have hc' := cPrime_lt NC c.val
  rw [TokenRead.readV_eqTab zc c.val (by rw [hzs]; exact c.isLt), hzs,
    eqW_congr cK _ _ (revPt_eq cK i.zc zc hzs hz), htT _ hc', hth,
    toF_nat _ (by unfold cPrime at hc'; omega)]
  rfl

/-! ## One K3 place: the shared equality table, the calls' values, the join -/

/-- Copy an element of E into three cells. -/
def copyMain (x : Var Ext (F P)) : Circuit (F P) (Var Ext (F P)) := witnessEq x

instance copyElaborated : ElaboratedCircuit (F P) Ext Ext copyMain := by elaborate_circuit

def Copy : FormalCircuit (F P) Ext Ext where
  main := copyMain
  Spec x o := toE o = toE x
  soundness := by
    circuit_proof_start [copyMain, witnessEq]
    obtain ⟨h0, h1, h2⟩ := h_holds
    apply Code.Cubic.ext
    · exact h0
    · exact h1
    · exact h2
  completeness := by
    circuit_proof_start [copyMain, witnessEq]
    simp_all

/-- A call of the place: an explicit table of 2^kT words, or a range table of k ≤ kT bits. -/
inductive CallDesc (kT : ℕ) where
  | tab (w : Fin (2 ^ kT) → F P)
  | range (k : ℕ) (hk : k ≤ kT)

/-- The last k coordinates of the row point (`zb0.extract (kT − k) kT`). -/
def lastK {kT : ℕ} (k : ℕ) (hk : k ≤ kT) (u : Vector (Var Ext (F P)) kT) : Vector (Var Ext (F P)) k :=
  Vector.ofFn fun j => u[kT - k + j.val]'(by omega)

/-- A call's table value as an expression: the dot with the shared table, or the range closed form. -/
def valExpr {kT : ℕ} (T : Vector (Var Ext (F P)) (2 ^ kT)) (u : Vector (Var Ext (F P)) kT) :
    CallDesc kT → Var Ext (F P)
  | .tab w => dotExpr (2 ^ kT) w T
  | .range k hk => dotExpr k (rangeW k) (lastK k hk u)

structure PIn (kT cK : ℕ) (F : Type) where
  u : Vector (Ext F) kT
  zc : Vector (Ext F) cK
  theta : Ext F
deriving ProvableStruct

def placeMain (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT)
    (i : Var (PIn kT cK) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let T ← EqTable kT i.u.reverse
  let vals ← Circuit.map (Vector.ofFn fun q => valExpr T i.u (desc q)) Copy
  JoinAt cK NC ⟨i.zc, i.theta, vals⟩

instance placeElaborated (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) :
    ElaboratedCircuit (F P) (PIn kT cK) Ext (placeMain kT cK NC desc) := by
  elaborate_circuit

/-- A call's table value, read in E: `tableVal` for an explicit table, the range closed form. -/
noncomputable def callVal {kT : ℕ} (u : Vector (Ext (F P)) kT) : CallDesc kT → Cb.Gl.E
  | .tab w => tableVal kT w u
  | .range k hk => ((List.finRange k).map fun j =>
      (rangeW k j : Cb.Gl.F) • toE (u[kT - k + j.val]'(by omega))).sum

def placeSpec (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) (i : PIn kT cK (F P))
    (o : Ext (F P)) : Prop :=
  toE o = ((List.finRange (2 ^ cK)).map fun c =>
    OnBytes.Slice.eqW cK (revPt cK i.zc) c.val *
      (callVal i.u (desc ⟨cPrime NC c.val, cPrime_lt NC c.val⟩) +
        ((cPrime NC c.val : ℕ) : Cb.Gl.F) • toE i.theta)).sum

theorem toE_dotExpr (env : Environment (F P)) (n : ℕ) (w : Fin n → F P)
    (e : Vector (Var Ext (F P)) n) :
    toE (ProvableStruct.eval env (dotExpr n w e)) =
      ((List.finRange n).map fun t => (w t : Cb.Gl.F) • toE (ProvableStruct.eval env e[t.val])).sum := by
  apply Code.Cubic.ext
  · simp only [toE, sum_c0, Code.Cubic.smul_c0]
    simp only [dotExpr, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm]
  · simp only [toE, sum_c1, Code.Cubic.smul_c1]
    simp only [dotExpr, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm]
  · simp only [toE, sum_c2, Code.Cubic.smul_c2]
    simp only [dotExpr, circuit_norm, explicit_provable_type, eval_exprSum, List.map_map]
    congr 1; apply List.map_congr_left; intro t _
    simp [circuit_norm]

theorem val_eval {kT : ℕ} (env : Environment (F P)) (T : Vector (Var Ext (F P)) (2 ^ kT))
    (u : Var (ProvableVector Ext kT) (F P)) (uv : Vector (Ext (F P)) kT) (hu : eval env u = uv)
    (hT : ∀ t (ht : t < 2 ^ kT), toE (ProvableStruct.eval env T[t]) =
      OnBytes.Slice.eqW kT (revPt kT uv) t) (d : CallDesc kT) :
    toE (ProvableStruct.eval env (valExpr T u d)) = callVal uv d := by
  cases d with
  | tab w =>
    rw [valExpr, toE_dotExpr, callVal, tableVal]
    congr 1; apply List.map_congr_left; intro t _
    rw [hT t.val t.isLt]
  | range k hk =>
    rw [valExpr, toE_dotExpr, callVal]
    congr 1; apply List.map_congr_left; intro j _
    rw [lastK, Vector.getElem_ofFn, ← hu, ← ProvableStruct.eval_eq_eval,
      getElem_eval_vector _ _ _ (by omega)]

theorem place_soundness (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) :
    Soundness (F P) (placeMain kT cK NC desc) (fun _ => True) (placeSpec kT cK NC desc) := by
  circuit_proof_start [placeMain, Copy, JoinAt, joinSpec]
  obtain ⟨hu, hz, hth⟩ := h_input
  obtain ⟨hT, hV, hJ⟩ := h_holds
  have hrev : eval env (Vector.reverse input_var_u) = input_u.reverse := by
    rw [← hu, eval_vector, eval_vector]
    ext i hi
    simp
  have hTs := eqTable_spec kT (hT (eqTable_assumptions kT _))
  rw [hrev] at hTs
  have hTe : ∀ t (ht : t < 2 ^ kT), toE (ProvableStruct.eval env
      ((EqTable kT).output input_var_u.reverse i₀)[t]) = OnBytes.Slice.eqW kT (revPt kT input_u) t := by
    intro t ht
    rw [← ProvableStruct.eval_eq_eval, getElem_eval_vector _ _ _ ht, hTs t ht]
    rfl
  refine ⟨?_, Or.inr (eqTable_assumptions kT _)⟩
  unfold placeSpec
  refine hJ.trans ?_
  congr 1
  apply List.map_congr_left
  intro c _
  have hc' := cPrime_lt NC c.val
  congr 2
  rw [← getElem_eval_vector _ _ _ hc', Vector.getElem_mapIdx]
  have hv := hV ⟨cPrime NC c.val, hc'⟩
  rw [val_eval env _ _ input_u hu hTe] at hv
  refine Eq.trans ?_ hv
  simp [circuit_norm, explicit_provable_type]

theorem place_completeness (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) :
    Completeness (F P) (placeMain kT cK NC desc) (fun _ => True) := by
  circuit_proof_start [placeMain, Copy, JoinAt]
  exact eqTable_assumptions kT _

/-- **One K3 place**: the shared `EqTable kT` on the row point u, each call's table value (a dot with
constant words for an explicit table, the closed form on the last k coordinates for a range table),
then `JoinAt`. 3·2^kT + 3·NC + 6·2^cK + 3 cells plus `EqTable cK`. -/
def PlaceAt (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT) :
    FormalCircuit (F P) (PIn kT cK) Ext where
  main := placeMain kT cK NC desc
  Spec := placeSpec kT cK NC desc
  requirementsChannelsLawful := by
    preserve_tactic_target
    try dsimp only [placeMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
    all_goals simp [(eqTableP kT).2.2.2, (eqTableP cK).2.2.2, JoinAt, Copy, joinMain]
  soundness := place_soundness kT cK NC desc
  completeness := place_completeness kT cK NC desc

/-! ## Against FlashProve's `Forest.pad` -/

theorem readL_extract (a : Array OnBytes.E) (s e j : ℕ) (hj : s + j < e) (he : e ≤ a.size) :
    OnBytes.Slice.readL (a.extract s e).toList j = OnBytes.Slice.readL a.toList (s + j) := by
  unfold OnBytes.Slice.readL
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    Array.getElem_toList, Array.getElem_toList, Array.getElem_extract]

/-- What a call of the place stands for. -/
def Matches {kT : ℕ} (c : OnBytes.Model.Call) : CallDesc kT → Prop
  | .tab w => ∃ rows, c.tau = some rows ∧ c.k = kT ∧ w = fun t => OnBytes.Slice.toF (rows.getD t.val 0)
  | .range k _ => c.tau = none ∧ c.k = k

/-- Three cells holding an element of E. -/
def ofEc (x : Cb.Gl.E) : Ext (F P) := ⟨x.c0, x.c1, x.c2⟩

theorem toE_ofEc (x : Cb.Gl.E) : toE (ofEc x) = x := by apply Code.Cubic.ext <;> rfl

/-- A call's value is FlashProve's `tableAt` at the call's point `zb0.extract (kT − k) kT`. -/
theorem callVal_eq {kT : ℕ} (hk64 : kT ≤ 64) (u : Vector (Ext (F P)) kT) (zb0 : Array OnBytes.E)
    (hzb : kT ≤ zb0.size) (hu : ∀ j (hj : j < kT), toE u[j] = OnBytes.Slice.readL zb0.toList j)
    (c : OnBytes.Model.Call) (d : CallDesc kT) (hm : Matches c d) :
    callVal u d = OnBytes.Slice.readE (OnBytes.Model.Forest.tableAt c (zb0.extract (kT - c.k) kT)) := by
  cases d with
  | tab w =>
    obtain ⟨rows, hτ, hck, rfl⟩ := hm
    rw [hck, Nat.sub_self, tableAt_eq_body c rows hτ]
    exact tableBody_of_spec kT rows _ (by simp; omega) u
      (fun j hj => by rw [hu j hj, readL_extract _ _ _ _ (by omega) hzb, Nat.zero_add])
      (ofEc (callVal u (.tab fun t => OnBytes.Slice.toF (rows.getD t.val 0)))) (toE_ofEc _)
  | range k hk =>
    obtain ⟨hτ, hck⟩ := hm
    rw [hck]
    rw [← toE_ofEc (callVal u (.range k hk))]
    refine rangeAt_of_spec k (by omega) c hτ hck _ (Vector.ofFn fun j : Fin k => u[kT - k + j.val])
      (fun j hj => ?_) (ofEc (callVal u (.range k hk))) ?_
    · rw [Vector.getElem_ofFn, hu _ (by omega), readL_extract _ _ _ _ (by omega) hzb]
    · show dotSpec k (rangeW k) _ _
      unfold dotSpec
      rw [toE_ofEc, callVal]
      congr 1; apply List.map_congr_left; intro j _
      simp only [Fin.getElem_fin, Vector.getElem_ofFn]

/-- **The place circuit computes the lookup's joined table value** (`Forest.pad`, Look.lean:414–415):
`joinedTableAt h theta tT zc` with `tT[q] = tableAt calls[q] (zb0.extract (kT − k) kT)`, when each
call matches its description (an explicit table of 2^kT rows with these words, or a range table of
k bits) and the circuit's points read as FlashProve's. -/
theorem placeAt_of_spec (kT cK NC : ℕ) [NeZero NC] (desc : Fin NC → CallDesc kT)
    (hNC : NC < 2 ^ 64) (hk64 : kT ≤ 64) (h : OnBytes.Model.Forest.Shape) (hcK : h.cK = cK)
    (hN : h.NC = NC) (hkT : h.kT = kT) (hcs : h.calls.size = NC)
    (hdesc : ∀ q : Fin NC, Matches (h.calls[q.val]'(by rw [hcs]; exact q.isLt)) (desc q))
    (i : PIn kT cK (F P)) (o : Ext (F P)) (hs : (PlaceAt kT cK NC desc).Spec i o)
    (zb0 : Array OnBytes.E) (hzb : kT ≤ zb0.size)
    (hu : ∀ j (hj : j < kT), toE i.u[j] = OnBytes.Slice.readL zb0.toList j)
    (zc : Array OnBytes.E) (hzs : zc.size = cK)
    (hz : ∀ j (hj : j < cK), toE i.zc[j] = OnBytes.Slice.readL zc.toList j)
    (theta : OnBytes.E) (hth : toE i.theta = OnBytes.Slice.readE theta) :
    toE o = OnBytes.Slice.readE (OnBytes.Model.Forest.joinedTableAt h theta
      (h.calls.map fun k => OnBytes.Model.Forest.tableAt k (zb0.extract (h.kT - k.k) h.kT)) zc) := by
  let vals : Vector (Ext (F P)) NC := Vector.ofFn fun q => ofEc (callVal i.u (desc q))
  have hvals : ∀ q (hq : q < NC), toE vals[q] = callVal i.u (desc ⟨q, hq⟩) := by
    intro q hq; simp [vals, toE_ofEc]
  refine joinAt_of_spec cK NC hNC h hcK hN ⟨i.zc, i.theta, vals⟩ o ?_ zc hzs hz _ ?_ theta hth
  · show toE o = _
    refine hs.trans ?_
    congr 1; apply List.map_congr_left; intro c _
    show _ = _ * (toE (vals[cPrime NC c.val]'(cPrime_lt NC c.val)) + _)
    rw [hvals _ (cPrime_lt NC c.val)]
  · intro q hq
    show toE vals[q] = _
    rw [hvals q hq, OnBytes.Slice.readV, Array.getD_eq_getD_getElem?, Array.getElem?_map,
      Array.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some, hkT]
    exact callVal_eq hk64 i.u zb0 hzb hu _ _ (hdesc ⟨q, hq⟩)

end FlashVerify.Tables.Join
