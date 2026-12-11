import FlashVerify.Lane.Prox.K12DeltaWire

/-!
The dense-slice part of a deferred fold. Geometry is public metadata; slice
coefficients and fold challenges are the same native cells as the Delta source.
Every interpolation uses the proved degree-two E3 gadget. No proposed folded
slice or arithmetic verdict is supplied by the prover.
-/
namespace FlashVerify.Lane.Prox.K12SliceFold

open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open OnBytes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Input (v g : Nat) (F : Type) where
  values : Vector (Ext F) v
  gamma : Vector (Ext F) g
deriving ProvableStruct

def zero {F : Type} [Zero F] : Ext F := ⟨0, 0, 0⟩

def value {v g : Nat} (ds : List Nat) (bit low kept : Nat) (x : Input v g (F P)) : Cb.Gl.E :=
  foldedVal (fun i => toE (x.values.toList.getD i zero)) g
    (fun d => toE (x.gamma.toList.getD d zero)) ds bit low kept

theorem zero_value : toE (zero : Ext (F P)) = 0 := rfl

theorem element_value (x : Ext (F P)) :
    OnBytes.Model.Reading.gl.val (element x) = toE x := element_read x

theorem getD_eval {n : Nat} (env : Environment (F P))
    (xs : Vector (Ext (Expression (F P))) n) (j : Nat) :
    ProvableStruct.eval env (xs.toList.getD j zero) =
      (eval env xs).toList.getD j zero := by
  by_cases hj : j < n
  · simp [List.getD_eq_getElem?_getD, hj, circuit_norm,
      ProvableStruct.eval_eq_eval, eval_vector]
  · have hj' : xs.toList[j]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    have hj'' : (eval env xs).toList[j]? = none :=
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)
    simp [List.getD_eq_getElem?_getD, hj', hj'', zero, circuit_norm]

def leafMain (v g low : Nat) (x : Var (Input v g) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  pure (x.values.toList.getD low zero)

instance leafElaborated (v g low : Nat) :
    ElaboratedCircuit (F P) (Input v g) Ext (leafMain v g low) := by
  elaborate_circuit

def leaf (v g low : Nat) : FormalCircuit (F P) (Input v g) Ext where
  main := leafMain v g low
  Spec x o := toE o = toE (x.values.toList.getD low zero)
  soundness := by
    circuit_proof_start [leafMain]
    have he := getD_eval env input_var_values low
    rw [h_input.1] at he
    simpa only [circuit_norm] using congrArg toE he
  completeness := by
    circuit_proof_start [leafMain]

def nodeMain {v g : Nat} (a b : FormalCircuit (F P) (Input v g) Ext) (d : Nat)
    (x : Var (Input v g) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let lo ← a x
  let hi ← b x
  E3.FoldPair ⟨lo, hi, x.gamma.toList.getD d zero⟩

instance nodeElaborated {v g : Nat} (a b : FormalCircuit (F P) (Input v g) Ext) (d : Nat) :
    ElaboratedCircuit (F P) (Input v g) Ext (nodeMain a b d) := by
  elaborate_circuit

/-- One fold of a dense bit. Its two children use the same source and gamma
cells; they cannot carry independently witnessed coefficients. -/
def node {v g : Nat} (a b : FormalCircuit (F P) (Input v g) Ext)
    (av bv : Input v g (F P) → Cb.Gl.E)
    (ha : ∀ x o, a.Spec x o → toE o = av x)
    (hb : ∀ x o, b.Spec x o → toE o = bv x)
    (hA : ∀ x, a.Assumptions x) (hB : ∀ x, b.Assumptions x)
    (hAN : a.channelsWithRequirements = []) (hBN : b.channelsWithRequirements = []) (d : Nat) :
    FormalCircuit (F P) (Input v g) Ext where
  main := nodeMain a b d
  requirementsChannelsLawful := by simp only [circuit_norm, nodeMain, hAN, hBN]; simp [E3.FoldPair]
  Spec x o := toE o = (1 - toE (x.gamma.toList.getD d zero)) * av x +
    toE (x.gamma.toList.getD d zero) * bv x
  soundness := by
    circuit_proof_start [nodeMain, E3.FoldPair, foldSpec]
    obtain ⟨hal, hbh, hout⟩ := h_holds
    refine ⟨?_, Or.inr (hA _), Or.inr (hB _)⟩
    have he := getD_eval env input_var_gamma d
    rw [h_input.2] at he
    have hg : ProvableStruct.eval env (input_var_gamma.toList.getD d zero) =
        input_gamma.toList.getD d zero := by simpa only [circuit_norm] using he
    rw [hg] at hout
    calc
      _ = _ := hout
      _ = _ := by rw [ha _ _ (hal (hA _)), hb _ _ (hbh (hB _))]; ring
  completeness := by
    circuit_proof_start [nodeMain, E3.FoldPair]
    exact ⟨hA _, hB _⟩

structure Computed (v g : Nat) (f : Input v g (F P) → Cb.Gl.E) where
  circuit : FormalCircuit (F P) (Input v g) Ext
  correct : ∀ x o, circuit.Spec x o → toE o = f x
  assume : ∀ x, circuit.Assumptions x
  closed : circuit.channelsWithRequirements = []

/-- Fold only dense variables below `g`. Kept variables select a source branch
by their public output-coordinate bits. This recursion follows `foldedVal`, not
the exponentially larger full tensor table. -/
def build (v g : Nat) : (ds : List Nat) → (bit low kept : Nat) →
    Computed v g (value ds bit low kept)
  | [], _, low, _ => ⟨leaf v g low, fun _ _ h => h, fun _ => trivial, rfl⟩
  | d :: ds, bit, low, kept =>
    if hd : d < g then by
      let a := build v g ds (bit + 1) low kept
      let b := build v g ds (bit + 1) (low + 2 ^ bit) kept
      refine ⟨node a.circuit b.circuit _ _ a.correct b.correct a.assume b.assume
        a.closed b.closed d, ?_, fun _ => trivial, rfl⟩
      intro x o h
      simpa only [node, value, foldedVal, if_pos hd] using h
    else by
      let a := build v g ds (bit + 1) (low + kept % 2 * 2 ^ bit) (kept / 2)
      refine ⟨a.circuit, ?_, a.assume, a.closed⟩
      intro x o h
      simpa only [value, foldedVal, if_neg hd] using a.correct x o h

def circuit (v g : Nat) (ds : List Nat) (bit low kept : Nat) :
    FormalCircuit (F P) (Input v g) Ext := (build v g ds bit low kept).circuit

theorem sound (v g : Nat) (ds : List Nat) (bit low kept : Nat)
    (x : Input v g (F P)) (o : Ext (F P))
    (h : (circuit v g ds bit low kept).Spec x o) :
    toE o = value ds bit low kept x :=
  (build v g ds bit low kept).correct x o h

/-- The number of interpolation gadgets; retained dense bits cost no fold. -/
def calls (g : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => if d < g then 2 * calls g ds + 1 else calls g ds

theorem calls_eq (g : Nat) (ds : List Nat) :
    calls g ds + 1 = 2 ^ (ds.filter (· < g)).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hd : d < g
    · simp only [calls, if_pos hd, List.filter_cons,
        show decide (d < g) = true from decide_eq_true hd, if_true,
        List.length_cons, Nat.pow_succ]
      omega
    · simpa only [calls, if_neg hd, List.filter_cons,
        show decide (d < g) = false from decide_eq_false hd, if_false] using ih

theorem circuit_localLength (v g : Nat) (ds : List Nat) (bit low kept : Nat)
    (x : Var (Input v g) (F P)) :
    (circuit v g ds bit low kept x).localLength 0 = 3 * calls g ds := by
  induction ds generalizing bit low kept with
  | nil => simp [circuit, build, leaf, circuit_norm, calls]
  | cons d ds ih =>
    by_cases hd : d < g
    · simp only [circuit, build, dif_pos hd]
      simp only [node, circuit_norm]
      have ha := ih (bit + 1) low kept
      have hb := ih (bit + 1) (low + 2 ^ bit) kept
      simp only [circuit, circuit_norm] at ha hb
      letI := (build v g ds (bit + 1) low kept).circuit.elaborated
      letI := (build v g ds (bit + 1) (low + 2 ^ bit) kept).circuit.elaborated
      change ElaboratedCircuit.localLength
        (build v g ds (bit + 1) low kept).circuit.main x = _ at ha
      change ElaboratedCircuit.localLength
        (build v g ds (bit + 1) (low + 2 ^ bit) kept).circuit.main x = _ at hb
      rw [ha, hb]
      simp only [calls, if_pos hd]
      ring
    · simpa only [circuit, build, dif_neg hd, calls, if_neg hd] using
        ih (bit + 1) (low + kept % 2 * 2 ^ bit) (kept / 2)

/-- Direct link to upstream's folded slice, including noncontiguous dense
positions and nonzero offsets in the source values array. -/
theorem upstream (v g : Nat) (ds : List Nat) (x : Input v g (F P))
    (t : Tensor) (gs : List OnBytes.E)
    (hd : t.denseVars = ds) (hg : gs.length = g)
    (hvalues : ∀ j, t.sliceVal OnBytes.Model.Reading.gl j =
      toE (x.values.toList.getD j zero))
    (hgamma : ∀ d, OnBytes.Model.Reading.gl.val (gs.getD d zeroE) =
      toE (x.gamma.toList.getD d zero))
    (hne : t.denseVars.isEmpty = false) (j : Nat)
    (hj : j < 2 ^ (keptVars gs.length t.denseVars).length) (o : Ext (F P))
    (ho : (circuit v g ds 0 0 j).Spec x o) :
    toE o = OnBytes.Model.Reading.gl.val ((t.foldedSlice gs).getD j zeroE) := by
  rw [Tensor.foldedSlice_val OnBytes.Model.Reading.gl t gs hne j hj]
  rw [sound v g ds 0 0 j x o ho]
  unfold value
  rw [hd, hg]
  congr 1
  · exact funext (fun j => (hvalues j).symm)
  · exact funext (fun d => (hgamma d).symm)

open FlashVerify.Lane.Batch.FormRecipe
open K12Settle

structure TensorInput (f r v : Nat) (F : Type) where
  product : K12Settle.TensorInput f r F
  values : Vector (Ext F) v
deriving ProvableStruct

def oneMain (v g : Nat) (_ : Var (Input v g) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  pure ⟨1, 0, 0⟩

instance oneElaborated (v g : Nat) :
    ElaboratedCircuit (F P) (Input v g) Ext (oneMain v g) := by elaborate_circuit

def one (v g : Nat) : FormalCircuit (F P) (Input v g) Ext where
  main := oneMain v g
  Spec _ o := toE o = 1
  soundness := by circuit_proof_start [oneMain]; rfl
  completeness := by circuit_proof_start [oneMain]

def tailValue {v g : Nat} (ds : List Nat) (j : Nat) (x : Input v g (F P)) : Cb.Gl.E :=
  if ds.isEmpty then 1 else value ds 0 0 (denseIndex (keptVars g ds) 0 j) x

def tail (v g : Nat) (ds : List Nat) (j : Nat) : Computed v g (tailValue ds j) := by
  cases ds with
  | nil => exact ⟨one v g, fun _ _ h => h, fun _ => trivial, rfl⟩
  | cons d ds => exact build v g (d :: ds) 0 0 (denseIndex (keptVars g (d :: ds)) 0 j)

def sliceInput {f r v : Nat} {F : Type} (x : TensorInput f r v F) : Input v f F :=
  ⟨x.values, x.product.gamma⟩

def tensorValue {f r v : Nat} (ds : List Nat) (j : Nat)
    (x : TensorInput f r v (F P)) : Cb.Gl.E :=
  ((tensorRecipe x.product).fixLow (x.product.gamma.toList.map toE)
    (toE x.product.times)).val j *
  tailValue ds j (sliceInput x)

def tensorMain (f r v : Nat) (ds : List Nat) (j : Nat)
    (x : Var (TensorInput f r v) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let prod ← K12Settle.tensor f r j x.product
  let sl ← (tail v f ds j).circuit (sliceInput x)
  E3.Mul ⟨prod, sl⟩

instance tensorElaborated (f r v : Nat) (ds : List Nat) (j : Nat) :
    ElaboratedCircuit (F P) (TensorInput f r v) Ext (tensorMain f r v ds j) := by
  elaborate_circuit

def tensor (f r v : Nat) (ds : List Nat) (j : Nat) :
    FormalCircuit (F P) (TensorInput f r v) Ext where
  main := tensorMain f r v ds j
  channelsWithRequirements := (tail v f ds j).circuit.channelsWithRequirements
  Spec x o := toE o = tensorValue ds j x
  soundness := by
    circuit_proof_start [tensorMain, K12Settle.tensor, E3.Mul, mulSpec]
    obtain ⟨hp, ht, ho⟩ := h_holds
    have hs := (tail v f ds j).correct _ _ (ht ((tail v f ds j).assume _))
    refine ⟨?_, Or.inr ((tail v f ds j).assume _)⟩
    simp only [sliceInput, circuit_norm] at hs
    rw [h_input.2, h_input.1.2.2.1] at hs
    exact ho.trans (congrArg₂ (· * ·) hp hs)
  completeness := by
    circuit_proof_start [tensorMain, K12Settle.tensor, E3.Mul]
    exact (tail v f ds j).assume _

theorem lowWeights_fixK (ps : List (OnBytes.E × OnBytes.E)) (gs : List OnBytes.E) :
    wSum (lowWeights OnBytes.Model.Reading.gl ps gs) =
      fixK (ps.map (readP OnBytes.Model.Reading.gl)) (gs.map K12Settle.readE) := by
  induction gs generalizing ps with
  | nil => cases ps <;> rfl
  | cons g gs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [lowWeights, wSum, List.map_cons, fixK, readP]
      rw [ih]
      ring

theorem pairsVal_wVal (ps : List (OnBytes.E × OnBytes.E)) (j : Nat) :
    pairsVal OnBytes.Model.Reading.gl ps j =
      wVal (ps.map (readP OnBytes.Model.Reading.gl)) j := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    simp only [pairsVal, wVal, List.map_cons, readP, ih, beq_iff_eq]
    split <;> rfl

/-- The full tensor fold, including the written slice, refines upstream's fast
`Tensor.fixLow` by value. The only premises bind source cells and public shape;
none is an equality of an alleged folded result. -/
theorem tensor_upstream {f r v : Nat} (ds : List Nat) (j : Nat)
    (x : TensorInput f r v (F P)) (t : OnBytes.Tensor) (gs : List OnBytes.E)
    (hshape : gs.length ≤ t.vars) (horder : t.InOrder)
    (hd : t.denseVars = ds) (hg : gs.length = f)
    (hscalar : K12Settle.readE t.scalar = toE x.product.scalar)
    (hpairs : t.pairs.map (readP OnBytes.Model.Reading.gl) =
      pairsOf x.product.low ++ pairsOf x.product.high)
    (hgamma : gs.map K12Settle.readE = x.product.gamma.toList.map toE)
    (hvalues : ds ≠ [] → ∀ i, t.sliceVal OnBytes.Model.Reading.gl i =
      toE (x.values.toList.getD i zero))
    (o : Ext (F P)) (ho : (tensor f r v ds j).Spec x o) :
    toE o = K12Settle.readE ((t.fixLow gs).entry j) * toE x.product.times := by
  change OnBytes.Model.Reading.gl.val t.scalar = toE x.product.scalar at hscalar
  change toE o = OnBytes.Model.Reading.gl.val ((t.fixLow gs).entry j) * toE x.product.times
  rw [Tensor.fixLow_val OnBytes.Model.Reading.gl t gs hshape horder j,
    Tensor.sum_low OnBytes.Model.Reading.gl t gs hshape horder.1 horder.2 j,
    lowWeights_fixK, pairsVal_wVal, hscalar]
  have hdrop : (t.pairs.drop gs.length).map (readP OnBytes.Model.Reading.gl) =
      pairsOf x.product.high := by
    rw [List.map_drop, hpairs, hg]
    simp [pairsOf]
  have hxg : ∀ d, K12Settle.readE (gs.getD d zeroE) =
      toE (x.product.gamma.toList.getD d zero) := by
    intro d
    have hh := congrArg (fun a : List Cb.Gl.E => a.getD d 0) hgamma
    cases hs : gs[d]? <;> cases hx : x.product.gamma.toList[d]? <;>
      simpa [List.getD_eq_getElem?_getD, List.getElem?_map, hs, hx,
        K12Settle.readE, zero_value, OnBytes.Model.Reading.gl.zero] using hh
  change toE o = _
  rw [show toE o = tensorValue ds j x from ho]
  unfold tensorValue tailValue value sliceInput
  rw [hdrop, hd, hg, hpairs, hgamma]
  have hgv : (fun d => K12Settle.readE (gs.getD d zeroE)) =
      fun d => toE (x.product.gamma.toList.getD d zero) := funext hxg
  change (fun d => OnBytes.Model.Reading.gl.val (gs.getD d zeroE)) = _ at hgv
  rw [hgv]
  have htail : (if ds.isEmpty then 1 else
      foldedVal (fun i => toE (x.values.toList.getD i zero)) f
        (fun d => toE (x.product.gamma.toList.getD d zero)) ds 0 0
        (denseIndex (keptVars f ds) 0 j)) =
      foldedVal (t.sliceVal OnBytes.Model.Reading.gl) f
        (fun d => toE (x.product.gamma.toList.getD d zero)) ds 0 0
        (denseIndex (keptVars f ds) 0 j) := by
    cases ds with
    | nil => simp [foldedVal, Tensor.sliceVal, hd]
    | cons d ds =>
      rw [show t.sliceVal OnBytes.Model.Reading.gl =
        (fun i => toE (x.values.toList.getD i zero)) from
          funext (hvalues (List.cons_ne_nil _ _))]
      rfl
  rw [htail]
  have hl : (pairsOf x.product.low).length = f := by simp [pairsOf]
  have hdl : (pairsOf x.product.low).drop f = [] := List.drop_eq_nil_of_le (by omega)
  simp only [RT.fixLow, RT.val, tensorRecipe, Vector.length_toList,
    List.length_map, List.drop_append, hl, hdl, Nat.sub_self, List.drop_zero, List.nil_append]
  ring

/-- Pure wiring from the reader's native tensor source. The low/high pairs,
scalar and slice are taken directly from the authenticated coefficient cells. -/
def fromSource {f r v : Nat} {F : Type}
    (x : K12DeltaWire.TensorData (f + r) v F)
    (gamma : Vector (Ext F) f) (times : Ext F) : TensorInput f r v F :=
  ⟨⟨x.scalar, times, gamma,
    Vector.ofFn (fun j => x.pairs[j.val]'(by omega)),
    Vector.ofFn (fun j => x.pairs[f + j.val]'(by omega))⟩, x.slice⟩

theorem fromSource_pairs {f r v : Nat}
    (x : K12DeltaWire.TensorData (f + r) v (F P))
    (gamma : Vector (Ext (F P)) f) (times : Ext (F P)) :
    pairsOf (fromSource x gamma times).product.low ++
      pairsOf (fromSource x gamma times).product.high =
      x.pairs.toList.map (fun a => (toE a.a, toE a.b)) := by
  apply List.ext_getElem
  · simp [pairsOf]
  · intro j hj hj'
    by_cases h : j < f
    · simp [pairsOf, fromSource, h]
    · simp [pairsOf, fromSource, List.getElem_append, h,
        Nat.add_sub_of_le (by omega : f ≤ j)]

theorem fromSource_eval {f r v : Nat} (env : Environment (F P))
    (x : K12DeltaWire.TensorData (f + r) v (Expression (F P)))
    (gamma : Vector (Ext (Expression (F P))) f) (times : Ext (Expression (F P))) :
    ProvableStruct.eval env (fromSource x gamma times) =
      fromSource (ProvableStruct.eval env x) (eval env gamma) (ProvableStruct.eval env times) := by
  rcases x with ⟨s, ps, vs⟩
  simp only [fromSource, circuit_norm]
  constructor <;> apply Vector.ext <;> intro j hj <;>
    simp [eval_vector, Vector.getElem_map, Vector.getElem_ofFn, ProvableStruct.eval_eq_eval]

/-- Source-to-upstream refinement. All coefficient and gamma bindings in
`tensor_upstream` are discharged by the native reader wiring. Only public
shape and the upstream in-order condition remain. -/
theorem fromSource_upstream {f r v : Nat} (s : K12DeltaRead.TensorShape) (j : Nat)
    (x : K12DeltaWire.TensorData (f + r) v (F P))
    (gamma : Vector (Ext (F P)) f) (times o : Ext (F P))
    (hp : s.pairs = f + r) (hv : s.slice = v)
    (horder : (K12DeltaWire.tensorRaw s x).toTensor.InOrder)
    (ho : (tensor f r v s.dense j).Spec (fromSource x gamma times) o) :
    toE o = K12Settle.readE
      (((K12DeltaWire.tensorRaw s x).toTensor.fixLow (gamma.toList.map element)).entry j) * toE times := by
  apply tensor_upstream s.dense j (fromSource x gamma times)
    (K12DeltaWire.tensorRaw s x).toTensor (gamma.toList.map element)
    (by simp [K12DeltaWire.tensorRaw, FlashVerify.Lane.Batch.K10Delta.DeltaT.toTensor,
      Tensor.vars, hp]) horder rfl (by simp) _ _ _ _ o ho
  · simp [K12DeltaWire.tensorRaw, FlashVerify.Lane.Batch.K10Delta.DeltaT.toTensor,
      element_value, fromSource]
  · rw [fromSource_pairs]
    simp only [K12DeltaWire.tensorRaw, FlashVerify.Lane.Batch.K10Delta.DeltaT.toTensor,
      hp, List.take_of_length_le (by simp : x.pairs.toList.length ≤ f + r),
      readP, List.map_map, Function.comp_def, element_value]
  · simp [List.map_map, element_value, fromSource]
  · intro hd i
    simp only [K12DeltaWire.tensorRaw, FlashVerify.Lane.Batch.K10Delta.DeltaT.toTensor,
      Tensor.sliceVal]
    have hne : s.dense.isEmpty = false := List.isEmpty_eq_false_iff.mpr hd
    simp only [hne, Bool.false_eq_true, if_false, Nat.zero_add]
    simp only [hv, List.take_of_length_le (by simp : x.slice.toList.length ≤ v)]
    by_cases hi : i < v
    · simp [Array.getD, hi, List.getD_eq_getElem?_getD, element_value, fromSource]
    · simp [Array.getD, hi, List.getD_eq_getElem?_getD,
        OnBytes.Model.Reading.gl.zero, zero_value, fromSource]

end FlashVerify.Lane.Prox.K12SliceFold
