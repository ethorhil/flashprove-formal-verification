import FlashVerify.Lane.Prox.K12SettleSingle

/-! A mixed Delta is evaluated from one native source: heterogeneous dense
tensors and runtime single entries. Single entries are folded once and shared
by the output loop. Tensor coefficients are views of the same source cells. -/
namespace FlashVerify.Lane.Prox.K12SettleMixed

open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open FlashVerify.Lane.Batch.K10Delta
open K12DeltaWire

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000
set_option maxHeartbeats 2000000

def vecPrefix {α : Type} {n : Nat} (m : Nat) (hm : m ≤ n) (xs : Vector α n) : Vector α m :=
  Vector.ofFn fun j => xs[j.val]'(by omega)

theorem prefix_list {α : Type} {n : Nat} (m : Nat) (hm : m ≤ n) (xs : Vector α n) :
    (vecPrefix m hm xs).toList = xs.toList.take m := by
  apply List.ext_getElem
  · simp [vecPrefix, Nat.min_eq_left hm]
  · intro j hj hj'
    simp [vecPrefix]

def trim {p v : Nat} (s : K12DeltaRead.TensorShape) (g : Nat)
    (hp : s.pairs ≤ p) (hv : s.slice ≤ v) (hg : g ≤ s.pairs)
    {α : Type} (x : TensorData p v α) : TensorData (g + (s.pairs - g)) s.slice α :=
  ⟨x.scalar, vecPrefix _ (by omega) x.pairs, vecPrefix _ hv x.slice⟩

theorem trim_raw {p v : Nat} (s : K12DeltaRead.TensorShape) (g : Nat)
    (hp : s.pairs ≤ p) (hv : s.slice ≤ v) (hg : g ≤ s.pairs)
    (x : TensorData p v (F P)) :
    tensorRaw s (trim s g hp hv hg x) = tensorRaw s x := by
  have hlen : g + (s.pairs - g) = s.pairs := by omega
  simp [tensorRaw, trim, prefix_list, hlen]

structure Input (t e p v g : Nat) (F : Type) where
  source : Source t e p v F
  gamma : Vector (Ext F) g
  times : Ext F
deriving ProvableStruct

variable {t e p v g : Nat} (q : Plan t e p v) (hg : ∀ i : Fin t, g ≤ q.shapes[i].pairs)

def tensorInput {α : Type} (i : Fin t) (x : Input t e p v g α) :
    K12SliceFold.TensorInput g (q.shapes[i].pairs - g) q.shapes[i].slice α :=
  K12SliceFold.fromSource
    (trim q.shapes[i] g (q.pairs_le i) (q.slice_le i) (hg i) x.source.tensors[i])
    x.gamma x.times

theorem trim_eval {p v : Nat} (s : K12DeltaRead.TensorShape) (g : Nat)
    (hp : s.pairs ≤ p) (hv : s.slice ≤ v) (hg : g ≤ s.pairs)
    (env : Environment (F P)) (x : TensorData p v (Expression (F P))) :
    ProvableStruct.eval env (trim s g hp hv hg x) =
      trim s g hp hv hg (ProvableStruct.eval env x) := by
  rcases x with ⟨scalar, pairs, slice⟩
  simp only [trim, circuit_norm]
  constructor
  · apply Vector.ext; intro j hj
    simp [vecPrefix, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval]
  · apply Vector.ext; intro j hj
    simp [vecPrefix, eval_vector, Vector.getElem_map, ProvableStruct.eval_eq_eval]

theorem tensorInput_eval (i : Fin t) (env : Environment (F P))
    (x : Input t e p v g (Expression (F P))) :
    ProvableStruct.eval env (tensorInput q hg i x) =
      tensorInput q hg i (ProvableStruct.eval env x) := by
  rw [tensorInput, K12SliceFold.fromSource_eval, trim_eval]
  rcases x with ⟨⟨ts, es⟩, gs, scale⟩
  simp only [tensorInput, circuit_norm, eval_vector, Vector.getElem_map,
    ProvableStruct.eval_eq_eval]

def tensorCells (i : Fin t) : Nat :=
  6 * g + 3 * (q.shapes[i].pairs - g) + 9 + 3 * K12SliceFold.calls g q.shapes[i].dense

def tensorBudget : Nat := ((List.finRange t).map (tensorCells q (g := g))).foldl max 0

theorem start_le_fold_max (xs : List Nat) (s : Nat) : s ≤ xs.foldl max s := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact (Nat.le_max_left _ _).trans (ih _)

theorem le_fold_max (xs : List Nat) (s a : Nat) (ha : a ∈ xs) :
    a ≤ xs.foldl max s := by
  induction xs generalizing s with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact (Nat.le_max_right _ _).trans (start_le_fold_max bs _)
    · exact ih _ h

theorem tensor_budget (i : Fin t) : tensorCells q (g := g) i ≤ tensorBudget q (g := g) :=
  le_fold_max _ 0 _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

theorem tail_length (v g : Nat) (ds : List Nat) (j : Nat)
    (x : Var (K12SliceFold.Input v g) (F P)) :
    ((K12SliceFold.tail v g ds j).circuit x).localLength 0 =
      3 * K12SliceFold.calls g ds := by
  cases ds with
  | nil => simp [K12SliceFold.tail, K12SliceFold.one,
      K12SliceFold.calls, circuit_norm]
  | cons d ds => exact K12SliceFold.circuit_localLength _ _ _ _ _ _ _

@[circuit_norm] theorem tensor_length (i : Fin t) (j : Nat)
    (x : Var (K12SliceFold.TensorInput g (q.shapes[i].pairs - g) q.shapes[i].slice) (F P)) :
    (K12SliceFold.tensor g (q.shapes[i].pairs - g) q.shapes[i].slice q.shapes[i].dense j).localLength x =
      tensorCells q (g := g) i := by
  rw [← (K12SliceFold.tensor g (q.shapes[i].pairs - g) q.shapes[i].slice q.shapes[i].dense j).localLength_eq x 0]
  change (K12SliceFold.tensorMain _ _ _ _ _ x).localLength 0 = _
  simp only [K12SliceFold.tensorMain, circuit_norm]
  have hs := tail_length q.shapes[i].slice g q.shapes[i].dense j (K12SliceFold.sliceInput x)
  simp only [circuit_norm] at hs
  rw [hs]
  simp only [E3.Mul, circuit_norm, tensorCells]
  ring

/-- Pad heterogeneous tensors to the largest public allocation, preserving a
single loop body. Unused padding cells cannot change the computed result. -/
def paddedMain (i : Fin t) (j : Nat)
    (x : Var (Input t e p v g) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let o ← K12SliceFold.tensor g (q.shapes[i].pairs - g) q.shapes[i].slice q.shapes[i].dense j
    (tensorInput q hg i x)
  let _ ← Circuit.witnessVector (tensorBudget q (g := g) - tensorCells q (g := g) i)
    (.mapRange _ (.const 0))
  return o

instance paddedElaborated (i : Fin t) (j : Nat) :
    ElaboratedCircuit (F P) (Input t e p v g) Ext (paddedMain q hg i j) := by
  elaborate_circuit

def padded (i : Fin t) (j : Nat) :
    FormalCircuit (F P) (Input t e p v g) Ext where
  main := paddedMain q hg i j
  channelsWithRequirements :=
    (K12SliceFold.tensor g (q.shapes[i].pairs - g) q.shapes[i].slice q.shapes[i].dense j).channelsWithRequirements
  Spec x o := toE o = K12SliceFold.tensorValue q.shapes[i].dense j (tensorInput q hg i x)
  soundness := by
    circuit_proof_start [paddedMain, K12SliceFold.tensor]
    have he := tensorInput_eval q hg i env
      (⟨⟨input_var_source_tensors, input_var_source_entries⟩, input_var_gamma,
        ⟨input_var_times_c0, input_var_times_c1, input_var_times_c2⟩⟩ :
        Input t e p v g (Expression (F P)))
    have hx : ProvableStruct.eval env
        (⟨⟨input_var_source_tensors, input_var_source_entries⟩, input_var_gamma,
          ⟨input_var_times_c0, input_var_times_c1, input_var_times_c2⟩⟩ :
          Input t e p v g (Expression (F P))) =
        (⟨⟨input_source_tensors, input_source_entries⟩, input_gamma,
          ⟨input_times_c0, input_times_c1, input_times_c2⟩⟩ : Input t e p v g (F P)) := by
      simpa only [circuit_norm] using h_input
    rw [hx] at he
    exact h_holds.trans (congrArg (K12SliceFold.tensorValue q.shapes[i].dense j) he)
  completeness := by circuit_proof_start [paddedMain, K12SliceFold.tensor]

@[circuit_norm] theorem padded_length (i : Fin t) (j : Nat)
    (x : Var (Input t e p v g) (F P)) :
    (padded q hg i j).localLength x = tensorBudget q (g := g) := by
  rw [← (padded q hg i j).localLength_eq x 0]
  change (paddedMain q hg i j x).localLength 0 = _
  simp only [paddedMain, circuit_norm]
  have ht := tensor_length q i j (tensorInput q hg i x)
  simp only [Fin.getElem_fin] at ht
  rw [ht]
  have := tensor_budget q (g := g) i
  omega

theorem padded_closed (i : Fin t) (j : Nat) :
    (padded q hg i j).channelsWithRequirements = [] :=
  (K12SliceFold.tail q.shapes[i].slice g q.shapes[i].dense j).closed

variable [NeZero t]

def tensorValue (j : Nat) (x : Input t e p v g (F P)) : Cb.Gl.E :=
  ((List.finRange t).map fun i =>
    K12SliceFold.tensorValue q.shapes[i].dense j (tensorInput q hg i x)).sum

def tensorsMain (j : Nat) (x : Var (Input t e p v g) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let vs ← Circuit.mapFinRange t (fun i => padded q hg i j x)
    ⟨tensorBudget q (g := g), fun i off => by
      simp only [circuit_norm, Fin.getElem_fin]⟩
  K12Settle.sumCircuit t vs

instance tensorsElaborated (j : Nat) :
    ElaboratedCircuit (F P) (Input t e p v g) Ext (tensorsMain q hg j) := by
  elaborate_circuit

theorem tensors_soundness (j : Nat) :
    Soundness (F P) (tensorsMain q hg j) (fun _ => True)
      (fun x o => toE o = tensorValue q hg j x) := by
  circuit_proof_start [tensorsMain, padded, K12Settle.sumCircuit]
  obtain ⟨ht, hs⟩ := h_holds
  rw [hs]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hit : i < t := by simpa using hi'
    have h := ht ⟨i, hit⟩
    have hidx : (List.finRange t)[i]'(by simpa using hit) = (⟨i, hit⟩ : Fin t) := by
      apply Fin.ext
      simp [List.finRange]
    simp only [List.getElem_map]
    rw [hidx]
    simpa only [tensorValue, Fin.eta,
      Fin.getElem_fin, Fin.val_cast, eval_vector, Vector.getElem_map,
      Vector.getElem_mapFinRange, List.getElem_map, List.getElem_finRange,
      Vector.getElem_toList, ProvableStruct.eval_eq_eval, Record.ext_eval,
      Expression.eval] using h

def tensors (j : Nat) : FormalCircuit (F P) (Input t e p v g) Ext where
  main := tensorsMain q hg j
  requirementsChannelsLawful := by
    simp only [tensorsMain, circuit_norm, padded_closed]
    simp [K12Settle.sumCircuit]
  Spec x o := toE o = tensorValue q hg j x
  soundness := tensors_soundness q hg j
  completeness := by
    circuit_proof_start [tensorsMain, padded, K12Settle.sumCircuit]

@[circuit_norm] theorem tensors_length (j : Nat) (x : Var (Input t e p v g) (F P)) :
    (tensors q hg j).localLength x = t * tensorBudget q (g := g) + 3 := by
  rw [← (tensors q hg j).localLength_eq x 0]
  change (tensorsMain q hg j x).localLength 0 = _
  simp only [tensorsMain, circuit_norm, padded_length, K12Settle.sumCircuit]

/-- The native mixed evaluator folds entries once, then evaluates every output
coordinate with the same authenticated source and challenge vector. -/
def main (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P)
    (x : Var (Input t e p v g) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  let es ← K12SettleSingle.many b g e hb hgb ⟨x.source.entries, x.gamma, x.times⟩
  Circuit.mapFinRange n (fun j => do
    let ts ← tensors q hg j.val x
    let ss ← K12SettleSingle.query e j.val (by omega) es
    E3.MAdd ⟨ts, ⟨1, 0, 0⟩, ss⟩)
    ⟨t * tensorBudget q (g := g) + 5 * e + 9, fun j off => by
      simp only [circuit_norm, tensors_length, E3.MAdd, circuit_norm]
      ring⟩

instance elaborated (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (Input t e p v g) (ProvableVector Ext n)
      (main q hg b n hb hgb hn) := by elaborate_circuit

def Value (j : Nat) (x : Input t e p v g (F P)) : Cb.Gl.E :=
  tensorValue q hg j x + ((List.finRange e).map fun i => K12Settle.readE
    (((K12SettleSingle.singleForm x.source.entries[i]).fixLow
      (x.gamma.toList.map element) (element x.times)).entry j)).sum

def Spec {n : Nat} (x : Input t e p v g (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ j : Fin n, toE o[j] = Value q hg j.val x

theorem soundness (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (main q hg b n hb hgb hn)
      (fun _ _ => True) (fun x o _ => Spec q hg x o) := by
  circuit_proof_start [main, K12SettleSingle.many, tensors, K12SettleSingle.query,
    E3.MAdd, maddSpec]
  obtain ⟨he, hq⟩ := h_holds
  intro j
  obtain ⟨ht, hs, ha⟩ := hq j
  have hu := K12SettleSingle.query_upstream _ _ he j.val
  simp only [show toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 from rfl, one_mul] at ha
  rw [ht, hs] at ha
  have hv := ha.trans (congrArg (fun a => _ + a) hu)
  simpa only [Spec, Value, Fin.getElem_fin, eval_vector, Vector.getElem_map,
    Vector.getElem_mapFinRange, ProvableStruct.eval_eq_eval, Record.ext_eval,
    Expression.eval] using hv

theorem completeness (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (F P) (main q hg b n hb hgb hn)
      (fun x _ _ => ∀ i : Fin e, x.source.entries[i].index.val < 2 ^ b)
      (fun _ _ _ => True) := by
  circuit_proof_start [main, K12SettleSingle.many, tensors, K12SettleSingle.query, E3.MAdd]
  exact h_assumptions

def circuit (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (Input t e p v g) (ProvableVector Ext n) where
  main := main q hg b n hb hgb hn
  requirementsChannelsLawful := by
    simp only [main, circuit_norm]
    simp [K12SettleSingle.many, tensors, K12SettleSingle.query, E3.MAdd]
  Spec x o _ := Spec q hg x o
  ProverAssumptions x _ _ := ∀ i : Fin e, x.source.entries[i].index.val < 2 ^ b
  soundness := soundness q hg b n hb hgb hn
  completeness := completeness q hg b n hb hgb hn

omit [NeZero t] in
theorem singleton_tensor (a : OnBytes.Tensor) (gs : List OnBytes.E) (times : OnBytes.E)
    (h : gs.length ≤ a.vars ∧ a.InOrder) (j : Nat) :
    K12Settle.readE ((({ tensors := [a] } : OnBytes.Form).fixLow gs times).entry j) =
      K12Settle.readE ((a.fixLow gs).entry j) * K12Settle.readE times := by
  change OnBytes.Model.Reading.gl.val _ = OnBytes.Model.Reading.gl.val _ * _
  have hok : FixOk gs ({ tensors := [a] } : OnBytes.Form) := by
    intro v hv
    have he : v = a := by simpa only [List.mem_singleton] using hv
    subst v
    exact h
  rw [OnBytes.Form.fixLow_val OnBytes.Model.Reading.gl _ _ _ hok,
    OnBytes.Tensor.fixLow_val OnBytes.Model.Reading.gl a gs h.1 h.2]
  have he (b : Nat) : OnBytes.Model.Reading.gl.val
      (({ tensors := [a] } : OnBytes.Form).entry b) =
      OnBytes.Model.Reading.gl.val (a.entry b) := by
    rw [OnBytes.Form.entry_val]
    simp only [List.map_singleton, List.sum_singleton, List.map_nil, List.sum_nil, add_zero]
  change OnBytes.lowSum OnBytes.Model.Reading.gl gs j _ * _ = _
  simp_rw [he]
  rfl

omit [NeZero t] in
/-- Decompose the actual fast form fold. Neither the tensor summands nor the
single-entry result is assumed as an arithmetic verdict. -/
theorem form_parts (ts : List OnBytes.Tensor) (es : List (Nat × OnBytes.E))
    (gs : List OnBytes.E) (times : OnBytes.E)
    (h : ∀ a ∈ ts, gs.length ≤ a.vars ∧ a.InOrder) (j : Nat) :
    K12Settle.readE ((OnBytes.Form.fixLow ⟨ts, es⟩ gs times).entry j) =
      (ts.map fun a => K12Settle.readE ((a.fixLow gs).entry j) *
        K12Settle.readE times).sum +
      K12Settle.readE ((OnBytes.Form.fixLow { entries := es } gs times).entry j) := by
  induction ts with
  | nil => simp only [List.map_nil, List.sum_nil, zero_add]
  | cons a ts ih =>
    have he : (⟨a :: ts, es⟩ : OnBytes.Form) =
        (⟨ts, es⟩ : OnBytes.Form).plus { tensors := [a] } := rfl
    rw [he]
    change OnBytes.Model.Reading.gl.val _ = _
    rw [fixLow_plus_val OnBytes.Model.Reading.gl _ _ _ _
      (fun v hv => h v (List.mem_cons_of_mem a hv))
      (by
        intro v hv
        have he : v = a := by simpa only [List.mem_singleton] using hv
        subst v
        exact h a (by simp))]
    change K12Settle.readE _ + K12Settle.readE _ = _
    rw [ih (fun v hv => h v (List.mem_cons_of_mem a hv)),
      singleton_tensor a gs times (h a (by simp))]
    simp only [List.map_cons, List.sum_cons]
    ring

omit [NeZero t] in
theorem upstream {n : Nat} (x : Input t e p v g (F P))
    (o : Vector (Ext (F P)) n) (ho : Spec q hg x o)
    (horder : ∀ i : Fin t, (tensorRaw q.shapes[i] x.source.tensors[i]).toTensor.InOrder)
    (j : Fin n) :
    toE o[j] = K12Settle.readE
      (((sourceRaw q x.source).toForm.fixLow (x.gamma.toList.map element)
        (element x.times)).entry j.val) := by
  rw [ho j]
  have ht (i : Fin t) :
      K12SliceFold.tensorValue q.shapes[i].dense j.val (tensorInput q hg i x) =
      K12Settle.readE (((tensorRaw q.shapes[i] x.source.tensors[i]).toTensor.fixLow
        (x.gamma.toList.map element)).entry j.val) * toE x.times := by
    have hs : q.shapes[i].pairs = g + (q.shapes[i].pairs - g) := by have := hg i; omega
    let val := K12SliceFold.tensorValue q.shapes[i].dense j.val (tensorInput q hg i x)
    let out : Ext (F P) := ⟨val.c0, val.c1, val.c2⟩
    have hout : toE out = val := by apply Code.Cubic.ext <;> rfl
    have hh := K12SliceFold.fromSource_upstream q.shapes[i] j.val
      (trim q.shapes[i] g (q.pairs_le i) (q.slice_le i) (hg i) x.source.tensors[i])
      x.gamma x.times out hs rfl
    rw [trim_raw] at hh
    exact (hout.symm.trans (hh (horder i) hout))
  unfold Value tensorValue
  simp_rw [ht]
  have hes : ((List.finRange e).map fun i => K12Settle.readE
      (((K12SettleSingle.singleForm x.source.entries[i]).fixLow
        (x.gamma.toList.map element) (element x.times)).entry j.val)).sum =
      K12Settle.readE ((OnBytes.Form.fixLow
        { entries := x.source.entries.toList.map fun a => (a.index.val, element a.coeff) }
        (x.gamma.toList.map element) (element x.times)).entry j.val) := by
    rw [K12SettleSingle.entries_fold_sum]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [K12SettleSingle.singleForm]
  rw [hes]
  have hf : FixOk (x.gamma.toList.map element) (sourceRaw q x.source).toForm := by
    intro a ha
    simp only [sourceRaw, DeltaRaw.toForm, List.map_map, List.mem_map,
      Function.comp_def] at ha
    obtain ⟨i, _, rfl⟩ := ha
    refine ⟨?_, horder i⟩
    simp only [List.length_map, Vector.length_toList, tensorRaw, DeltaT.toTensor,
      OnBytes.Tensor.vars, List.length_take, Vector.length_toList]
    have hpi := q.pairs_le i
    have hgi := hg i
    omega
  rw [form_parts (sourceRaw q x.source).toForm.tensors (sourceRaw q x.source).toForm.entries
    (x.gamma.toList.map element) (element x.times) hf j.val]
  simp only [sourceRaw, DeltaRaw.toForm, List.map_map, Function.comp_def]
  rw [show K12Settle.readE (element x.times) = toE x.times from element_read _]

theorem localLength (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P)
    (x : Var (Input t e p v g) (F P)) :
    (main q hg b n hb hgb hn x).localLength 0 =
      e * (b + 3 * g + 4) + n * (t * tensorBudget q (g := g) + 5 * e + 9) := by
  simp only [main, circuit_norm, tensors_length, E3.MAdd, circuit_norm]
  ring

structure AuthInput (t e p v g : Nat) (F : Type) where
  read : ReadSource t e p v F
  gamma : Vector (Ext F) g
  times : Ext F
deriving ProvableStruct

variable {H : FlashVerify.Contract.CutHashI}
  (G : FlashVerify.Pilot.CutDigest.Gadget H (fields (K12DeltaRead.blobLength q.blob)))

def authMain (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P)
    (x : Var (AuthInput t e p v g) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  let src ← K12DeltaWire.circuit q G x.read
  circuit q hg b n hb hgb hn ⟨src, x.gamma, x.times⟩

instance authElaborated (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (AuthInput t e p v g) (ProvableVector Ext n)
      (authMain q hg G b n hb hgb hn) := by elaborate_circuit

def AuthSpec {n : Nat} (x : AuthInput t e p v g (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  FlashVerify.Contract.digestOf x.read.handle = DeltaI.blob.handle H (sourceDelta q x.read.source) ∧
    Spec q hg ⟨x.read.source, x.gamma, x.times⟩ o

theorem auth_soundness (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (authMain q hg G b n hb hgb hn)
      (fun _ _ => True) (fun x o _ => AuthSpec q hg (H := H) x o) := by
  circuit_proof_start [authMain, K12DeltaWire.circuit, circuit]
  obtain ⟨hr, he⟩ := h_holds
  exact ⟨hr.2, he⟩

theorem auth_completeness (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (F P) (authMain q hg G b n hb hgb hn)
      (fun x data hint => (K12DeltaWire.circuit q G).ProverAssumptions x.read data hint ∧
        ∀ i : Fin e, x.read.source.entries[i].index.val < 2 ^ b)
      (fun _ _ _ => True) := by
  circuit_proof_start [authMain, K12DeltaWire.circuit, circuit]
  exact h_assumptions

def authenticated (b n : Nat) [NeZero n] (hb : b ≤ 63) (hgb : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (AuthInput t e p v g) (ProvableVector Ext n) where
  main := authMain q hg G b n hb hgb hn
  requirementsChannelsLawful := by
    simp only [authMain, circuit_norm]
    exact List.nil_subset _
  Spec x o _ := AuthSpec q hg (H := H) x o
  ProverAssumptions x data hint := (K12DeltaWire.circuit q G).ProverAssumptions x.read data hint ∧
    ∀ i : Fin e, x.read.source.entries[i].index.val < 2 ^ b
  channelsWithRequirements := (K12DeltaWire.circuit q G).channelsWithRequirements
  soundness := auth_soundness q hg G b n hb hgb hn
  completeness := auth_completeness q hg G b n hb hgb hn

omit [NeZero t] in
/-- Core-handle binding for the complete mixed fold, with the same explicit
collision alternative as the contract reader. The draw binding is separate. -/
theorem core {k n h : Nat} (hH : H.InStatement)
    (schedules : Vector (F P) h → Fin k → K12Settle.Schedule)
    (x : K12DeltaRead.Carry k n h (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (K12DeltaRead.Carry k n h) H hH
      (K12DeltaRead.core schedules) K12DeltaRead.view).Rel x st)
    (i : Fin k) (src : Source t e p v (F P))
    (gamma : Vector (Ext (F P)) g) (times : Ext (F P)) (out : Vector (Ext (F P)) n)
    (hread : AuthSpec q hg (H := H) ⟨⟨src, x.handles[i]⟩, gamma, times⟩ out)
    (horder : ∀ j : Fin t, (tensorRaw q.shapes[j] src.tensors[j]).toTensor.InOrder) :
    (∀ j : Fin n, toE out[j] = K12Settle.readE
      (((st.delta i).raw.toForm.fixLow (gamma.toList.map element) (element times)).entry j.val)) ∨
        FlashVerify.Contract.HashCollision := by
  rcases K12Settle.delta_read k n H hH (K12DeltaRead.core schedules) K12DeltaRead.view
    hr i (sourceDelta q src) hread.1 with he | col
  · left
    intro j
    rw [← he]
    exact upstream q hg ⟨src, gamma, times⟩ out hread.2 horder j
  · exact Or.inr col

end FlashVerify.Lane.Prox.K12SettleMixed
