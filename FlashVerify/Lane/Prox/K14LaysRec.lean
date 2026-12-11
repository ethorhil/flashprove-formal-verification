import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Field.EqTable
import OnBytes.Slice.BlkTens
import Johnson.Desc.K14.Text

/-!
# K14-4: record constraints, shared with K15

The arithmetic assertions check equality weights, pad corrections and the record
dot product. Counts are parameters; the supplied traces are private inputs.
The interpreter bridge retains the actual tensor/layout recipe and named guards.
-/

namespace FlashVerify.Lane.Prox.K14LaysRec

open FlashVerify.E3
open OnBytes (E Tensor Row SampleSeed FoldedRow)
open OnBytes.Params (IndexShape)
open OnBytes.Slice (readE readL readV)
open VerifiableInference.Desc

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

abbrev cells (x : Cb.Gl.E) : Ext (F P) := ⟨x.c0, x.c1, x.c2⟩
theorem toE_cells (x : Cb.Gl.E) : toE (cells x) = x := rfl
def word (x : Ext (F P)) : E := E.ofTriple (OnBytes.Slice.ofE (toE x))

theorem read_word (x : Ext (F P)) : readE (word x) = toE x := by
  simp [word, OnBytes.Slice.readE_ofTriple, OnBytes.Slice.toE_ofE]

theorem word_of_read (x : Ext (F P)) (y : E) (hy : OnBytes.okE y = true)
    (h : toE x = readE y) : word x = y := by
  refine OnBytes.Slice.readE_inj _ _ ?_ hy ?_
  · simpa [word, OnBytes.okE_triple] using okE_ofE (toE x)
  · simpa only [read_word] using h

/-- The product for one fixed index; bits above the point's length are ignored. -/
structure EqRaw (k q : Nat) (F : Type) where
  z : Vector (Ext F) k
  products : Vector (Ext F) q
deriving ProvableStruct

abbrev EqTrace (k : Nat) := EqRaw k (k + 1)

def factor (j t : Nat) (z : Cb.Gl.E) : Cb.Gl.E :=
  if j.testBit t then z else 1 - z

def eqMain (k j : Nat) (x : Var (EqTrace k) (F P)) : Circuit (F P) Unit := do
  x.products[0].c0 === 1
  x.products[0].c1 === 0
  x.products[0].c2 === 0
  Circuit.forEach (Vector.ofFn fun t : Fin k =>
    (⟨⟨0, 0, 0⟩, x.products[t.val],
      if j.testBit t.val then x.z[t] else subV oneV x.z[t],
      x.products[t.val + 1]⟩ : Var K12Base.Row (F P))) fun r => K12Base.row r

instance eqElaborated (k j : Nat) :
    ElaboratedCircuit (F P) (EqTrace k) unit (eqMain k j) := by elaborate_circuit

def EqOK {k : Nat} (j : Nat) (x : EqTrace k (F P)) : Prop :=
  toE x.products[0] = 1 ∧ ∀ t : Fin k,
    toE x.products[t.val + 1] = toE x.products[t.val] * factor j t.val (toE x.z[t])

theorem eval_factor (env : Environment (F P)) (j t : Nat) (z : Var Ext (F P)) :
    toE (ProvableStruct.eval env (if j.testBit t then z else subV oneV z)) =
      factor j t (toE (ProvableStruct.eval env z)) := by
  unfold factor
  split
  · rfl
  · apply Code.Cubic.ext <;> simp [subV, oneV, toE, circuit_norm, explicit_provable_type]

theorem eq_soundness (k j : Nat) :
    FormalAssertion.Soundness (F P) (eqMain k j) (fun _ => True) (EqOK j) := by
  circuit_proof_start [eqMain, K12Base.row]
  obtain ⟨hz, hp⟩ := h_input
  obtain ⟨h0, h1, h2, hr⟩ := h_holds
  refine ⟨?_, ?_⟩
  · have h : toE (ProvableStruct.eval env input_var_products[0]) = 1 := by
      apply Code.Cubic.ext <;> assumption
    rwa [K12Base.eval_ext_at env _ _ hp 0 (by omega)] at h
  · intro t
    have h := hr t
    simp only [K12Base.RowOK, circuit_norm, explicit_provable_type] at h
    change toE (ProvableStruct.eval env input_var_products[t.val + 1]) =
      0 + toE (ProvableStruct.eval env input_var_products[t.val]) *
        toE (ProvableStruct.eval env
          (if j.testBit t.val then input_var_z[t] else subV oneV input_var_z[t])) at h
    rw [zero_add, eval_factor, K12Base.eval_ext_at env _ _ hp _ (by omega),
      K12Base.eval_ext_at env _ _ hp _ (by omega),
      show ProvableStruct.eval env input_var_z[t] = input_z[t] from by
        simpa only [Fin.getElem_fin] using K12Base.eval_ext_at env _ _ hz t.val t.isLt] at h
    exact h

theorem eq_completeness (k j : Nat) :
    FormalAssertion.Completeness (F P) (eqMain k j) (fun _ => True) (EqOK j) := by
  circuit_proof_start [eqMain, K12Base.row]
  obtain ⟨hz, hp⟩ := h_input
  obtain ⟨h0, hr⟩ := h_spec
  rw [← K12Base.eval_ext_at env.toEnvironment _ _ hp 0 (by omega)] at h0
  refine ⟨congrArg Code.Cubic.c0 h0, congrArg Code.Cubic.c1 h0,
    congrArg Code.Cubic.c2 h0, ?_⟩
  intro t
  have h := hr t
  rw [← K12Base.eval_ext_at env.toEnvironment _ _ hp _ (by omega),
    ← K12Base.eval_ext_at env.toEnvironment _ _ hp _ (by omega),
    ← show ProvableStruct.eval env.toEnvironment input_var_z[t] = input_z[t] from by
      simpa only [Fin.getElem_fin] using K12Base.eval_ext_at env.toEnvironment _ _ hz t.val t.isLt] at h
  simp only [K12Base.RowOK, circuit_norm, explicit_provable_type]
  change toE (ProvableStruct.eval env.toEnvironment input_var_products[t.val + 1]) =
    0 + toE (ProvableStruct.eval env.toEnvironment input_var_products[t.val]) *
      toE (ProvableStruct.eval env.toEnvironment
        (if j.testBit t.val then input_var_z[t] else subV oneV input_var_z[t]))
  rw [zero_add, eval_factor]
  exact h

def eqAt (k j : Nat) : FormalAssertion (F P) (EqTrace k) where
  main := eqMain k j
  Spec := EqOK j
  soundness := eq_soundness k j
  completeness := eq_completeness k j

theorem eq_result {k j : Nat} {x : EqTrace k (F P)} (h : EqOK j x) :
    toE x.products[k] = OnBytes.Slice.eqW k
      (fun t => toE (x.z.toList.getD t ⟨0, 0, 0⟩)) j := by
  have hi : ∀ t (ht : t ≤ k), toE x.products[t] =
      ∏ a ∈ Finset.range t, factor j a (toE (x.z.toList.getD a ⟨0, 0, 0⟩)) := by
    intro t
    induction t with
    | zero => simpa using h.1
    | succ t ih =>
      intro ht
      rw [h.2 ⟨t, by omega⟩, ih (by omega), Finset.prod_range_succ]
      simp [show t < k by omega]
  rw [OnBytes.Slice.eqW_def]
  change toE x.products[k] = ∏ t : Fin k,
    factor j t.val (toE (x.z.toList.getD t.val ⟨0, 0, 0⟩))
  exact (hi k (Nat.le_refl _)).trans
    (Fin.prod_univ_eq_prod_range
      (fun t => factor j t (toE (x.z.toList.getD t ⟨0, 0, 0⟩))) k).symm

/-- Equality-weight input bindings contain coordinates only, never a computed weight. -/
def PointBinding {k : Nat} (z : Vector (Ext (F P)) k) (p : List E) : Prop :=
  p.length = k ∧ ∀ t : Fin k, toE z[t] = readL p t.val

theorem point_binding_read {k : Nat} {z : Vector (Ext (F P)) k} {p : List E}
    (h : PointBinding z p) (t : Nat) :
    toE (z.toList.getD t ⟨0, 0, 0⟩) = readL p t := by
  by_cases ht : t < k
  · simpa [OnBytes.Slice.readL, ht, h.1] using h.2 ⟨t, ht⟩
  · simp [OnBytes.Slice.readL, ht, h.1, OnBytes.Slice.readE_zero, toE]
    rfl

theorem eq_tensor {k j : Nat} {x : EqTrace k (F P)} {p : List E}
    (h : EqOK j x) (hb : PointBinding x.z p) :
    toE x.products[k] = readE ((Tensor.eq p).entry j) := by
  rw [OnBytes.Slice.readE_eq, OnBytes.Slice.readE_one, one_mul, hb.1, eq_result h]
  exact congrArg (fun z => OnBytes.Slice.eqW k z j) (funext (point_binding_read hb))

theorem eq_weight {k j : Nat} {x : EqTrace k (F P)} {p : List E}
    (h : EqOK j x) (hb : PointBinding x.z p) (hj : j < 2 ^ k) :
    toE x.products[k] = readV (OnBytes.eqTable p) j := by
  rw [OnBytes.Slice.readV_eqTable, hb.1, if_pos hj, eq_result h]
  exact congrArg (fun z => OnBytes.Slice.eqW k z j) (funext (point_binding_read hb))

/-- One pad's correction: beta times its basis element, minus the equality entry. -/
structure Pad (F : Type) where
  beta : Ext F
  entry : Ext F
  coeff : Ext F
deriving ProvableStruct

def padCoreMain (b : Ext (F P)) (x : Var Pad (F P)) : Circuit (F P) Unit := do
  let v := subV (mulExpr x.beta ⟨Expression.const b.c0, Expression.const b.c1,
    Expression.const b.c2⟩) x.entry
  x.coeff.c0 === v.c0
  x.coeff.c1 === v.c1
  x.coeff.c2 === v.c2

instance padCoreElaborated (b : Ext (F P)) :
    ElaboratedCircuit (F P) Pad unit (padCoreMain b) := by elaborate_circuit

def PadCoreOK (b : Ext (F P)) (x : Pad (F P)) : Prop :=
  toE x.coeff = toE x.beta * toE b - toE x.entry

theorem padCore_soundness (b : Ext (F P)) :
    FormalAssertion.Soundness (F P) (padCoreMain b) (fun _ => True) (PadCoreOK b) := by
  rcases b with ⟨b0, b1, b2⟩
  circuit_proof_start [padCoreMain, mulExpr, subV]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext
  · exact h0
  · exact h1
  · exact h2

theorem padCore_completeness (b : Ext (F P)) :
    FormalAssertion.Completeness (F P) (padCoreMain b) (fun _ => True) (PadCoreOK b) := by
  rcases b with ⟨b0, b1, b2⟩
  circuit_proof_start [padCoreMain, mulExpr, subV]
  exact ⟨congrArg Code.Cubic.c0 h_spec, congrArg Code.Cubic.c1 h_spec,
    congrArg Code.Cubic.c2 h_spec⟩

def padMain (active : Bool) (t : Nat) :=
  padCoreMain (cells (readE (if active then OnBytes.thetaE t else OnBytes.zeroE)))

instance padElaborated (active : Bool) (t : Nat) :
    ElaboratedCircuit (F P) Pad unit (padMain active t) :=
  padCoreElaborated _

def PadOK (active : Bool) (t : Nat) (x : Pad (F P)) : Prop :=
  PadCoreOK (cells (readE (if active then OnBytes.thetaE t else OnBytes.zeroE))) x

theorem pad_soundness (active : Bool) (t : Nat) :
    FormalAssertion.Soundness (F P) (padMain active t) (fun _ => True) (PadOK active t) :=
  padCore_soundness _

theorem pad_completeness (active : Bool) (t : Nat) :
    FormalAssertion.Completeness (F P) (padMain active t) (fun _ => True) (PadOK active t) :=
  padCore_completeness _

def pad (active : Bool) (t : Nat) : FormalAssertion (F P) Pad where
  main := padMain active t
  Spec := PadOK active t
  soundness := pad_soundness active t
  completeness := pad_completeness active t

/-- Per-answer traces. Repeated point/beta cells are tied to the same decoded
seed and gamma by `Bindings`; the arithmetic results are wired internally. -/
structure RecRaw (v vs k ks n ns m : Nat) (F : Type) where
  weights : Vector (EqRaw v vs F) n
  entries : Vector (EqRaw k ks F) m
  sum : K12Base.DotRaw n ns F
  pads : Vector (Pad F) m
deriving ProvableStruct

abbrev Rec (v k n m : Nat) := RecRaw v (v + 1) k (k + 1) n (n + 1) m

def main (v k n m : Nat) (places : Vector (Nat × Nat) m) (answer : Nat)
    (x : Var (Rec v k n m) (F P)) : Circuit (F P) Unit := do
  Circuit.forEach (Vector.ofFn fun j : Fin n => (j.val, x.weights[j], x.sum.c[j])) fun a => do
    eqAt v a.1 a.2.1
    a.2.1.products[v] === a.2.2
  K12Base.dot n x.sum
  Circuit.forEach (Vector.ofFn fun j : Fin m => (places[j], x.entries[j], x.pads[j])) fun a => do
    eqAt k a.1.1 a.2.1
    pad (a.1.2 / 3 == answer) (a.1.2 % 3) a.2.2
    a.2.1.products[k] === a.2.2.entry

instance elaborated (v k n m : Nat) (places : Vector (Nat × Nat) m) (answer : Nat) :
    ElaboratedCircuit (F P) (Rec v k n m) unit (main v k n m places answer) := by
  elaborate_circuit_with {
    localLength _ := 0
    output _ _ := ()
    channelsWithGuarantees := []
  }

def Spec {v k n m : Nat} (places : Vector (Nat × Nat) m) (answer : Nat)
    (x : Rec v k n m (F P)) : Prop :=
  (∀ j : Fin n, EqOK j.val x.weights[j] ∧ x.weights[j].products[v] = x.sum.c[j]) ∧
  K12Base.DotOK x.sum ∧
  ∀ j : Fin m, EqOK places[j].1 x.entries[j] ∧
    PadOK (places[j].2 / 3 == answer) (places[j].2 % 3) x.pads[j] ∧
    x.entries[j].products[k] = x.pads[j].entry

theorem eval_at {T : Type → Type} [ProvableStruct T] {n : Nat}
    (env : Environment (F P)) (a : Var (ProvableVector T n) (F P))
    (b : ProvableVector T n (F P)) (h : eval env a = b) (j : Fin n) :
    ProvableStruct.eval env a[j] = b[j] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem eval_product {k : Nat} (env : Environment (F P)) (x : Var (EqTrace k) (F P))
    (j : Nat) (hj : j < k + 1) :
    ProvableStruct.eval env x.products[j] = (ProvableStruct.eval env x).products[j] := by
  cases x
  simp only [circuit_norm, explicit_provable_type, eval_vector, Vector.getElem_map]

theorem soundness (v k n m : Nat) (places : Vector (Nat × Nat) m) (answer : Nat) :
    FormalAssertion.Soundness (F P) (main v k n m places answer) (fun _ => True)
      (Spec places answer) := by
  circuit_proof_start [main, eqAt, pad, K12Base.dot]
  obtain ⟨hw, he, hs, hp⟩ := h_input
  obtain ⟨hws, hsum, hps⟩ := h_holds
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have ew := eval_at env _ _ hw j
    have es := K12Base.eval_ext_at env _ _ hs.1 j.val j.isLt
    simp only [Fin.getElem_fin] at ew
    have h := hws j
    simpa only [Fin.getElem_fin, eval_product, ew, es] using h
  · simpa only [circuit_norm, explicit_provable_type, hs.1, hs.2.1, hs.2.2] using hsum
  · intro j
    have ee := eval_at env _ _ he j
    have ep := eval_at env _ _ hp j
    simp only [Fin.getElem_fin] at ee ep
    have h := hps j
    simpa only [Fin.getElem_fin, eval_product, ee, ep] using h

theorem completeness (v k n m : Nat) (places : Vector (Nat × Nat) m) (answer : Nat) :
    FormalAssertion.Completeness (F P) (main v k n m places answer) (fun _ => True)
      (Spec places answer) := by
  circuit_proof_start [main, eqAt, pad, K12Base.dot]
  obtain ⟨hw, he, hs, hp⟩ := h_input
  obtain ⟨hws, hsum, hps⟩ := h_spec
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have ew := eval_at env.toEnvironment _ _ hw j
    have es := K12Base.eval_ext_at env.toEnvironment _ _ hs.1 j.val j.isLt
    simp only [Fin.getElem_fin] at ew
    have h := hws j
    simpa only [Fin.getElem_fin, eval_product, ew, es] using h
  · simpa only [circuit_norm, explicit_provable_type, hs.1, hs.2.1, hs.2.2] using hsum
  · intro j
    have ee := eval_at env.toEnvironment _ _ he j
    have ep := eval_at env.toEnvironment _ _ hp j
    simp only [Fin.getElem_fin] at ee ep
    have h := hps j
    simpa only [Fin.getElem_fin, eval_product, ee, ep] using h

def recGammaCircuit (v k n m : Nat) (places : Vector (Nat × Nat) m) (answer : Nat) :
    FormalAssertion (F P) (Rec v k n m) where
  main := main v k n m places answer
  Spec := Spec places answer
  soundness := soundness v k n m places answer
  completeness := completeness v k n m places answer

/-! ## Exact upstream rows and their insertion into the statement -/

def padList (s : IndexShape) : List (Nat × Nat) :=
  (List.range s.answers).flatMap fun a =>
    (List.range 3).map fun t => (s.padPlace a t, 3 * a + t)

def places (s : IndexShape) : Vector (Nat × Nat) (padList s).length :=
  Vector.ofFn fun j => (padList s)[j.val]

abbrev Input (s : IndexShape) := Rec s.v s.cubeBits s.rows (padList s).length

def circuit (s : IndexShape) (answer : Nat) : FormalAssertion (F P) (Input s) :=
  recGammaCircuit s.v s.cubeBits s.rows (padList s).length (places s) answer

@[circuit_norm] theorem circuit_requirements (s : IndexShape) (answer : Nat) :
    (circuit s answer).channelsWithRequirements = [] := rfl

@[circuit_norm] theorem circuit_guarantees (s : IndexShape) (answer : Nat) :
    (circuit s answer).channelsWithGuarantees = [] := rfl

/-- Only decoded input bindings and lookup existence; no computed arithmetic is assumed. -/
structure Bindings (s : IndexShape) (seed : SampleSeed) (answer : Nat)
    (gamma : List E) (record : Array E) (x : Input s (F P)) : Prop where
  gammaLength : gamma.length = s.v
  weightPoints : ∀ j : Fin s.rows, PointBinding x.weights[j].z gamma
  seedPoints : ∀ j : Fin (padList s).length, PointBinding x.entries[j].z seed.z
  betas : ∀ j : Fin (padList s).length, toE x.pads[j].beta = readE seed.beta
  answers : ∀ j : Fin s.rows, ∃ e, record[j.val * s.answers + answer]? = some e ∧
    toE x.sum.m[j] = readE e

theorem ok_madd (a b c : E) : OnBytes.okE (OnBytes.maddE a b c) = true := by
  rw [OnBytes.okE_triple, OnBytes.maddE_triple]
  simp only [Fmt.Fld.okE, Fmt.Fld.addE, Fmt.Fld.ok_add, Bool.and_self]

theorem foldM_steps {A B : Type} (f : B → A → Option B) (xs : List A) (a : Nat → B)
    (h : ∀ j (hj : j < xs.length), f (a j) xs[j] = some (a (j + 1))) :
    xs.foldlM f (a 0) = some (a xs.length) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have hz : f (a 0) x = some (a 1) := h 0 (by simp)
    simp only [List.foldlM_cons, Option.bind_eq_bind, hz, Option.bind_some]
    apply ih (fun j => a (j + 1))
    intro j hj
    simpa only [List.getElem_cons_succ, Nat.add_assoc] using
      h (j + 1) (by simpa using hj)

theorem record_sum (s : IndexShape) (seed : SampleSeed) (answer : Nat)
    (gamma : List E) (record : Array E) (x : Input s (F P))
    (hb : Bindings s seed answer gamma record x) (hs : Spec (places s) answer x) :
    (List.range s.rows).foldlM (fun a r => do
      pure (OnBytes.maddE a (← (OnBytes.eqTable gamma)[r]?)
        (← record[r * s.answers + answer]?))) OnBytes.zeroE = some (word x.sum.sums[s.rows]) := by
  let acc (j : Nat) := word (x.sum.sums.toList.getD j ⟨0, 0, 0⟩)
  have ha (j : Nat) (hj : j ≤ s.rows) : acc j = word x.sum.sums[j] := by simp [acc, hj]
  have h0 : acc 0 = OnBytes.zeroE := by
    rw [ha 0 (Nat.zero_le _)]
    exact word_of_read _ _ rfl (hs.2.1.1.trans OnBytes.Slice.readE_zero.symm)
  have hstep : ∀ j (hj : j < (List.range s.rows).length),
      (do pure (OnBytes.maddE (acc j) (← (OnBytes.eqTable gamma)[(List.range s.rows)[j]]?)
        (← record[(List.range s.rows)[j] * s.answers + answer]?))) = some (acc (j + 1)) := by
    intro j hj
    have hj' : j < s.rows := by simpa using hj
    have hw : j < (OnBytes.eqTable gamma).size := by
      simpa [OnBytes.Slice.size_eqTable, hb.gammaLength, OnBytes.Params.IndexShape.rows] using hj'
    obtain ⟨y, hy, hmy⟩ := hb.answers ⟨j, hj'⟩
    simp only [List.getElem_range, Array.getElem?_eq_getElem hw,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, hy]
    apply congrArg some
    symm
    rw [ha _ (by omega)]
    apply word_of_read _ _ (ok_madd _ _ _)
    have hh := hs.2.1.2 ⟨j, hj'⟩
    change toE x.sum.sums[j + 1] = toE x.sum.sums[j] + toE x.sum.c[j] * toE x.sum.m[j] at hh
    have he := eq_weight (hs.1 ⟨j, hj'⟩).1 (hb.weightPoints ⟨j, hj'⟩) hj'
    rw [(hs.1 ⟨j, hj'⟩).2] at he
    have he' : toE x.sum.c[j] = readE (OnBytes.eqTable gamma)[j] := by
      simpa [OnBytes.Slice.readV, hw] using he
    rw [OnBytes.Slice.readE_maddE, ha j (by omega), read_word, hh, he']
    exact congrArg (fun b => toE x.sum.sums[j] + readE (OnBytes.eqTable gamma)[j] * b) hmy
  have h := foldM_steps (fun a r => do
    pure (OnBytes.maddE a (← (OnBytes.eqTable gamma)[r]?)
      (← record[r * s.answers + answer]?))) (List.range s.rows) acc hstep
  simpa only [List.length_range, h0, ha s.rows (Nat.le_refl _)] using h

def correction (seed : SampleSeed) (answer a t : Nat) (s : IndexShape) : E :=
  OnBytes.subE (if a == answer then OnBytes.mulE seed.beta (OnBytes.thetaE t) else OnBytes.zeroE)
    ((Tensor.eq seed.z).entry (s.padPlace a t))

theorem pad_result (s : IndexShape) (seed : SampleSeed) (answer : Nat)
    (gamma : List E) (record : Array E) (x : Input s (F P))
    (hb : Bindings s seed answer gamma record x) (hs : Spec (places s) answer x)
    (j : Fin (padList s).length) :
    toE x.pads[j].coeff =
      readE (OnBytes.subE
        (if (places s)[j].2 / 3 == answer then
          OnBytes.mulE seed.beta (OnBytes.thetaE ((places s)[j].2 % 3)) else OnBytes.zeroE)
        ((Tensor.eq seed.z).entry (places s)[j].1)) := by
  have he := eq_tensor (hs.2.2 j).1 (hb.seedPoints j)
  rw [(hs.2.2 j).2.2] at he
  rw [(hs.2.2 j).2.1, hb.betas j, he, OnBytes.Slice.readE_sub]
  split <;> simp [toE_cells, OnBytes.Slice.readE_mul, OnBytes.Slice.readE_zero]

/-- The original compact row recipe, with the circuit's constrained sum as target. -/
def row (s : IndexShape) (seed : SampleSeed) (answer : Nat) (u : FoldedRow)
    (tensors : List Tensor) (target : E) : Row :=
  { ((List.range s.answers).flatMap fun a => (List.range 3).map fun t => (a, t)).foldl
      (fun (r : Row) a => r.addUnit u.oracle .main (u.lay.index (s.padPlace a.1 a.2))
        (correction seed answer a.1 a.2 s)) (u.addAll {} tensors) with target := target }

theorem recGamma_of_spec (s : IndexShape) (seed : SampleSeed) (answer : Nat)
    (gamma : List E) (record : Array E) (u : FoldedRow) (x : Input s (F P))
    (tensors : List Tensor)
    (ht : OnBytes.tensorBelow (Tensor.eq seed.z) 0 s.cubeBits s.code.ell = some tensors)
    (hb : Bindings s seed answer gamma record x) (hs : Spec (places s) answer x) :
    Desc.K14.recGamma s seed answer (OnBytes.eqTable gamma) record u =
      some (row s seed answer u tensors (word x.sum.sums[s.rows])) := by
  simp only [Desc.K14.recGamma, ht, record_sum s seed answer gamma record x hb hs]
  rfl

/-- Reusable by K15 with either table's seed, record and folded-row layout. -/
theorem soundness_recGamma (s : IndexShape) (seed : SampleSeed) (answer : Nat)
    (gamma : List E) (record : Array E) (u : FoldedRow) (tensors : List Tensor)
    (ht : OnBytes.tensorBelow (Tensor.eq seed.z) 0 s.cubeBits s.code.ell = some tensors) :
    FormalAssertion.Soundness (F P) (main s.v s.cubeBits s.rows (padList s).length (places s) answer)
      (Bindings s seed answer gamma record)
      (fun x => Desc.K14.recGamma s seed answer (OnBytes.eqTable gamma) record u =
        some (row s seed answer u tensors (word x.sum.sums[s.rows]))) := by
  intro offset env inputVar input hi hb hh
  obtain ⟨hs, hr⟩ := soundness s.v s.cubeBits s.rows (padList s).length (places s) answer
    offset env inputVar input hi trivial hh
  exact ⟨recGamma_of_spec s seed answer gamma record u input tensors ht hb hs, hr⟩

def batchRawMain (v k n m q : Nat) (ps : Vector (Nat × Nat) m)
    (x : Var (ProvableVector (Rec v k n m) q) (F P)) : Circuit (F P) Unit :=
  Circuit.forEach (Vector.ofFn fun j : Fin q => (j.val, x[j])) fun a =>
    recGammaCircuit v k n m ps a.1 a.2

instance batchRawElaborated (v k n m q : Nat) (ps : Vector (Nat × Nat) m) :
    ElaboratedCircuit (F P) (ProvableVector (Rec v k n m) q) unit
      (batchRawMain v k n m q ps) := by
  elaborate_circuit_with {
    localLength _ := 0
    output _ _ := ()
    channelsWithGuarantees := []
  }

def BatchRawSpec {v k n m q : Nat} (ps : Vector (Nat × Nat) m)
    (x : ProvableVector (Rec v k n m) q (F P)) : Prop :=
  ∀ j : Fin q, Spec ps j.val x[j]

theorem batchRaw_soundness (v k n m q : Nat) (ps : Vector (Nat × Nat) m) :
    FormalAssertion.Soundness (F P) (batchRawMain v k n m q ps)
      (fun _ => True) (BatchRawSpec ps) := by
  circuit_proof_start [batchRawMain, recGammaCircuit]
  intro j
  have e := eval_at env _ _ h_input j
  simp only [Fin.getElem_fin] at e
  have h := h_holds j
  simpa only [e, Fin.getElem_fin] using h

theorem batchRaw_completeness (v k n m q : Nat) (ps : Vector (Nat × Nat) m) :
    FormalAssertion.Completeness (F P) (batchRawMain v k n m q ps)
      (fun _ => True) (BatchRawSpec ps) := by
  circuit_proof_start [batchRawMain, recGammaCircuit]
  intro j
  have e := eval_at env.toEnvironment _ _ h_input j
  simp only [Fin.getElem_fin] at e
  simpa only [e, Fin.getElem_fin] using h_spec j

def batchRawCircuit (v k n m q : Nat) (ps : Vector (Nat × Nat) m) :
    FormalAssertion (F P) (ProvableVector (Rec v k n m) q) where
  main := batchRawMain v k n m q ps
  Spec := BatchRawSpec ps
  soundness := batchRaw_soundness v k n m q ps
  completeness := batchRaw_completeness v k n m q ps

def batchMain (s : IndexShape) (n : Nat) :=
  batchRawMain s.v s.cubeBits s.rows (padList s).length n (places s)

instance batchElaborated (s : IndexShape) (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector (Input s) n) unit (batchMain s n) :=
  batchRawElaborated _ _ _ _ _ _

def BatchSpec {s : IndexShape} {n : Nat} (x : ProvableVector (Input s) n (F P)) : Prop :=
  BatchRawSpec (places s) x

theorem batch_soundness (s : IndexShape) (n : Nat) :
    FormalAssertion.Soundness (F P) (batchMain s n) (fun _ => True) BatchSpec :=
  batchRaw_soundness _ _ _ _ _ _

theorem batch_completeness (s : IndexShape) (n : Nat) :
    FormalAssertion.Completeness (F P) (batchMain s n) (fun _ => True) BatchSpec :=
  batchRaw_completeness _ _ _ _ _ _

/-- All answers in their original order; this is the arithmetic circuit for `laysRec`. -/
def laysRecCircuit (s : IndexShape) (n : Nat) :
    FormalAssertion (F P) (ProvableVector (Input s) n) :=
  batchRawCircuit s.v s.cubeBits s.rows (padList s).length n (places s)

def appendRows (g : Nat) (rows : List Row) (d : Desc.K14.St) : Desc.K14.St :=
  rows.foldl (fun d r => { d with st := OnBytes.Slice.withRow d.st g r }) d

/-- The real row guards, at each successive statement (including the no-pad test). -/
def RowsReady (g : Nat) : List Row → Desc.K14.St → Prop
  | [], _ => True
  | r :: rs, d => Ground.ok (Ground.rowL d.st g r) = true ∧
      RowsReady g rs { d with st := OnBytes.Slice.withRow d.st g r }

theorem addRowsFrom_eq (g : Nat) (rs : List Row) (d : Desc.K14.St) (h : RowsReady g rs d) :
    Ground.addRowsFrom g rs d = some (appendRows g rs d) := by
  induction rs generalizing d with
  | nil => rfl
  | cons r rs ih =>
    simp only [RowsReady] at h
    simp only [Ground.addRowsFrom, Ground.addRowP, h.1, if_true, Option.bind_some]
    exact ih _ h.2

theorem mapM_eq_map {A B : Type} (xs : List A) (f : A → Option B) (g : A → B)
    (h : ∀ a ∈ xs, f a = some (g a)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp), List.map_cons]
    rw [ih (fun a ha => h a (by simp [ha]))]
    rfl

/-- The exact named executable, with its join and all row insertions. `tensors`
is the upstream compact recipe; `RowsReady` is deliberately not assumed to be
an arithmetic result of the circuit. The caller must prove these state guards. -/
theorem laysRec_of_spec (p : Desc.Plain.Par) (d : Desc.K14.St)
    (rs : List Fmt.RoundView)
    (x : Nat → Input p.S.fold.index (F P)) (tensors : Nat → List Tensor)
    (g : OnBytes.Group)
    (hl : Ground.ok (Desc.K14.laysRecL p d.loc) = true)
    (hg : d.st.groups[d.loc.gU]? = some g)
    (hj : Ground.ok (Ground.joinL d.st d.loc.gU d.loc.oU.oracle false) = true)
    (ht : ∀ a ∈ d.loc.key.seeds.zipIdx,
      OnBytes.tensorBelow (Tensor.eq a.1.z) 0 p.S.fold.index.cubeBits p.S.fold.index.code.ell =
        some (tensors a.2))
    (hb : ∀ a ∈ d.loc.key.seeds.zipIdx,
      Bindings p.S.fold.index a.1 a.2 (Desc.K14.gamma p.S d.loc) d.loc.key.record (x a.2))
    (hs : ∀ a ∈ d.loc.key.seeds.zipIdx, Spec (places p.S.fold.index) a.2 (x a.2))
    (hr : Ground.ok (Ground.rowsL
      (OnBytes.Slice.withMessageInGroup d.st d.loc.gU d.loc.oU.oracle false g) d.loc.gU) = true)
    (hrows : RowsReady d.loc.gU
      (d.loc.key.seeds.zipIdx.map fun a => row p.S.fold.index a.1 a.2 d.loc.oU
        (tensors a.2) (word (x a.2).sum.sums[p.S.fold.index.rows]))
      { d with st := OnBytes.Slice.withMessageInGroup d.st d.loc.gU d.loc.oU.oracle false g }) :
    Desc.K14.laysRec p d rs = some (appendRows d.loc.gU
      (d.loc.key.seeds.zipIdx.map fun a => row p.S.fold.index a.1 a.2 d.loc.oU
        (tensors a.2) (word (x a.2).sum.sums[p.S.fold.index.rows]))
      { d with st := OnBytes.Slice.withMessageInGroup d.st d.loc.gU d.loc.oU.oracle false g }) := by
  have hm := mapM_eq_map d.loc.key.seeds.zipIdx
    (fun a => Desc.K14.recGamma p.S.fold.index a.1 a.2 (Desc.K14.weights p.S d.loc)
      d.loc.key.record d.loc.oU)
    (fun a => row p.S.fold.index a.1 a.2 d.loc.oU (tensors a.2)
      (word (x a.2).sum.sums[p.S.fold.index.rows]))
    (fun a ha => recGamma_of_spec _ _ _ _ _ _ _ _ (ht a ha) (hb a ha) (hs a ha))
  simp only [Desc.K14.laysRec, hl, guard, pure, bind, Option.bind, Ground.joinP, hj,
    if_true, hg, Option.map_some, hm, Ground.addRowsP, hr]
  exact addRowsFrom_eq _ _ _ hrows

def rowsFor (p : Desc.Plain.Par) (d : Desc.K14.St)
    (x : Nat → Input p.S.fold.index (F P)) (tensors : Nat → List Tensor) : List Row :=
  d.loc.key.seeds.zipIdx.map fun a => row p.S.fold.index a.1 a.2 d.loc.oU
    (tensors a.2) (word (x a.2).sum.sums[p.S.fold.index.rows])

def joined (d : Desc.K14.St) (g : OnBytes.Group) : Desc.K14.St :=
  { d with st := OnBytes.Slice.withMessageInGroup d.st d.loc.gU d.loc.oU.oracle false g }

/-- State/layout obligations of the enclosing block. These are the named upstream
checks, not assumptions that `recGamma` or `laysRec` already succeeded. -/
structure Context (p : Desc.Plain.Par) (d : Desc.K14.St)
    (x : Nat → Input p.S.fold.index (F P)) (tensors : Nat → List Tensor)
    (g : OnBytes.Group) : Prop where
  key : Ground.ok (Desc.K14.laysRecL p d.loc) = true
  group : d.st.groups[d.loc.gU]? = some g
  join : Ground.ok (Ground.joinL d.st d.loc.gU d.loc.oU.oracle false) = true
  slices : ∀ a ∈ d.loc.key.seeds.zipIdx,
    OnBytes.tensorBelow (Tensor.eq a.1.z) 0 p.S.fold.index.cubeBits p.S.fold.index.code.ell =
      some (tensors a.2)
  bindings : ∀ a ∈ d.loc.key.seeds.zipIdx,
    Bindings p.S.fold.index a.1 a.2 (Desc.K14.gamma p.S d.loc) d.loc.key.record (x a.2)
  rows : Ground.ok (Ground.rowsL (joined d g).st d.loc.gU) = true
  eachRow : RowsReady d.loc.gU (rowsFor p d x tensors) (joined d g)

/-- Constraint-level refinement of the complete roundless block. Every seed is
checked by the batch assertion in its original order, including the empty batch. -/
theorem soundness_laysRec (p : Desc.Plain.Par) (d : Desc.K14.St) (rs : List Fmt.RoundView)
    (x : Nat → Input p.S.fold.index (F P)) (tensors : Nat → List Tensor)
    (g : OnBytes.Group) (hc : Context p d x tensors g) :
    FormalAssertion.Soundness (F P) (batchMain p.S.fold.index d.loc.key.seeds.length)
      (fun xs => xs = Vector.ofFn (fun j : Fin d.loc.key.seeds.length => x j.val))
      (fun _ => Desc.K14.laysRec p d rs =
        some (appendRows d.loc.gU (rowsFor p d x tensors) (joined d g))) := by
  intro offset env inputVar input hi ha hh
  obtain ⟨hs, hr⟩ := batch_soundness p.S.fold.index d.loc.key.seeds.length
    offset env inputVar input hi trivial hh
  refine ⟨?_, hr⟩
  apply laysRec_of_spec p d rs x tensors g hc.key hc.group hc.join hc.slices hc.bindings
    _ hc.rows hc.eachRow
  intro a ha'
  have hi' : a.2 < d.loc.key.seeds.length :=
    (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 ha')).1
  have h := hs ⟨a.2, hi'⟩
  simpa [ha, BatchSpec] using h

end FlashVerify.Lane.Prox.K14LaysRec

#print axioms FlashVerify.Lane.Prox.K14LaysRec.read_word
#print axioms FlashVerify.Lane.Prox.K14LaysRec.word_of_read
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_factor
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_result
#print axioms FlashVerify.Lane.Prox.K14LaysRec.point_binding_read
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_tensor
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eq_weight
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.padCore_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.padCore_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_at
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.ok_madd
#print axioms FlashVerify.Lane.Prox.K14LaysRec.foldM_steps
#print axioms FlashVerify.Lane.Prox.K14LaysRec.record_sum
#print axioms FlashVerify.Lane.Prox.K14LaysRec.pad_result
#print axioms FlashVerify.Lane.Prox.K14LaysRec.recGamma_of_spec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness_recGamma
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batch_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batchRaw_soundness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batchRaw_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.batch_completeness
#print axioms FlashVerify.Lane.Prox.K14LaysRec.addRowsFrom_eq
#print axioms FlashVerify.Lane.Prox.K14LaysRec.mapM_eq_map
#print axioms FlashVerify.Lane.Prox.K14LaysRec.laysRec_of_spec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.soundness_laysRec
#print axioms FlashVerify.Lane.Prox.K14LaysRec.toE_cells
#print axioms FlashVerify.Lane.Prox.K14LaysRec.eval_product
#print axioms FlashVerify.Lane.Prox.K14LaysRec.circuit_requirements
#print axioms FlashVerify.Lane.Prox.K14LaysRec.circuit_guarantees
