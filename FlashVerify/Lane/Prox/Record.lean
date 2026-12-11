import FlashVerify.Lane.Prox.PartState
import Clean.Gadgets.IsZeroField

/-!
# PX-R record arithmetic

The single-entry step below computes the actual matching and addition in
`Row.coefficient`, from record cells. It has no supplied check bit or supplied
coefficient evaluation. This is a building block: the tensor/run/form folds,
the eight-clause row assertion, and the front assertion are not yet composed.
-/

namespace FlashVerify.Lane.Prox.Record

open FlashVerify.E3 PartState

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def enc (x : Cb.Gl.E) : OnBytes.E := OnBytes.E.ofTriple (OnBytes.Slice.ofE x)

theorem enc_add (x y : Cb.Gl.E) :
    enc (x + y) = OnBytes.addE (enc x) (enc y) := by
  apply OnBytes.triple_inj
  exact (ofE_add x y).trans (OnBytes.addE_triple (enc x) (enc y)).symm

theorem enc_zero : enc 0 = OnBytes.zeroE := by
  rfl

theorem enc_inj {x y : Cb.Gl.E} (h : enc x = enc y) : x = y := by
  have ht := congrArg (fun e : OnBytes.E => OnBytes.Slice.toE e.triple) h
  change OnBytes.Slice.toE (OnBytes.Slice.ofE x) =
    OnBytes.Slice.toE (OnBytes.Slice.ofE y) at ht
  simpa only [OnBytes.Slice.toE_ofE] using ht

theorem allZero_enc (x : Cb.Gl.E) :
    VerifiableInference.Desc.Own.allZero (enc x) = true ↔ x = 0 := by
  have hz (e : OnBytes.E) :
      VerifiableInference.Desc.Own.allZero e = true ↔ e = OnBytes.zeroE := by
    simp only [VerifiableInference.Desc.Own.allZero, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      apply OnBytes.triple_inj
      exact Prod.ext h0 (Prod.ext h1 h2)
    · intro h
      subst e
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  rw [hz, ← enc_zero]
  exact ⟨enc_inj, congrArg enc⟩

/-- Raw-word zero is sound here because `element` constructs canonical words,
not because the caller assumes the result of `Row.coefficient` is canonical. -/
def zeroMain (i : Var Ext (F P)) : Circuit (F P) Unit := do
  i.c0 === 0
  i.c1 === 0
  i.c2 === 0

instance zeroElaborated : ElaboratedCircuit (F P) Ext unit zeroMain := by
  elaborate_circuit

theorem zero_soundness : FormalAssertion.Soundness (F P) zeroMain (fun _ => True)
    (fun i => VerifiableInference.Desc.Own.allZero (element i) = true) := by
  circuit_proof_start [zeroMain]
  apply (allZero_enc _).2
  apply Code.Cubic.ext
  · exact h_holds.1
  · exact h_holds.2.1
  · exact h_holds.2.2

theorem zero_completeness : FormalAssertion.Completeness (F P) zeroMain (fun _ => True)
    (fun i => VerifiableInference.Desc.Own.allZero (element i) = true) := by
  circuit_proof_start [zeroMain]
  have h := (allZero_enc _).1 h_spec
  exact ⟨congrArg Code.Cubic.c0 h, congrArg Code.Cubic.c1 h, congrArg Code.Cubic.c2 h⟩

def zero : FormalAssertion (F P) Ext where
  main := zeroMain
  Spec i := VerifiableInference.Desc.Own.allZero (element i) = true
  soundness := zero_soundness
  completeness := zero_completeness

structure SingleStep (F : Type) where
  oracle : F
  part : F
  index : F
  term : SingleCells F
  acc : Ext F
deriving ProvableStruct

def singleMain (i : Var SingleStep (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let sameOracle ← Gadgets.IsZeroField.circuit (i.term.oracle - i.oracle)
  let sameIndex ← Gadgets.IsZeroField.circuit (i.term.index - i.index)
  let termMask ← Gadgets.IsZeroField.circuit (i.term.part - 1)
  let queryMask ← Gadgets.IsZeroField.circuit (i.part - 1)
  let samePart ← Gadgets.IsZeroField.circuit (termMask - queryMask)
  let first <== sameOracle * sameIndex
  let selected <== first * samePart
  witnessEq ⟨i.acc.c0 + selected * i.term.coeff.c0,
    i.acc.c1 + selected * i.term.coeff.c1, i.acc.c2 + selected * i.term.coeff.c2⟩

instance singleElaborated : ElaboratedCircuit (F P) SingleStep Ext singleMain := by
  elaborate_circuit

/-- Exactly the single-entry fold body in upstream `Row.coefficient`. -/
def singleSpec (i : SingleStep (F P)) (o : Ext (F P)) : Prop :=
  element o =
    if (singleAbs i.term).oracle == i.oracle.val &&
        (singleAbs i.term).part == part i.part &&
        (singleAbs i.term).index == i.index.val then
      OnBytes.addE (element i.acc) (singleAbs i.term).coeff
    else element i.acc

theorem val_eq_iff (a b : F P) : a.val = b.val ↔ a = b :=
  ⟨fun h => ZMod.val_injective P h, congrArg ZMod.val⟩

theorem single_value (i : SingleStep (F P)) (o : Ext (F P))
    (h : toE o = toE i.acc +
      (if i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
          i.term.index = i.index then toE i.term.coeff else 0)) : singleSpec i o := by
  unfold singleSpec singleAbs
  simp only [Bool.and_eq_true, beq_iff_eq, val_eq_iff]
  by_cases hm : i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
      i.term.index = i.index
  · rw [if_pos hm] at h
    rw [if_pos ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩]
    change enc (toE o) = OnBytes.addE (enc (toE i.acc)) (enc (toE i.term.coeff))
    rw [h, enc_add]
  · rw [if_neg hm, add_zero] at h
    rw [if_neg (fun hh => hm ⟨hh.1.1, hh.1.2, hh.2⟩)]
    exact congrArg enc h

theorem single_soundness : Soundness (F P) singleMain (fun _ => True) singleSpec := by
  circuit_proof_start [singleMain, Gadgets.IsZeroField.circuit, witnessEq]
  apply single_value
  obtain ⟨ho, hi, ht, hq, hp, hf, hm, h0, h1, h2⟩ := h_holds
  simp only [sub_eq_zero] at ho hi ht hq hp
  rw [ho, hi] at hf
  rw [ht, hq] at hp
  rw [hf, hp] at hm
  rw [hm] at h0 h1 h2
  by_cases horacle : input_term_oracle = input_oracle <;>
    by_cases hindex : input_term_index = input_index <;>
    by_cases hterm : input_term_part = 1 <;>
    by_cases hquery : input_part = 1 <;>
    apply Code.Cubic.ext <;>
    simp_all [toE, part]

theorem single_completeness : Completeness (F P) singleMain (fun _ => True) := by
  circuit_proof_start [singleMain, Gadgets.IsZeroField.circuit, witnessEq]
  simp_all

def single : FormalCircuit (F P) SingleStep Ext where
  main := singleMain
  Spec := singleSpec
  soundness := single_soundness
  completeness := single_completeness

theorem single_localLength (i : Var SingleStep (F P)) : (singleMain i).localLength = 15 := rfl

structure SingleCheck (F : Type) where
  step : SingleStep F
  next : Ext F
deriving ProvableStruct

def singleCheckMain (i : Var SingleCheck (F P)) : Circuit (F P) Unit := do
  let o ← single i.step
  o.c0 === i.next.c0
  o.c1 === i.next.c1
  o.c2 === i.next.c2

instance singleCheckElaborated : ElaboratedCircuit (F P) SingleCheck unit singleCheckMain := by
  elaborate_circuit

theorem singleCheck_soundness : FormalAssertion.Soundness (F P) singleCheckMain (fun _ => True)
    (fun i => singleSpec i.step i.next) := by
  circuit_proof_start [singleCheckMain, single]
  obtain ⟨hs, h0, h1, h2⟩ := h_holds
  simpa only [singleSpec, element, toE, h0, h1, h2] using hs

theorem singleCheck_completeness :
    FormalAssertion.Completeness (F P) singleCheckMain (fun _ => True)
      (fun i => singleSpec i.step i.next) := by
  circuit_proof_start [singleCheckMain, single]
  have he := enc_inj (h_env.trans h_spec.symm)
  exact ⟨congrArg Code.Cubic.c0 he, congrArg Code.Cubic.c1 he, congrArg Code.Cubic.c2 he⟩

def singleCheck : FormalAssertion (F P) SingleCheck where
  main := singleCheckMain
  Spec i := singleSpec i.step i.next
  soundness := singleCheck_soundness
  completeness := singleCheck_completeness

/-- A complete trace of the single-entry fold. All accumulator entries are
constrained; there is no hypothesis binding an output to `Row.coefficient`. -/
structure SinglesRaw (n s : Nat) (F : Type) where
  oracle : F
  part : F
  index : F
  terms : Vector (SingleCells F) n
  acc : Vector (Ext F) s
deriving ProvableStruct

abbrev Singles (n : Nat) := SinglesRaw n (n + 1)

def singlesSteps {n : Nat} {F : Type} (i : Singles n F) : Vector (SingleCheck F) n :=
  Vector.ofFn fun k : Fin n =>
    ⟨⟨i.oracle, i.part, i.index, i.terms[k], i.acc[k.val]⟩, i.acc[k.val + 1]⟩

def singlesMain (n : Nat) (i : Var (Singles n) (F P)) : Circuit (F P) Unit := do
  zero i.acc[0]
  Circuit.forEach (singlesSteps i) fun s => singleCheck s

instance singlesElaborated (n : Nat) :
    ElaboratedCircuit (F P) (Singles n) unit (singlesMain n) := by
  elaborate_circuit

def singlesSpec {n : Nat} (i : Singles n (F P)) : Prop :=
  VerifiableInference.Desc.Own.allZero (element i.acc[0]) = true ∧
  ∀ k : Fin n, singleSpec (singlesSteps i)[k].step (singlesSteps i)[k].next

theorem singles_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (singlesMain n) (fun _ => True) singlesSpec := by
  circuit_proof_start [singlesMain, zero, singleCheck, singlesSteps]
  obtain ⟨ho, hp, hi, ht, ha⟩ := h_input
  constructor
  · simpa only [← ha, eval_vector, Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
      using h_holds.1
  · intro k
    have hk := h_holds.2 k
    simpa only [singlesSteps, Fin.getElem_fin, Vector.getElem_ofFn, ← ht, ← ha, eval_vector,
      Vector.getElem_map, ← ProvableStruct.eval_eq_eval, ho, hp, hi] using hk

theorem singles_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (singlesMain n) (fun _ => True) singlesSpec := by
  circuit_proof_start [singlesMain, zero, singleCheck, singlesSteps]
  obtain ⟨ho, hp, hi, ht, ha⟩ := h_input
  constructor
  · simpa only [← ha, eval_vector, Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
      using h_spec.1
  · intro k
    have hk := h_spec.2 k
    simpa only [singlesSteps, Fin.getElem_fin, Vector.getElem_ofFn, ← ht, ← ha, eval_vector,
      Vector.getElem_map, ← ProvableStruct.eval_eq_eval, ho, hp, hi] using hk

def singles (n : Nat) : FormalAssertion (F P) (Singles n) where
  main := singlesMain n
  Spec := singlesSpec
  soundness := singles_soundness n
  completeness := singles_completeness n

/-- The exact upstream row covered by the single-entry scan. Other row kinds
must compose their own folds before this lemma can be extended to full rowL. -/
def singlesRow {n : Nat} (i : Singles n (F P)) : OnBytes.Row where
  units := i.terms.toArray.map singleAbs

theorem singles_coefficient {n : Nat} (i : Singles n (F P)) (h : singlesSpec i) :
    element i.acc[n] = (singlesRow i).coefficient i.oracle.val (part i.part) i.index.val := by
  let step := fun (s : OnBytes.E) (u : SingleCells (F P)) =>
    if (singleAbs u).oracle == i.oracle.val && (singleAbs u).part == part i.part &&
        (singleAbs u).index == i.index.val then OnBytes.addE s (element u.coeff) else s
  have foldPrefix : ∀ k (hk : k ≤ n),
      (i.terms.toList.take k).foldl step OnBytes.zeroE = element i.acc[k] := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz := (allZero_enc _).1 h.1
      change OnBytes.zeroE = enc (toE i.acc[0])
      rw [hz, enc_zero]
    | succ k ih =>
      intro hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using (show k < n by omega)),
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simpa only [singleSpec, singlesSteps, Fin.getElem_fin, Vector.getElem_ofFn,
        Vector.getElem_toList, singleAbs, step] using (h.2 ⟨k, by omega⟩).symm
  have hp := foldPrefix n (Nat.le_refl _)
  rw [show i.terms.toList.take n = i.terms.toList by simp] at hp
  rw [← hp]
  simp only [singlesRow, OnBytes.Row.coefficient, Array.foldl_empty, Array.foldl_map]
  exact Array.foldl_toList step

/-- No supplied pad-evaluation equality: the trace itself computes this value.
This theorem is deliberately restricted to `singlesRow`, not a full rowL claim. -/
theorem singles_pad_zero {n : Nat} (i : Singles n (F P)) (h : singlesSpec i)
    (hz : VerifiableInference.Desc.Own.allZero (element i.acc[n]) = true) :
    VerifiableInference.Desc.Own.allZero
      ((singlesRow i).coefficient i.oracle.val (part i.part) i.index.val) = true := by
  rw [← singles_coefficient i h]
  exact hz

def singlesPadMain (n : Nat) (i : Var (Singles n) (F P)) : Circuit (F P) Unit := do
  singles n i
  zero i.acc[n]

instance singlesPadElaborated (n : Nat) :
    ElaboratedCircuit (F P) (Singles n) unit (singlesPadMain n) := by
  elaborate_circuit

def singlesPadSpec {n : Nat} (i : Singles n (F P)) : Prop :=
  singlesSpec i ∧ VerifiableInference.Desc.Own.allZero
    ((singlesRow i).coefficient i.oracle.val (part i.part) i.index.val) = true

theorem singlesPad_soundness (n : Nat) :
    FormalAssertion.Soundness (F P) (singlesPadMain n) (fun _ => True) singlesPadSpec := by
  circuit_proof_start [singlesPadMain, singles, zero]
  obtain ⟨ho, hp, hi, ht, ha⟩ := h_input
  obtain ⟨hs, hz⟩ := h_holds
  have hs' : singlesSpec ⟨input_oracle, input_part, input_index, input_terms, input_acc⟩ := hs
  refine ⟨hs', singles_pad_zero _ hs' ?_⟩
  simpa only [← ha, eval_vector, Vector.getElem_map, ← ProvableStruct.eval_eq_eval] using hz

theorem singlesPad_completeness (n : Nat) :
    FormalAssertion.Completeness (F P) (singlesPadMain n) (fun _ => True) singlesPadSpec := by
  circuit_proof_start [singlesPadMain, singles, zero]
  obtain ⟨ho, hp, hi, ht, ha⟩ := h_input
  refine ⟨h_spec.1, ?_⟩
  have hz := h_spec.2
  rw [← singles_coefficient _ h_spec.1] at hz
  simpa only [← ha, eval_vector, Vector.getElem_map, ← ProvableStruct.eval_eq_eval] using hz

def singlesPad (n : Nat) : FormalAssertion (F P) (Singles n) where
  main := singlesPadMain n
  Spec := singlesPadSpec
  soundness := singlesPad_soundness n
  completeness := singlesPad_completeness n

/-- Deterministic witness for one entry, with exactly the decoded matching rule. -/
def singleNext (i : SingleStep (F P)) : Ext (F P) :=
  if i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
      i.term.index = i.index then
    ⟨i.acc.c0 + i.term.coeff.c0, i.acc.c1 + i.term.coeff.c1,
      i.acc.c2 + i.term.coeff.c2⟩
  else i.acc

theorem singleNext_spec (i : SingleStep (F P)) : singleSpec i (singleNext i) := by
  apply single_value
  by_cases h : i.term.oracle = i.oracle ∧ part i.term.part = part i.part ∧
      i.term.index = i.index
  · simp only [singleNext, if_pos h]
    rfl
  · simp only [singleNext, if_neg h, add_zero]

/-- Construct all intermediate accumulators, including empty and repeated entries. -/
def singlesAcc {n : Nat} (oracle tag index : F P) (terms : Vector (SingleCells (F P)) n) :
    Nat → Ext (F P)
  | 0 => ⟨0, 0, 0⟩
  | k + 1 => if hk : k < n then
      singleNext ⟨oracle, tag, index, terms[k], singlesAcc oracle tag index terms k⟩
    else singlesAcc oracle tag index terms k

def singlesWitness {n : Nat} (oracle tag index : F P)
    (terms : Vector (SingleCells (F P)) n) : Singles n (F P) :=
  ⟨oracle, tag, index, terms, Vector.ofFn fun k => singlesAcc oracle tag index terms k.val⟩

theorem singlesWitness_spec {n : Nat} (oracle tag index : F P)
    (terms : Vector (SingleCells (F P)) n) :
    singlesSpec (singlesWitness oracle tag index terms) := by
  constructor
  · apply (allZero_enc _).2
    simpa only [singlesWitness, Vector.getElem_ofFn, singlesAcc] using
      (show toE (⟨0, 0, 0⟩ : Ext (F P)) = 0 from rfl)
  · intro k
    simp only [singlesSteps, Fin.getElem_fin, Vector.getElem_ofFn, singlesWitness]
    change singleSpec ⟨oracle, tag, index, terms[k], singlesAcc oracle tag index terms k.val⟩
      (singlesAcc oracle tag index terms (k.val + 1))
    rw [singlesAcc, dif_pos k.isLt]
    exact singleNext_spec _

/-- Upstream acceptance suffices to construct an accepting trace; no trace or
pad-evaluation equality is an additional input hypothesis. -/
theorem singlesPad_witness {n : Nat} (oracle tag index : F P)
    (terms : Vector (SingleCells (F P)) n)
    (h : VerifiableInference.Desc.Own.allZero
      (({ units := terms.toArray.map singleAbs } : OnBytes.Row).coefficient
        oracle.val (part tag) index.val) = true) :
    singlesPadSpec (singlesWitness oracle tag index terms) :=
  ⟨singlesWitness_spec oracle tag index terms, h⟩

theorem singlesPad_acceptance_iff {n : Nat} (oracle tag index : F P)
    (terms : Vector (SingleCells (F P)) n) :
    (∃ acc : Vector (Ext (F P)) (n + 1),
      singlesPadSpec ⟨oracle, tag, index, terms, acc⟩) ↔
    VerifiableInference.Desc.Own.allZero
      (({ units := terms.toArray.map singleAbs } : OnBytes.Row).coefficient
        oracle.val (part tag) index.val) = true := by
  constructor
  · rintro ⟨acc, h⟩
    exact h.2
  · intro h
    exact ⟨(singlesWitness oracle tag index terms).acc,
      singlesPad_witness oracle tag index terms h⟩

/-! ## Products and tensor coefficients

The layout below fixes geometry, never coefficient values or computed
verdicts. It is useful for generated/product tensors whose geometry is known.
Transport from variable-geometry `RowCells` still needs to be implemented.
-/

theorem enc_mul (x y : Cb.Gl.E) :
    enc (x * y) = OnBytes.mulE (enc x) (enc y) := by
  apply OnBytes.triple_inj
  exact (ofE_mul x y).trans (OnBytes.mulE_triple (enc x) (enc y)).symm

theorem enc_one : enc 1 = OnBytes.oneE := rfl

structure ProductInput (n : Nat) (F : Type) where
  initial : Ext F
  factors : Vector (Ext F) n
deriving ProvableStruct

@[circuit_norm] theorem product_mul_requirements : E3.Mul.channelsWithRequirements = [] := rfl

@[circuit_norm] theorem product_mul_guarantees : E3.Mul.channelsWithGuarantees = [] := rfl

def productMain (n : Nat) : Var (ProductInput n) (F P) →
    Circuit (F P) (Var Ext (F P)) :=
  if n = 0 then fun i => pure i.initial
  else fun i => Circuit.foldl i.factors i.initial fun r a => E3.Mul ⟨r, a⟩

instance productElaborated (n : Nat) :
    ElaboratedCircuit (F P) (ProductInput n) Ext (productMain n) := by
  unfold productMain
  split <;> elaborate_circuit

@[circuit_norm] theorem product_output_zero (i : Var (ProductInput 0) (F P)) (offset : Nat) :
    ElaboratedCircuit.output (productMain 0) i offset = i.initial := by
  rw [← ElaboratedCircuit.output_eq]
  rfl

@[circuit_norm] theorem product_output_pos (n : Nat) [NeZero n]
    (i : Var (ProductInput n) (F P)) (offset : Nat) :
    ElaboratedCircuit.output (productMain n) i offset =
      ⟨var ⟨offset + (n - 1) * 3⟩, var ⟨offset + (n - 1) * 3 + 1⟩,
        var ⟨offset + (n - 1) * 3 + 1 + 1⟩⟩ := by
  rw [← ElaboratedCircuit.output_eq]
  simp only [productMain, if_neg (NeZero.ne n)]
  rw [Circuit.foldl.output_eq]
  simp only [circuit_norm, E3.Mul]

def productSpec {n : Nat} (i : ProductInput n (F P)) (o : Ext (F P)) : Prop :=
  toE o = (i.factors.toList.map toE).foldl (· * ·) (toE i.initial)

theorem product_soundness_pos (n : Nat) [NeZero n] :
    Soundness (F P) (productMain n) (fun _ => True) productSpec := by
  circuit_proof_start [productMain, NeZero.ne n, E3.Mul, mulSpec]
  obtain ⟨hs, hf⟩ := h_input
  obtain ⟨h_init, h_succ⟩ := h_holds
  let initial : Ext (F P) := ⟨input_initial_c0, input_initial_c1, input_initial_c2⟩
  let fs := input_factors.toList.map toE
  have hlen : fs.length = n := by simp [fs]
  have hget : ∀ k (hk : k < n),
      toE (ProvableStruct.eval env input_var_factors[k]) = fs[k]'(by omega) := by
    intro k hk
    simp only [fs, List.getElem_map, Vector.getElem_toList, ← hf,
      eval_vector, Vector.getElem_map, ← ProvableStruct.eval_eq_eval]
  let st (k : Nat) := toE (⟨env.get (i₀ + k * 3), env.get (i₀ + k * 3 + 1),
    env.get (i₀ + k * 3 + 1 + 1)⟩ : Ext (F P))
  have hind : ∀ k (hk : k < n),
      st k = (fs.take (k + 1)).foldl (· * ·) (toE initial) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hh := h_init
      rw [hget 0 hk] at hh
      have ht : fs.take 1 = [fs[0]'(by omega)] := by
        rw [List.take_add_one, List.take_zero,
          List.getElem?_eq_getElem (l := fs) (i := 0) (by omega)]
        rfl
      rw [ht, List.foldl_cons, List.foldl_nil]
      simpa only [st, initial, Nat.zero_mul, Nat.add_zero] using hh
    | succ k ih =>
      intro hk
      have hh := h_succ k hk
      rw [hget (k + 1) hk] at hh
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      exact hh
  have hfin := hind (n - 1) (by have := NeZero.pos n; omega)
  have ht : fs.take (n - 1 + 1) = fs := by
    rw [show n - 1 + 1 = fs.length by have := NeZero.pos n; omega, List.take_length]
  rw [ht] at hfin
  change productSpec
    (⟨⟨input_initial_c0, input_initial_c1, input_initial_c2⟩, input_factors⟩ : ProductInput n (F P))
    (ProvableStruct.eval env (ElaboratedCircuit.output (productMain n)
      ⟨⟨input_var_initial_c0, input_var_initial_c1, input_var_initial_c2⟩, input_var_factors⟩ i₀))
  rw [product_output_pos]
  simpa only [productSpec, st, fs, initial, toE, circuit_norm, explicit_provable_type] using hfin

theorem product_soundness (n : Nat) :
    Soundness (F P) (productMain n) (fun _ => True) productSpec := by
  cases n with
  | zero =>
    circuit_proof_start [productMain]
    have hz : input_factors.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
    simp only [productSpec, hz, List.map_nil, List.foldl_nil]
    change toE (ProvableStruct.eval env (ElaboratedCircuit.output (productMain 0)
      ⟨⟨input_var_initial_c0, input_var_initial_c1, input_var_initial_c2⟩, input_var_factors⟩ i₀)) = _
    rw [product_output_zero]
    apply Code.Cubic.ext <;>
      simp_all [toE, circuit_norm, explicit_provable_type]
  | succ n => exact product_soundness_pos (n + 1)

theorem product_completeness (n : Nat) :
    Completeness (F P) (productMain n) (fun _ => True) := by
  cases n with
  | zero => circuit_proof_start [productMain]
  | succ n => circuit_proof_start [productMain, Nat.succ_ne_zero, E3.Mul]

def product (n : Nat) : FormalCircuit (F P) (ProductInput n) Ext where
  main := productMain n
  Spec := productSpec
  soundness := product_soundness n
  completeness := product_completeness n
  requirementsChannelsLawful := by
    intro input offset
    by_cases hn : n = 0
    · simp [productMain, productElaborated, hn, circuit_norm]
    · haveI : NeZero n := ⟨hn⟩
      simp [productMain, productElaborated, hn, E3.Mul, circuit_norm]

def tensorFactors {w : TensorLayout} {F : Type} (j : Nat)
    (i : TensorPayload w F) : Vector (Ext F) w.pairs :=
  Vector.ofFn fun k : Fin w.pairs =>
    if j / 2 ^ k.val % 2 == 1 then i.factors[k].b else i.factors[k].a

def tensorDense {w : TensorLayout} (j : Nat)
    (i : Var (TensorPayload w) (F P)) : Var Ext (F P) :=
  i.data.toList.getD (w.first + OnBytes.denseIndex w.denseVars 0 j) ⟨0, 0, 0⟩

def tensorTail {w : TensorLayout} {F : Type} [Zero F] [One F] (j : Nat)
    (i : TensorPayload w F) : Ext F :=
  if w.denseVars.isEmpty then ⟨1, 0, 0⟩
  else i.data.toList.getD (w.first + OnBytes.denseIndex w.denseVars 0 j) ⟨0, 0, 0⟩

def tensorAllFactors {w : TensorLayout} {F : Type} [Zero F] [One F] (j : Nat)
    (i : TensorPayload w F) : Vector (Ext F) (w.pairs + 1) :=
  (tensorFactors j i).push (tensorTail j i)

def tensorMain (w : TensorLayout) (j : Nat)
    (i : Var (TensorPayload w) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  product (w.pairs + 1) ⟨i.scalar, tensorAllFactors j i⟩

instance tensorElaborated (w : TensorLayout) (j : Nat) :
    ElaboratedCircuit (F P) (TensorPayload w) Ext (tensorMain w j) := by
  elaborate_circuit

def tensorSpec {w : TensorLayout} (j : Nat) (i : TensorPayload w (F P))
    (o : Ext (F P)) : Prop :=
  element o = (tensorPayloadAbs i).entry j

/-- Compare the functions before applying the accumulator argument: expanding
the applied recursive definition makes the kernel normalize word arithmetic
before comparing its list argument. -/
theorem pairsAt_cons_fun (p : OnBytes.E × OnBytes.E) (ps : List (OnBytes.E × OnBytes.E)) :
    OnBytes.pairsAt (p :: ps) = fun j r =>
      OnBytes.pairsAt ps (j / 2) (OnBytes.mulE r (if j % 2 == 1 then p.2 else p.1)) := rfl

theorem pairsAt_eq_fold (ps : List (OnBytes.E × OnBytes.E)) (j : Nat) (r : OnBytes.E) :
    OnBytes.pairsAt ps j r =
      List.foldl OnBytes.mulE r
        (ps.zipIdx.map (fun p => if j / 2 ^ p.2 % 2 == 1 then p.1.2 else p.1.1)) := by
  induction ps generalizing j r with
  | nil => rfl
  | cons p ps ih =>
    rw [pairsAt_cons_fun]
    dsimp only
    rw [ih]
    simp only [List.zipIdx_cons', List.map_cons, Nat.pow_zero, Nat.div_one,
      List.foldl_cons]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    simp [Function.comp_apply, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem enc_fold_mul (xs : List Cb.Gl.E) (r : Cb.Gl.E) :
    enc (xs.foldl (· * ·) r) = (xs.map enc).foldl OnBytes.mulE (enc r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    simpa only [List.foldl_cons, List.map_cons, enc_mul] using ih (r * a)

theorem tensor_product_value {w : TensorLayout} (j : Nat)
    (i : TensorPayload w (F P)) (o : Ext (F P))
    (h : productSpec ⟨i.scalar, tensorFactors j i⟩ o) :
    element o = OnBytes.pairsAt (tensorPayloadAbs i).pairs j (element i.scalar) := by
  change enc (toE o) = _
  rw [h, enc_fold_mul, pairsAt_eq_fold]
  congr 1
  apply List.ext_getElem
  · simp [tensorFactors, tensorPayloadAbs]
  · intro k hk hk'
    simp [tensorFactors, tensorPayloadAbs, element, enc] <;> split_ifs <;> rfl

theorem tensor_value {w : TensorLayout} (j : Nat)
    (i : TensorPayload w (F P)) (o : Ext (F P))
    (h : productSpec ⟨i.scalar, tensorAllFactors j i⟩ o) : tensorSpec j i o := by
  have hp : enc ((List.map toE (tensorFactors j i).toList).foldl (· * ·) (toE i.scalar)) =
      OnBytes.pairsAt (tensorPayloadAbs i).pairs j (element i.scalar) := by
    rw [enc_fold_mul, pairsAt_eq_fold]
    congr 1
    apply List.ext_getElem
    · simp [tensorFactors, tensorPayloadAbs]
    · intro k hk hk'
      simp [tensorFactors, tensorPayloadAbs, element, enc] <;> split_ifs <;> rfl
  dsimp only [tensorPayloadAbs] at hp
  simp only [productSpec, tensorAllFactors, Vector.toList_push, List.map_append,
    List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  change enc (toE o) = _
  rw [h, enc_mul, hp]
  simp only [OnBytes.Tensor.entry, tensorPayloadAbs]
  by_cases hd : w.denseVars.isEmpty = true
  · simp only [tensorTail, hd, if_true]
    change OnBytes.mulE _ OnBytes.oneE = _
    rw [← hp, ← enc_one, ← enc_mul, mul_one]
  · simp only [tensorTail, hd, if_false]
    congr 1
    by_cases hk : w.first + OnBytes.denseIndex w.denseVars 0 j < w.values
    · simp [List.getD_eq_getElem?_getD, hk, element, enc, toE] <;> rfl
    · simp [List.getD_eq_getElem?_getD, hk, element, enc, toE] <;> rfl

theorem pair_eval_a (env : Environment (F P)) (p : Pair (Expression (F P))) :
    (ProvableStruct.eval env p).a = ProvableStruct.eval env p.a := by
  rcases p with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  simp only [ProvableStruct.eval, Pair.toComponents_mk, Ext.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go
  dsimp only
  simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]

theorem pair_eval_b (env : Environment (F P)) (p : Pair (Expression (F P))) :
    (ProvableStruct.eval env p).b = ProvableStruct.eval env p.b := by
  rcases p with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  simp only [ProvableStruct.eval, Pair.toComponents_mk, Ext.toComponents_mk]
  unfold_projs
  unfold ProvableStruct.eval.go
  dsimp only
  simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]

theorem tensor_soundness (w : TensorLayout) (j : Nat) :
    Soundness (F P) (tensorMain w j) (fun _ => True) (tensorSpec j) := by
  circuit_proof_start [tensorMain, product]
  obtain ⟨hs, hf, hd⟩ := h_input
  let input : TensorPayload w (F P) :=
    ⟨⟨input_scalar_c0, input_scalar_c1, input_scalar_c2⟩, input_factors, input_data⟩
  let vars : Var (TensorPayload w) (F P) :=
    ⟨⟨input_var_scalar_c0, input_var_scalar_c1, input_var_scalar_c2⟩,
      input_var_factors, input_var_data⟩
  have heval : eval env (tensorAllFactors j vars) = tensorAllFactors j input := by
    apply Vector.ext
    intro k hk
    simp only [tensorAllFactors, eval_vector, Vector.getElem_map, Vector.getElem_push]
    split
    · simp only [tensorFactors, Vector.getElem_ofFn, Fin.getElem_fin, ← hf, eval_vector, Vector.getElem_map,
        vars, input]
      split <;> simp only [ProvableStruct.eval_eq_eval, pair_eval_a, pair_eval_b]
    · simp only [tensorTail, vars, input]
      split
      · simp [circuit_norm, explicit_provable_type]
      · by_cases hidx : w.first + OnBytes.denseIndex w.denseVars 0 j < w.values
        · simp [List.getD_eq_getElem?_getD, hidx, ← hd, eval_vector,
            ← ProvableStruct.eval_eq_eval]
        · simp [List.getD_eq_getElem?_getD, hidx, circuit_norm, explicit_provable_type]
  rw [heval] at h_holds
  exact tensor_value j input _ h_holds

theorem tensor_completeness (w : TensorLayout) (j : Nat) :
    Completeness (F P) (tensorMain w j) (fun _ => True) := by
  circuit_proof_start [tensorMain, product]

def tensor (w : TensorLayout) (j : Nat) :
    FormalCircuit (F P) (TensorPayload w) Ext where
  main := tensorMain w j
  Spec := tensorSpec j
  soundness := tensor_soundness w j
  completeness := tensor_completeness w j

end FlashVerify.Lane.Prox.Record
