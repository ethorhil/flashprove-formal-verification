import FlashVerify.Lane.Prox.K12SliceFold

/-! Runtime single-entry folding. The index decomposition is constrained, and
the coefficient and index are the reader's cells. No folded coefficient or
selection verdict is supplied by the prover. -/
namespace FlashVerify.Lane.Prox.K12SettleSingle

open FlashVerify.E3
open FlashVerify.Lane.Prox.PartState
open Utils.Bits

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Input (g : Nat) (F : Type) where
  entry : EntryCells F
  gamma : Vector (Ext F) g
  times : Ext F
deriving ProvableStruct

def high {b : Nat} {F : Type} (g : Nat) (xs : Vector F b) : Vector F (b - g) :=
  Vector.ofFn fun i => xs[g + i.val]'(by omega)

theorem high_eval {b : Nat} (g : Nat) (env : Environment (F P))
    (xs : Vector (Expression (F P)) b) :
    (high g xs).map (Expression.eval env) = high g (xs.map (Expression.eval env)) := by
  apply Vector.ext
  intro i hi
  simp [high]

theorem fromBits_eval {b : Nat} (env : Environment (F P))
    (bits : Vector (Expression (F P)) b) :
    Expression.eval env (fieldFromBitsExpr bits) =
      fieldFromBits (bits.map (Expression.eval env)) :=
  fieldFromBits_eval (eval := env) bits

theorem quotient_lt {b g : Nat} (hg : g ≤ b) (x : Nat) (hx : x < 2 ^ b) :
    x / 2 ^ g < 2 ^ (b - g) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos g)).2
  rw [← Nat.pow_add]
  simpa only [Nat.sub_add_cancel hg] using hx

theorem high_bits {b g : Nat} (_hg : g ≤ b) (x : F P) :
    high g (fieldToBits b x) =
      fieldToBits (b - g) ((x.val / 2 ^ g : Nat) : F P) := by
  apply Vector.ext
  intro i hi
  simp only [high, Vector.getElem_ofFn, getElem_fieldToBits,
    Nat.shiftRight_eq_div_pow]
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt x)),
    Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem high_value {b g : Nat} (hg : g ≤ b) (x : F P) (hx : x.val < 2 ^ b) :
    fieldFromBits (high g (fieldToBits b x)) = ((x.val / 2 ^ g : Nat) : F P) := by
  rw [high_bits hg]
  apply fieldFromBits_fieldToBits
  rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt x))]
  exact quotient_lt hg x.val hx

/-- Interpolation weight of one authenticated index bit. -/
def factor {F : Type} [Add F] [Sub F] [Mul F] [OfNat F 1] [OfNat F 2]
    (bit : F) (x : Ext F) : Ext F :=
  ⟨1 - bit + (2 * bit - 1) * x.c0,
    (2 * bit - 1) * x.c1, (2 * bit - 1) * x.c2⟩

theorem factor_eval (env : Environment (F P)) (bit : Expression (F P))
    (x : Ext (Expression (F P))) :
    ProvableStruct.eval env (factor bit x) =
      factor (Expression.eval env bit) (ProvableStruct.eval env x) := by
  simp only [factor, Record.ext_eval, Expression.eval, neg_one_mul, ← sub_eq_add_neg]

theorem factor_bit (x : Ext (F P)) (n : Nat) :
    toE (factor ((n % 2 : Nat) : F P) x) = if n % 2 = 1 then toE x else 1 - toE x := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  all_goals apply Code.Cubic.ext <;> simp [factor, h, toE, Code.Cubic.sub_c0,
    Code.Cubic.sub_c1, Code.Cubic.sub_c2] <;> ring

def factors {g b : Nat} (hg : g ≤ b) {F : Type}
    [Add F] [Sub F] [Mul F] [OfNat F 1] [OfNat F 2]
    (bits : Vector F b) (gamma : Vector (Ext F) g) : Vector (Ext F) g :=
  Vector.ofFn fun i => factor (bits[i.val]'(by omega)) gamma[i]

theorem factors_eval {g b : Nat} (hg : g ≤ b) (env : Environment (F P))
    (bits : Vector (Expression (F P)) b) (gamma : Vector (Ext (Expression (F P))) g) :
    eval env (factors hg bits gamma) =
      factors hg (bits.map (Expression.eval env)) (eval env gamma) := by
  apply Vector.ext
  intro i hi
  simp only [factors, eval_vector, Vector.getElem_map, Vector.getElem_ofFn]
  simpa only [Vector.getElem_map, Fin.getElem_fin, ← ProvableStruct.eval_eq_eval] using
    factor_eval env (bits[i]'(by omega)) gamma[i]

def weight {g : Nat} (gamma : Vector (Ext (F P)) g) (index : F P) : Cb.Gl.E :=
  ((List.finRange g).map fun i =>
    if index.val / 2 ^ i.val % 2 = 1 then toE gamma[i] else (1 : Cb.Gl.E) - toE gamma[i]).prod

theorem factors_value {g b : Nat} (hg : g ≤ b)
    (gamma : Vector (Ext (F P)) g) (index : F P) :
    ((factors hg (fieldToBits b index) gamma).toList.map toE).prod = weight gamma index := by
  simp only [factors, Vector.toList_ofFn, List.ofFn_eq_map, List.map_map, Function.comp_def, weight]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  rw [getElem_fieldToBits]
  simp only [Nat.shiftRight_eq_div_pow, factor_bit]

theorem foldl_mul (xs : List Cb.Gl.E) (s : Cb.Gl.E) :
    xs.foldl (· * ·) s = s * xs.prod := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, List.prod_cons]; ring

theorem eqVal_ofFn (g : Nat) (xs : Fin g → OnBytes.E) (index : Nat) :
    OnBytes.eqVal OnBytes.Model.Reading.gl (List.ofFn xs) index =
      (List.ofFn fun i : Fin g => if index / 2 ^ i.val % 2 = 1 then
        K12Settle.readE (xs i) else 1 - K12Settle.readE (xs i)).prod := by
  induction g generalizing index with
  | zero => simp [OnBytes.eqVal_nil]
  | succ g ih =>
    rw [List.ofFn_succ, OnBytes.eqVal_cons, ih, List.ofFn_succ, List.prod_cons]
    apply congrArg₂ (· * ·)
    · simp
    · apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      simp only [Fin.val_succ, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      rfl

theorem weight_upstream {g : Nat} (gamma : Vector (Ext (F P)) g) (index : F P) :
    weight gamma index =
      OnBytes.eqVal OnBytes.Model.Reading.gl (gamma.toList.map element) index.val := by
  have he : gamma.toList.map element = List.ofFn (fun i : Fin g => element gamma[i]) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'; simp
  rw [he, eqVal_ofFn]
  simp only [K12Settle.readE, K12SliceFold.element_value, weight, List.ofFn_eq_map]

@[circuit_norm] theorem product_length (g : Nat)
    (x : Var (Record.ProductInput g) (F P)) :
    (Record.product g).localLength x = 3 * g := by
  rw [← (Record.product g).localLength_eq x 0]
  change (Record.productMain g x).localLength 0 = _
  unfold Record.productMain
  split
  · rename_i h
    subst g
    simp [circuit_norm]
  · simp [circuit_norm, E3.Mul, Nat.mul_comm]

def main (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Input g) (F P)) : Circuit (F P) (Var EntryCells (F P)) := do
  let bits ← Gadgets.ToBits.toBits b (Record.record_pow_lt b hb) x.entry.index
  let coeff ← Record.product g ⟨x.entry.coeff, factors hg bits x.gamma⟩
  let out ← E3.Mul ⟨coeff, x.times⟩
  let index <== fieldFromBitsExpr (high g bits)
  return ⟨index, out⟩

instance elaborated (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    ElaboratedCircuit (F P) (Input g) EntryCells (main b g hb hg) := by
  cases g with
  | zero => elaborate_circuit
  | succ g => elaborate_circuit

@[circuit_norm] theorem main_output (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Input g) (F P)) (off : Nat) :
    ElaboratedCircuit.output (main b g hb hg) x off =
      ⟨var ⟨off + b + 3 * g + 3⟩,
        ⟨var ⟨off + b + 3 * g⟩, var ⟨off + b + 3 * g + 1⟩,
          var ⟨off + b + 3 * g + 1 + 1⟩⟩⟩ := by
  cases g with
  | zero => simp [circuit_norm]
  | succ g =>
    simp [circuit_norm, Nat.mul_comm]

def Spec {g : Nat} (b : Nat) (x : Input g (F P)) (o : EntryCells (F P)) : Prop :=
  x.entry.index.val < 2 ^ b ∧
  o.index.val = x.entry.index.val / 2 ^ g ∧
  toE o.coeff = toE x.entry.coeff * weight x.gamma x.entry.index * toE x.times

theorem soundness (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit.Soundness (F P) (main b g hb hg)
      (fun _ _ => True) (fun x o _ => Spec b x o) := by
  cases g
  all_goals
    circuit_proof_start [main, Gadgets.ToBits.toBits, Record.product, E3.Mul, mulSpec, witnessEq]
    obtain ⟨hbits, hprod, hout, hindex⟩ := h_holds
    have hp := hprod
    simp only [Record.productSpec, factors_eval] at hp
    rw [hbits.2, h_input.2.1] at hp
    rw [foldl_mul, factors_value] at hp
    refine ⟨hbits.1, ?_, ?_⟩
    · rw [hindex, fromBits_eval env, high_eval, hbits.2, high_value hg _ hbits.1]
      exact ZMod.val_natCast_of_lt
        (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt input_entry_index))
    · exact hout.trans (congrArg (fun z => z * toE
        (⟨input_times_c0, input_times_c1, input_times_c2⟩ : Ext (F P))) hp)

theorem completeness (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit.Completeness (F P) (main b g hb hg)
      (fun x _ _ => x.entry.index.val < 2 ^ b) (fun _ _ _ => True) := by
  circuit_proof_start [main, Gadgets.ToBits.toBits, Record.product, E3.Mul, witnessEq]
  exact ⟨h_assumptions, h_env.2.2.2⟩

def circuit (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit (F P) (Input g) EntryCells where
  main := main b g hb hg
  Spec x o _ := Spec b x o
  ProverAssumptions x _ _ := x.entry.index.val < 2 ^ b
  soundness := soundness b g hb hg
  completeness := completeness b g hb hg

def singleForm (entry : EntryCells (F P)) : OnBytes.Form :=
  { entries := [(entry.index.val, element entry.coeff)] }

theorem localLength (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Input g) (F P)) :
    (main b g hb hg x).localLength 0 = b + 3 * g + 4 := by
  simp [main, Gadgets.ToBits.toBits, circuit_norm, E3.Mul]
  ring

@[circuit_norm] theorem circuit_length (b g : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Input g) (F P)) :
    (circuit b g hb hg).localLength x = b + 3 * g + 4 := by
  rw [← (circuit b g hb hg).localLength_eq x 0]
  exact localLength b g hb hg x

/-- Refinement of the entire single-entry fold, including the runtime quotient
and matching at the eventual output coordinate, against upstream's fast fold. -/
theorem upstream {b g : Nat} (x : Input g (F P)) (o : EntryCells (F P))
    (h : Spec b x o) (j : Nat) :
    (if o.index.val = j then toE o.coeff else 0) =
      K12Settle.readE (((singleForm x.entry).fixLow
        (x.gamma.toList.map element) (element x.times)).entry j) := by
  change _ = OnBytes.Model.Reading.gl.val _
  rw [OnBytes.Form.fixLow_val OnBytes.Model.Reading.gl _ _ _
    (fun v hv => (List.not_mem_nil hv).elim)]
  have he : (fun q => K12Settle.readE ((singleForm x.entry).entry q)) =
      fun q => if x.entry.index.val = q then toE x.entry.coeff else 0 := by
    funext q
    simp only [singleForm, OnBytes.Form.entry_val, List.map_nil, List.sum_nil,
      List.map_cons, List.sum_cons, zero_add, add_zero, K12Settle.readE,
      K12SliceFold.element_value]
  change (fun q => OnBytes.Model.Reading.gl.val ((singleForm x.entry).entry q)) = _ at he
  rw [he, OnBytes.lowSum_single, K12SliceFold.element_value]
  simp only [List.length_map, Vector.length_toList, h.2.1, h.2.2, weight_upstream]
  by_cases hj : x.entry.index.val / 2 ^ g = j
  · rw [if_pos hj, if_pos hj]
    ring
  · rw [if_neg hj, if_neg hj, zero_mul]

structure Many (e g : Nat) (F : Type) where
  entries : Vector (EntryCells F) e
  gamma : Vector (Ext F) g
  times : Ext F
deriving ProvableStruct

/-- Fold each runtime entry once; all output coordinates reuse these cells. -/
def manyMain (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Many e g) (F P)) : Circuit (F P) (Var (ProvableVector EntryCells e) (F P)) :=
  Circuit.map x.entries fun a => circuit b g hb hg ⟨a, x.gamma, x.times⟩

instance manyElaborated (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    ElaboratedCircuit (F P) (Many e g) (ProvableVector EntryCells e) (manyMain b g e hb hg) := by
  elaborate_circuit

def ManySpec {e g : Nat} (b : Nat) (x : Many e g (F P))
    (o : Vector (EntryCells (F P)) e) : Prop :=
  ∀ i : Fin e, Spec b ⟨x.entries[i], x.gamma, x.times⟩ o[i]

theorem many_soundness (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit.Soundness (F P) (manyMain b g e hb hg)
      (fun _ _ => True) (fun x o _ => ManySpec b x o) := by
  circuit_proof_start [manyMain, circuit]
  intro i
  have he := getElem_eval_vector env input_var_entries i.val i.isLt
  rw [h_input.1] at he
  simpa only [ManySpec, Spec, Fin.getElem_fin, ← he, circuit_norm,
    eval_vector, Vector.getElem_map, Vector.getElem_mapIdx,
    ProvableStruct.eval_eq_eval] using h_holds i

theorem many_completeness (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit.Completeness (F P) (manyMain b g e hb hg)
      (fun x _ _ => ∀ i : Fin e, x.entries[i].index.val < 2 ^ b) (fun _ _ _ => True) := by
  circuit_proof_start [manyMain, circuit]
  intro i
  have he := getElem_eval_vector env input_var_entries i.val i.isLt
  rw [h_input.1] at he
  simpa only [Fin.getElem_fin, ← he, ProvableStruct.eval_eq_eval] using h_assumptions i

def many (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b) :
    GeneralFormalCircuit (F P) (Many e g) (ProvableVector EntryCells e) where
  main := manyMain b g e hb hg
  Spec x o _ := ManySpec b x o
  ProverAssumptions x _ _ := ∀ i : Fin e, x.entries[i].index.val < 2 ^ b
  soundness := many_soundness b g e hb hg
  completeness := many_completeness b g e hb hg

@[circuit_norm] theorem many_length (b g e : Nat) (hb : b ≤ 63) (hg : g ≤ b)
    (x : Var (Many e g) (F P)) :
    (many b g e hb hg).localLength x = e * (b + 3 * g + 4) := by
  rw [← (many b g e hb hg).localLength_eq x 0]
  change (manyMain b g e hb hg x).localLength 0 = _
  simp only [manyMain, circuit_norm]

def queryMain (e j : Nat) (hj : j < P)
    (xs : Var (ProvableVector EntryCells e) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let values ← Circuit.map xs fun a => Record.entryCircuit j hj a
  K12Settle.sumCircuit e values

instance queryElaborated (e j : Nat) (hj : j < P) :
    ElaboratedCircuit (F P) (ProvableVector EntryCells e) Ext (queryMain e j hj) := by
  elaborate_circuit

def queryValue {e : Nat} (j : Nat) (xs : Vector (EntryCells (F P)) e) : Cb.Gl.E :=
  (xs.toList.map fun a => if a.index.val = j then toE a.coeff else 0).sum

theorem query_soundness (e j : Nat) (hj : j < P) :
    Soundness (F P) (queryMain e j hj) (fun _ => True)
      (fun xs o => toE o = queryValue j xs) := by
  circuit_proof_start [queryMain, Record.entryCircuit, K12Settle.sumCircuit]
  obtain ⟨hentries, hsum⟩ := h_holds
  rw [hsum]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hie : i < e := by simpa using hi'
    have he := getElem_eval_vector env input_var i hie
    rw [h_input] at he
    simpa only [Record.entrySpec, Fin.getElem_fin, ← he, eval_vector,
      Vector.getElem_map, Vector.getElem_mapIdx, List.getElem_map, Vector.getElem_toList,
      ProvableStruct.eval_eq_eval, Record.ext_eval, Expression.eval] using hentries ⟨i, hie⟩

theorem query_completeness (e j : Nat) (hj : j < P) :
    Completeness (F P) (queryMain e j hj) (fun _ => True) := by
  circuit_proof_start [queryMain, Record.entryCircuit, K12Settle.sumCircuit]

def query (e j : Nat) (hj : j < P) :
    FormalCircuit (F P) (ProvableVector EntryCells e) Ext where
  main := queryMain e j hj
  Spec xs o := toE o = queryValue j xs
  soundness := query_soundness e j hj
  completeness := query_completeness e j hj

@[circuit_norm] theorem query_length (e j : Nat) (hj : j < P)
    (xs : Var (ProvableVector EntryCells e) (F P)) :
    (query e j hj).localLength xs = 5 * e + 3 := by
  rw [← (query e j hj).localLength_eq xs 0]
  change (queryMain e j hj xs).localLength 0 = _
  simp [queryMain, Record.entryCircuit, K12Settle.sumCircuit, circuit_norm]
  ring

def vectorMain (b g e n : Nat) [NeZero n] (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P)
    (x : Var (Many e g) (F P)) : Circuit (F P) (Var (ProvableVector Ext n) (F P)) := do
  let entries ← many b g e hb hg x
  Circuit.mapFinRange n fun j => query e j.val (by omega) entries

instance vectorElaborated (b g e n : Nat) [NeZero n]
    (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P) :
    ElaboratedCircuit (F P) (Many e g) (ProvableVector Ext n)
      (vectorMain b g e n hb hg hn) := by
  elaborate_circuit

def VectorSpec {e g n : Nat} (x : Many e g (F P)) (o : Vector (Ext (F P)) n) : Prop :=
  ∀ j : Fin n, toE o[j] = ((List.finRange e).map fun i =>
    K12Settle.readE (((singleForm x.entries[i]).fixLow
      (x.gamma.toList.map element) (element x.times)).entry j.val)).sum

theorem query_upstream {b e g : Nat} (x : Many e g (F P))
    (entries : Vector (EntryCells (F P)) e) (h : ManySpec b x entries) (j : Nat) :
    queryValue j entries = ((List.finRange e).map fun i =>
      K12Settle.readE (((singleForm x.entries[i]).fixLow
        (x.gamma.toList.map element) (element x.times)).entry j)).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hie : i < e := by simpa using hi'
    simpa only [List.getElem_map, List.getElem_finRange, Vector.getElem_toList] using
      upstream (⟨x.entries[i], x.gamma, x.times⟩ : Input g (F P)) entries[i] (h ⟨i, hie⟩) j

theorem vector_soundness (b g e n : Nat) [NeZero n]
    (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Soundness (F P) (vectorMain b g e n hb hg hn)
      (fun _ _ => True) (fun x o _ => VectorSpec x o) := by
  circuit_proof_start [vectorMain, many, query]
  obtain ⟨hf, hq⟩ := h_holds
  intro j
  have h := hq j
  simp only [eval_vector] at h
  have ht := query_upstream _ _ hf j.val
  simp only [eval_vector] at ht
  simpa only [eval_vector, Fin.getElem_fin, Vector.getElem_map,
    Vector.getElem_mapFinRange, ProvableStruct.eval_eq_eval, Record.ext_eval,
    Expression.eval] using h.trans ht

theorem vector_completeness (b g e n : Nat) [NeZero n]
    (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit.Completeness (F P) (vectorMain b g e n hb hg hn)
      (fun x _ _ => ∀ i : Fin e, x.entries[i].index.val < 2 ^ b) (fun _ _ _ => True) := by
  circuit_proof_start [vectorMain, many, query]
  exact h_assumptions

def vector (b g e n : Nat) [NeZero n] (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P) :
    GeneralFormalCircuit (F P) (Many e g) (ProvableVector Ext n) where
  main := vectorMain b g e n hb hg hn
  Spec x o _ := VectorSpec x o
  ProverAssumptions x _ _ := ∀ i : Fin e, x.entries[i].index.val < 2 ^ b
  soundness := vector_soundness b g e n hb hg hn
  completeness := vector_completeness b g e n hb hg hn

theorem vector_length (b g e n : Nat) [NeZero n]
    (hb : b ≤ 63) (hg : g ≤ b) (hn : n ≤ P) (x : Var (Many e g) (F P)) :
    (vectorMain b g e n hb hg hn x).localLength 0 =
      e * (b + 3 * g + 4) + n * (5 * e + 3) := by
  simp only [vectorMain, circuit_norm]

theorem entries_fold_sum (es : List (Nat × OnBytes.E)) (gamma : List OnBytes.E)
    (times : OnBytes.E) (j : Nat) :
    K12Settle.readE ((({ entries := es } : OnBytes.Form).fixLow gamma times).entry j) =
      (es.map fun a => K12Settle.readE
        ((({ entries := [a] } : OnBytes.Form).fixLow gamma times).entry j)).sum := by
  induction es with
  | nil =>
    change OnBytes.Model.Reading.gl.val _ = _
    rw [OnBytes.Form.fixLow_val OnBytes.Model.Reading.gl _ _ _
      (fun v hv => (List.not_mem_nil hv).elim)]
    simp only [List.map_nil, List.sum_nil]
    have hz : (fun q => OnBytes.Model.Reading.gl.val (({} : OnBytes.Form).entry q)) =
        fun _ => (0 : Cb.Gl.E) := funext (OnBytes.Form.entry_empty OnBytes.Model.Reading.gl)
    rw [hz, OnBytes.lowSum_zero, zero_mul]
  | cons a es ih =>
    have he : ({ entries := a :: es } : OnBytes.Form) =
        ({ entries := es } : OnBytes.Form).plus { entries := [a] } := rfl
    rw [he]
    change OnBytes.Model.Reading.gl.val _ = _
    rw [FlashVerify.Lane.Batch.K10Delta.fixLow_plus_val OnBytes.Model.Reading.gl _ _ _ _
      (fun v hv => (List.not_mem_nil hv).elim) (fun v hv => (List.not_mem_nil hv).elim)]
    change K12Settle.readE _ + K12Settle.readE _ = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, add_comm]

/-- The vector specification sums upstream singleton folds, so repeated
indices are retained and added exactly as in the real form. -/
theorem vector_entries {e g n : Nat} (x : Many e g (F P)) (o : Vector (Ext (F P)) n)
    (h : VectorSpec x o) (j : Fin n) :
    toE o[j] = K12Settle.readE
      ((OnBytes.Form.fixLow
        { entries := x.entries.toList.map fun (a : EntryCells (F P)) =>
          (a.index.val, element a.coeff) }
        (x.gamma.toList.map element) (element x.times)).entry j.val) := by
  rw [entries_fold_sum, h j]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, Vector.getElem_toList, singleForm,
      Fin.getElem_fin, Fin.val_cast]

/-- The single-entry vector consumes the entries of the same native source
whose serialization the reader hashes. Equal core handles use the contract's
collision-tolerant read; no injectivity of the hash is assumed. -/
theorem vector_core {t e p v k n h g : Nat} (q : K12DeltaWire.Plan t e p v)
    (H : FlashVerify.Contract.CutHashI) (hH : H.InStatement)
    (schedules : Vector (F P) h → Fin k → K12Settle.Schedule)
    (x : K12DeltaRead.Carry k n h (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (K12DeltaRead.Carry k n h) H hH
      (K12DeltaRead.core schedules) K12DeltaRead.view).Rel x st)
    (i : Fin k) (src : K12DeltaWire.Source t e p v (F P))
    (gamma : Vector (Ext (F P)) g) (times : Ext (F P)) (out : Vector (Ext (F P)) n)
    (hread : K12DeltaWire.ReadSpec q (H := H) ⟨src, x.handles[i]⟩ src)
    (hv : VectorSpec (⟨src.entries, gamma, times⟩ : Many e g (F P)) out) :
    (∀ j : Fin n, toE out[j] = K12Settle.readE
      ((({ entries := (st.delta i).raw.entries } : OnBytes.Form).fixLow
        (gamma.toList.map element) (element times)).entry j.val)) ∨
      FlashVerify.Contract.HashCollision := by
  rcases K12Settle.delta_read k n H hH (K12DeltaRead.core schedules) K12DeltaRead.view
    hr i (K12DeltaWire.sourceDelta q src) hread.2 with he | col
  · left
    intro j
    rw [← he]
    exact vector_entries _ out hv j
  · exact Or.inr col

end FlashVerify.Lane.Prox.K12SettleSingle
