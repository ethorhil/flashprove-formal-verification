import FlashVerify.Lane.Prox.Record
import FlashVerify.Lane.Prox.RecordSelect
import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Lane.Batch.FormRecipe
import FlashVerify.Lane.Batch.K10Delta
import FlashVerify.Contract.Blob
import FlashVerify.Pilot.ChunkVm

/-!
# K12-ST: deferred BASE claim, by value

The Delta writer/serialization belongs to Batch K10-C. This module consumes its actual
`K10Delta.DeltaI`, `DeltaI.blob` and `DeltaSpec`. Later closings insert row choices
below every dense variable and change scalar factors only. K12 stage folds are separate.
All hash reasoning uses the collision-tolerant contract API.
-/

namespace FlashVerify.Lane.Prox.K12Settle

open FlashVerify.E3
open FlashVerify.Contract hiding P
open VerifiableInference.Desc
open OnBytes hiding F
open FlashVerify.Lane.Batch.FormRecipe
open FlashVerify.Lane.Batch
open FlashVerify.Lane.Batch.K10Delta (DeltaI DeltaSpec)
open Air.Flat

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000
set_option Elab.async false

/-! ## A product tensor at a mixed (folded/Boolean) point -/

structure TensorInput (f r : Nat) (F : Type) where
  scalar : Ext F
  times : Ext F
  gamma : Vector (Ext F) f
  low : Vector (E3.Pair F) f
  high : Vector (E3.Pair F) r
deriving ProvableStruct

def lowInputs {f r : Nat} {F : Type} (i : TensorInput f r F) : Vector (FoldIn F) f :=
  Vector.ofFn fun k => ⟨i.low[k].a, i.low[k].b, i.gamma[k]⟩

def highInputs {r : Nat} {F : Type} (ps : Vector (E3.Pair F) r) (j : Nat) :
    Vector (Ext F) r :=
  Vector.ofFn fun k => if j / 2 ^ k.val % 2 == 1 then ps[k].b else ps[k].a

def tensorMain (f r j : Nat) (i : Var (TensorInput f r) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let fs ← Circuit.map (lowInputs i) E3.FoldPair
  let s ← Record.product (f + 1) ⟨i.scalar, fs.push i.times⟩
  Record.product (r + 1) ⟨s, (highInputs i.high j).push ⟨1, 0, 0⟩⟩

instance tensorElaborated (f r j : Nat) :
    ElaboratedCircuit (F P) (TensorInput f r) Ext (tensorMain f r j) := by
  elaborate_circuit

def pairsOf {n : Nat} (ps : Vector (E3.Pair (F P)) n) : List (Cb.Gl.E × Cb.Gl.E) :=
  ps.toList.map fun p => (toE p.a, toE p.b)

def tensorRecipe {f r : Nat} (i : TensorInput f r (F P)) : RT Cb.Gl.E :=
  ⟨toE i.scalar, pairsOf i.low ++ pairsOf i.high⟩

def TensorSpec {f r : Nat} (j : Nat) (i : TensorInput f r (F P)) (o : Ext (F P)) : Prop :=
  toE o = ((tensorRecipe i).fixLow (i.gamma.toList.map toE) (toE i.times)).val j

theorem foldl_mul_prod (xs : List Cb.Gl.E) (s : Cb.Gl.E) :
    xs.foldl (· * ·) s = s * xs.prod := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem mapIdx_ignore {α β : Type} {n : Nat} (xs : Vector α n) (f : Nat → β) :
    xs.mapIdx (fun k _ => f k) = Vector.ofFn (fun k => f k.val) := by
  apply Vector.ext
  intro k hk
  simp

theorem eval_pair_a (env : Environment (F P)) (p : E3.Pair (Expression (F P))) :
    (ProvableStruct.eval env p).a = ProvableStruct.eval env p.a := by
  exact Record.pair_eval_a env p

theorem eval_pair_b (env : Environment (F P)) (p : E3.Pair (Expression (F P))) :
    (ProvableStruct.eval env p).b = ProvableStruct.eval env p.b := by
  exact Record.pair_eval_b env p

theorem eval_push {n : Nat} (env : Environment (F P)) (xs : Vector (Ext (Expression (F P))) n)
    (x : Ext (Expression (F P))) :
    eval env (xs.push x) = (eval env xs).push (ProvableStruct.eval env x) := by
  simp only [eval_vector, Vector.map_push, ProvableStruct.eval_eq_eval]

theorem eval_generated {α : Type} {n : Nat} (env : Environment (F P)) (off : Nat)
    (xs : Vector α n) :
    eval env (xs.mapIdx (fun k _ => (⟨var ⟨off + k * 3⟩,
      var ⟨off + k * 3 + 1⟩, var ⟨off + k * 3 + 1 + 1⟩⟩ : Ext (Expression (F P))))) =
      Vector.ofFn (fun k => (⟨env.get (off + k.val * 3),
        env.get (off + k.val * 3 + 1), env.get (off + k.val * 3 + 1 + 1)⟩ : Ext (F P))) := by
  apply Vector.ext
  intro k hk
  simp only [eval_vector, Vector.getElem_map, Vector.getElem_mapIdx, Vector.getElem_ofFn,
    ProvableStruct.eval_eq_eval, Record.ext_eval, Expression.eval]

theorem eval_highInputs {r : Nat} (env : Environment (F P))
    (ps : Vector (E3.Pair (Expression (F P))) r) (j : Nat) :
    eval env (highInputs ps j) = highInputs (eval env ps) j := by
  apply Vector.ext
  intro k hk
  simp only [highInputs, eval_vector, Vector.getElem_map, Vector.getElem_ofFn,
    Fin.getElem_fin]
  split_ifs <;>
    simp only [ProvableStruct.eval_eq_eval, eval_pair_a, eval_pair_b]

theorem eval_one (env : Environment (F P)) :
    ProvableStruct.eval env (⟨1, 0, 0⟩ : Ext (Expression (F P))) =
      (⟨1, 0, 0⟩ : Ext (F P)) := by
  rw [Record.ext_eval]
  rfl

theorem fixK_prefix (ps qs : List (Cb.Gl.E × Cb.Gl.E)) (g : List Cb.Gl.E)
    (h : ps.length = g.length) : fixK (ps ++ qs) g = fixK ps g := by
  induction ps generalizing g with
  | nil =>
    have : g = [] := List.eq_nil_of_length_eq_zero (by simpa using h.symm)
    subst g
    cases qs <;> rfl
  | cons p ps ih =>
    cases g with
    | nil => simp at h
    | cons x g => simp only [List.cons_append, fixK]; rw [ih g (by simpa using h)]

theorem fixK_zip (ps : List (Cb.Gl.E × Cb.Gl.E)) (g : List Cb.Gl.E)
    (h : ps.length = g.length) :
    fixK ps g = ((ps.zip g).map fun p => p.1.1 + p.2 * (p.1.2 - p.1.1)).prod := by
  induction ps generalizing g with
  | nil => simp [fixK]
  | cons p ps ih =>
    cases g with
    | nil => simp at h
    | cons x g => simp [fixK, ih g (by simpa using h)]

theorem highInputs_prod {r : Nat} (ps : Vector (E3.Pair (F P)) r) (j : Nat) :
    ((highInputs ps j).toList.map toE).prod = wVal (pairsOf ps) j := by
  have aux (qs : List (Cb.Gl.E × Cb.Gl.E)) (j : Nat) :
      (qs.zipIdx.map fun p => if j / 2 ^ p.2 % 2 == 1 then p.1.2 else p.1.1).prod =
        wVal qs j := by
    induction qs generalizing j with
    | nil => rfl
    | cons p qs ih =>
      simp only [List.zipIdx_cons', List.map_cons, List.map_map, Function.comp_def,
        Prod.map, id_eq, List.prod_cons, wVal, Nat.pow_zero, Nat.div_one]
      rw [← ih (j / 2)]
      simp only [beq_iff_eq]
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro q _
      simp only [Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [← aux]
  congr 1
  apply List.ext_getElem
  · simp [pairsOf]
  · intro k hk hk'
    simp [highInputs, pairsOf]
    split <;> rfl

theorem tensor_value {f r j : Nat} (i : TensorInput f r (F P))
    (fs : Vector (Ext (F P)) f) (s o : Ext (F P))
    (hf : ∀ k : Fin f, foldSpec (lowInputs i)[k] fs[k])
    (hs : Record.productSpec ⟨i.scalar, fs.push i.times⟩ s)
    (ho : Record.productSpec ⟨s, (highInputs i.high j).push ⟨1, 0, 0⟩⟩ o) :
    TensorSpec j i o := by
  have hfs : (fs.toList.map toE).prod = fixK (pairsOf i.low) (i.gamma.toList.map toE) := by
    rw [fixK_zip _ _ (by simp [pairsOf])]
    congr 1
    apply List.ext_getElem
    · simp [pairsOf]
    · intro k hk hk'
      simpa [lowInputs, pairsOf, foldSpec] using hf ⟨k, by simpa using hk⟩
  simp only [Record.productSpec, Vector.toList_push, List.map_append, List.map_cons,
    List.map_nil, foldl_mul_prod, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one] at hs ho
  change toE o = _ at ho
  rw [hs, highInputs_prod] at ho
  rw [show toE (⟨1, 0, 0⟩ : Ext (F P)) = 1 from rfl, mul_one] at ho
  unfold TensorSpec RT.val RT.fixLow tensorRecipe
  have hlow : (pairsOf i.low).length = f := by simp [pairsOf]
  simp only [List.length_map, Vector.length_toList]
  have hd : (pairsOf i.low).drop f = [] := by
    simpa only [hlow] using (List.drop_length (l := pairsOf i.low))
  rw [List.drop_append, hd, hlow, Nat.sub_self, List.drop_zero, List.nil_append]
  rw [fixK_prefix _ _ _ (by simp [pairsOf]), ← hfs]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ho

theorem tensor_soundness (f r j : Nat) :
    Soundness (F P) (tensorMain f r j) (fun _ => True) (TensorSpec j) := by
  circuit_proof_start [tensorMain, E3.FoldPair, Record.product]
  obtain ⟨hc, ht, hg, hl, hh⟩ := h_input
  obtain ⟨hf, hs, ho⟩ := h_holds
  let fs : Vector (Ext (F P)) f := Vector.ofFn fun k =>
    ⟨env.get (i₀ + k.val * 3), env.get (i₀ + k.val * 3 + 1),
      env.get (i₀ + k.val * 3 + 1 + 1)⟩
  let s : Ext (F P) :=
    ⟨env.get (i₀ + f * 3 + (f + 1 - 1) * 3),
      env.get (i₀ + f * 3 + (f + 1 - 1) * 3 + 1),
      env.get (i₀ + f * 3 + (f + 1 - 1) * 3 + 1 + 1)⟩
  apply tensor_value _ fs s _ ?_ ?_ ?_
  · intro k
    have he := getElem_eval_vector env input_var_low k.val k.isLt
    rw [hl] at he
    have hea := congrArg (fun p : E3.Pair (F P) => p.a) he
    have heb := congrArg (fun p : E3.Pair (F P) => p.b) he
    have heg := getElem_eval_vector env input_var_gamma k.val k.isLt
    rw [hg] at heg
    simpa only [foldSpec, lowInputs, fs, Vector.getElem_ofFn, Fin.getElem_fin,
      circuit_norm, explicit_provable_type, ← hea, ← heb, ← heg] using hf k
  · rw [eval_push, eval_generated] at hs
    simpa only [Record.ext_eval, ht.1, ht.2.1, ht.2.2] using hs
  · rw [eval_push, eval_highInputs, hh, eval_one] at ho
    exact ho

theorem tensor_completeness (f r j : Nat) :
    Completeness (F P) (tensorMain f r j) (fun _ => True) := by
  circuit_proof_start [tensorMain, E3.FoldPair, Record.product]

def tensor (f r j : Nat) : FormalCircuit (F P) (TensorInput f r) Ext where
  main := tensorMain f r j
  Spec := TensorSpec j
  soundness := tensor_soundness f r j
  completeness := tensor_completeness f r j

@[circuit_norm] theorem product_localLength (n : Nat) (i : Var (Record.ProductInput n) (F P)) :
    (Record.product n).localLength i = 3 * n := by
  rw [← (Record.product n).localLength_eq i 0]
  change (Record.productMain n i).localLength 0 = _
  by_cases hn : n = 0
  · subst n; rfl
  · simp [Record.productMain, hn, circuit_norm, E3.Mul]
    omega

@[circuit_norm] theorem product_metadata_length (n : Nat)
    (i : Var (Record.ProductInput n) (F P)) :
    ElaboratedCircuit.localLength (Record.productMain n) i = 3 * n :=
  product_localLength n i

theorem tensor_localLength (f r j : Nat) (i : Var (TensorInput f r) (F P)) :
    (tensorMain f r j i).localLength 0 = 6 * f + 3 * r + 6 := by
  simp [tensorMain, circuit_norm, E3.FoldPair]
  omega

@[circuit_norm] theorem tensor_length (f r j : Nat) (i : Var (TensorInput f r) (F P)) :
    (tensor f r j).localLength i = 6 * f + 3 * r + 6 := by
  rw [← (tensor f r j).localLength_eq i 0]
  exact tensor_localLength f r j i

def sumExpr : List (Ext (Expression (F P))) → Ext (Expression (F P))
  | [] => ⟨0, 0, 0⟩
  | x :: xs => addV x (sumExpr xs)

theorem sumExpr_eval (env : Environment (F P)) (xs : List (Ext (Expression (F P)))) :
    toE (ProvableStruct.eval env (sumExpr xs)) =
      (xs.map fun x => toE (ProvableStruct.eval env x)).sum := by
  induction xs with
  | nil => simp only [sumExpr, List.map_nil, List.sum_nil, Record.ext_eval, toE]; rfl
  | cons x xs ih =>
    simp only [sumExpr, List.map_cons, List.sum_cons]
    rw [← ih]
    apply Code.Cubic.ext <;> simp only [Record.ext_eval, addV, toE,
      Code.Cubic.add_c0, Code.Cubic.add_c1, Code.Cubic.add_c2] <;> rfl

def sumMain (n : Nat) (xs : Var (ProvableVector Ext n) (F P)) :
    Circuit (F P) (Var Ext (F P)) := witnessEq (sumExpr xs.toList)

instance sumElaborated (n : Nat) :
    ElaboratedCircuit (F P) (ProvableVector Ext n) Ext (sumMain n) := by
  elaborate_circuit

theorem sum_soundness (n : Nat) : Soundness (F P) (sumMain n) (fun _ => True)
    (fun xs o => toE o = (xs.toList.map toE).sum) := by
  circuit_proof_start [sumMain, witnessEq]
  have he : toE (⟨env.get i₀, env.get (i₀ + 1), env.get (i₀ + 1 + 1)⟩ : Ext (F P)) =
      toE (ProvableStruct.eval env (sumExpr input_var.toList)) := by
    apply Code.Cubic.ext
    · exact h_holds.1
    · exact h_holds.2.1
    · exact h_holds.2.2
  rw [he, sumExpr_eval]
  rw [← h_input, eval_vector, Vector.toList_map, List.map_map]
  simp only [Function.comp_def, ProvableStruct.eval_eq_eval]

theorem sum_completeness (n : Nat) : Completeness (F P) (sumMain n) (fun _ => True) := by
  circuit_proof_start [sumMain, witnessEq]
  simp_all

def sumCircuit (n : Nat) : FormalCircuit (F P) (ProvableVector Ext n) Ext where
  main := sumMain n
  Spec xs o := toE o = (xs.toList.map toE).sum
  soundness := sum_soundness n
  completeness := sum_completeness n

/-- One dense output cell of one Delta: evaluate every decoded product tensor, then sum.
The source scalar can incorporate a d[0] entry; dense slices may be represented by a sum
of such products. Batch owns the efficient folded-slice decoding, not this arithmetic law. -/
def termsMain (t f r j : Nat) (i : Var (ProvableVector (TensorInput f r) t) (F P)) :
    Circuit (F P) (Var Ext (F P)) := do
  let vs ← Circuit.map i (tensor f r j)
  sumCircuit t vs

instance termsElaborated (t f r j : Nat) :
    ElaboratedCircuit (F P) (ProvableVector (TensorInput f r) t) Ext (termsMain t f r j) := by
  elaborate_circuit

def TermsSpec {t f r : Nat} (j : Nat) (i : ProvableVector (TensorInput f r) t (F P))
    (o : Ext (F P)) : Prop :=
  toE o = (i.toList.map fun a =>
    ((tensorRecipe a).fixLow (a.gamma.toList.map toE) (toE a.times)).val j).sum

theorem terms_soundness (t f r j : Nat) :
    Soundness (F P) (termsMain t f r j) (fun _ => True) (TermsSpec j) := by
  circuit_proof_start [termsMain, tensor, sumCircuit]
  obtain ⟨ht, hs⟩ := h_holds
  unfold TermsSpec
  rw [hs]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have h := ht ⟨k, by simpa using hk⟩
    simpa only [TensorSpec, ← h_input, eval_vector, Vector.getElem_map,
      Vector.getElem_toList, List.getElem_map, Fin.getElem_fin, Vector.getElem_mapIdx,
      ProvableStruct.eval_eq_eval, Record.ext_eval, Expression.eval] using h

theorem terms_completeness (t f r j : Nat) :
    Completeness (F P) (termsMain t f r j) (fun _ => True) := by
  circuit_proof_start [termsMain, tensor, sumCircuit]

def terms (t f r j : Nat) : FormalCircuit (F P) (ProvableVector (TensorInput f r) t) Ext where
  main := termsMain t f r j
  Spec := TermsSpec j
  soundness := terms_soundness t f r j
  completeness := terms_completeness t f r j

@[circuit_norm] theorem terms_length (t f r j : Nat)
    (i : Var (ProvableVector (TensorInput f r) t) (F P)) :
    (terms t f r j).localLength i = t * (6 * f + 3 * r + 6) + 3 := by
  rw [← (terms t f r j).localLength_eq i 0]
  change (termsMain t f r j i).localLength 0 = _
  simp [termsMain, circuit_norm, sumCircuit]

/-- Every dense coordinate uses the same decoded Delta source and draw cells. The loop
has fixed metadata and is not elaborated by unrolling the number of coordinates. -/
def partialMain (t f r n : Nat) [NeZero n]
    (i : Var (ProvableVector (TensorInput f r) t) (F P)) :
    Circuit (F P) (Var (ProvableVector Ext n) (F P)) :=
  Circuit.mapFinRange n fun j => terms t f r j.val i

instance partialElaborated (t f r n : Nat) [NeZero n] :
    ElaboratedCircuit (F P) (ProvableVector (TensorInput f r) t)
      (ProvableVector Ext n) (partialMain t f r n) := by
  elaborate_circuit

def PartialSpec {t f r n : Nat} (i : ProvableVector (TensorInput f r) t (F P))
    (o : ProvableVector Ext n (F P)) : Prop := ∀ j : Fin n, TermsSpec j.val i o[j]

theorem partial_soundness (t f r n : Nat) [NeZero n] :
    Soundness (F P) (partialMain t f r n) (fun _ => True) PartialSpec := by
  circuit_proof_start [partialMain, terms]
  intro j
  have h := h_holds j
  simpa only [TermsSpec, eval_vector, Fin.getElem_fin, Vector.getElem_map,
    Vector.getElem_mapFinRange, ProvableStruct.eval_eq_eval, Record.ext_eval,
    Expression.eval, product_metadata_length] using h

theorem partial_completeness (t f r n : Nat) [NeZero n] :
    Completeness (F P) (partialMain t f r n) (fun _ => True) := by
  circuit_proof_start [partialMain, terms]

def partialCircuit (t f r n : Nat) [NeZero n] :
    FormalCircuit (F P) (ProvableVector (TensorInput f r) t) (ProvableVector Ext n) where
  main := partialMain t f r n
  Spec := PartialSpec
  soundness := partial_soundness t f r n
  completeness := partial_completeness t f r n

theorem partial_localLength (t f r n : Nat) [NeZero n]
    (i : Var (ProvableVector (TensorInput f r) t) (F P)) :
    (partialMain t f r n i).localLength 0 = n * (t * (6 * f + 3 * r + 6) + 3) := by
  simp [partialMain, circuit_norm]

theorem partial_cells_bound (n : Nat) (hn : n ≤ 256) : 3 * n ≤ 768 := by omega

def sourceRecipe {t f r : Nat} (i : ProvableVector (TensorInput f r) t (F P)) : RF Cb.Gl.E :=
  ⟨i.toList.map tensorRecipe⟩

/-- The decoder binds source coefficients and the schedule binds the gamma/factor cells.
The result equality is then a theorem, not part of either binding premise. -/
theorem terms_refines {t f r j : Nat} (i : ProvableVector (TensorInput f r) t (F P))
    (o : Ext (F P)) (h : TermsSpec j i o) (door : Form)
    (gamma : List OnBytes.E) (times : OnBytes.E)
    (shared : ∀ a ∈ i.toList,
      a.gamma.toList.map toE = gamma.map OnBytes.Model.Reading.gl.val ∧
        toE a.times = OnBytes.Model.Reading.gl.val times)
    (decode : Reads OnBytes.Model.Reading.gl (sourceRecipe i) door)
    (hf : ∀ v ∈ door.tensors, gamma.length ≤ v.vars ∧ v.InOrder)
    (hr : ∀ a ∈ (sourceRecipe i).tensors, gamma.length ≤ a.vars) :
    toE o = OnBytes.Model.Reading.gl.val ((door.fixLow gamma times).entry j) := by
  have hh := reads_fixLow OnBytes.Model.Reading.gl decode gamma times hf hr j
  rw [← hh]
  rw [h]
  simp only [RF.val, RF.fixLow, sourceRecipe, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro a ha
  rw [(shared a ha).1, (shared a ha).2]

theorem fixK_append (ps : List (Cb.Gl.E × Cb.Gl.E)) (a b : List Cb.Gl.E) :
    fixK ps (a ++ b) = fixK ps a * fixK (ps.drop a.length) b := by
  induction a generalizing ps with
  | nil => simp [fixK]
  | cons x a ih =>
    cases ps with
    | nil => simp [fixK]
    | cons p ps => simp [fixK, ih, mul_assoc]

theorem tensor_fixLow_append (v : RT Cb.Gl.E) (a b : List Cb.Gl.E) (s t : Cb.Gl.E) :
    (v.fixLow a s).fixLow b t = v.fixLow (a ++ b) (s * t) := by
  cases v
  simp only [RT.fixLow, List.length_append, List.drop_drop, fixK_append]
  congr 1; ring

/-! ## Linear value semantics for an arbitrary sequence of later folds -/

abbrev readE : OnBytes.E → Cb.Gl.E := OnBytes.Model.Reading.gl.val

def FoldValue (g : List OnBytes.E) (t : OnBytes.E) (v : Nat → Cb.Gl.E) : Nat → Cb.Gl.E :=
  fun j => lowSum OnBytes.Model.Reading.gl g j v * readE t

theorem foldValue_add (g : List OnBytes.E) (t : OnBytes.E) (v w : Nat → Cb.Gl.E) :
    FoldValue g t (fun j => v j + w j) =
      fun j => FoldValue g t v j + FoldValue g t w j := by
  funext j
  simp only [FoldValue, lowSum_add, add_mul]

theorem foldValue_scale (g : List OnBytes.E) (t : OnBytes.E) (v : Nat → Cb.Gl.E)
    (s : Cb.Gl.E) :
    FoldValue g t (fun j => v j * s) = fun j => FoldValue g t v j * s := by
  funext j
  rw [FoldValue, lowSum_mul]
  simp only [FoldValue]
  ring

structure Fold where
  gamma : List OnBytes.E
  times : OnBytes.E

def foldGamma (as : List Fold) : List Cb.Gl.E :=
  as.flatMap fun a => a.gamma.map OnBytes.Model.Reading.gl.val

def foldScale (as : List Fold) : Cb.Gl.E :=
  (as.map fun a => OnBytes.Model.Reading.gl.val a.times).prod

def settleTensor : List Fold → RT Cb.Gl.E → RT Cb.Gl.E
  | [], v => v
  | a :: as, v => settleTensor as
      (v.fixLow (a.gamma.map OnBytes.Model.Reading.gl.val) (OnBytes.Model.Reading.gl.val a.times))

/-- Consecutive low folds without intervening coordinate insertions can be combined.
This applies to K12 stages, not to the intervening link closings. -/
theorem settleTensor_eq (as : List Fold) (v : RT Cb.Gl.E) :
    settleTensor as v = v.fixLow (foldGamma as) (foldScale as) := by
  induction as generalizing v with
  | nil =>
    cases v
    simp [settleTensor, foldGamma, foldScale, RT.fixLow, fixK]
  | cons a as ih =>
    rw [settleTensor, ih, tensor_fixLow_append]
    rfl

def settleValue : List Fold → (Nat → Cb.Gl.E) → Nat → Cb.Gl.E
  | [], v => v
  | a :: as, v => settleValue as (FoldValue a.gamma a.times v)

def settleForm : List Fold → Form → Form
  | [], f => f
  | a :: as, f => settleForm as (f.fixLow a.gamma a.times)

/-- A shape premise, owned by Prox's plan-shape invariant. This is not a value equality. -/
def FoldGuards : List Fold → Form → Prop
  | [], _ => True
  | a :: as, f =>
      (∀ v ∈ f.tensors, a.gamma.length ≤ v.vars ∧ v.InOrder) ∧
      FoldGuards as (f.fixLow a.gamma a.times)

theorem settleForm_value (as : List Fold) (f : Form) (h : FoldGuards as f) :
    (fun j => readE ((settleForm as f).entry j)) =
      settleValue as (fun j => readE (f.entry j)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [settleForm, ih _ h.2]
    change settleValue as _ = settleValue as _
    congr 1
    funext j
    exact Form.fixLow_val OnBytes.Model.Reading.gl f a.gamma a.times (h.1) j

theorem settleValue_add (as : List Fold) (v w : Nat → Cb.Gl.E) :
    settleValue as (fun j => v j + w j) =
      fun j => settleValue as v j + settleValue as w j := by
  induction as generalizing v w with
  | nil => rfl
  | cons a as ih =>
    simp only [settleValue, foldValue_add]
    exact ih _ _

theorem settleValue_scale (as : List Fold) (v : Nat → Cb.Gl.E) (s : Cb.Gl.E) :
    settleValue as (fun j => v j * s) = fun j => settleValue as v j * s := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih =>
    simp only [settleValue, foldValue_scale]
    exact ih _

theorem settleValue_sum {α : Type} (as : List Fold) (xs : List α)
    (v : α → Nat → Cb.Gl.E) :
    settleValue as (fun j => (xs.map fun x => v x j).sum) =
      fun j => (xs.map fun x => settleValue as (v x) j).sum := by
  induction xs with
  | nil =>
    have hz : settleValue as (fun _ => 0) = fun _ => 0 := by
      have hs := settleValue_scale as (fun _ => 0) 0
      simpa using hs
    simpa using hz
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [settleValue_add, ih]

/-- The same argument covers initial forms, entry terms and dense slices: only entry readings
are used. `internal` is K12's own contribution and is included exactly once. -/
theorem partials_sum (as : List Fold) (links : List Form) (internal actual : Form)
    (decomposition : ∀ j, readE (actual.entry j) =
      (links.map fun f => readE (f.entry j)).sum + readE (internal.entry j))
    (hactual : FoldGuards as actual) (j : Nat) :
    readE ((settleForm as actual).entry j) =
      (links.map fun f => settleValue as (fun k => readE (f.entry k)) j).sum +
        settleValue as (fun k => readE (internal.entry k)) j := by
  have hd : (fun j => readE (actual.entry j)) =
      (fun j => (links.map fun f => readE (f.entry j)).sum + readE (internal.entry j)) :=
    funext decomposition
  have hv := congrFun (settleForm_value as actual hactual) j
  rw [hd, settleValue_add, settleValue_sum] at hv
  exact hv

/-- Actual dense cells, read as field values. The tensor dimension is a shape fact;
entries need not be structurally replayed. -/
theorem dense_read (f : Form) (r j : Nat)
    (hv : ∀ v ∈ f.tensors, v.vars = r) (hj : j < 2 ^ r) :
    OnBytes.Slice.toE ((K12.dense f r).getD j Fmt.Fld.zeroE) = readE (f.entry j) := by
  have hw := Form.writeOut_val OnBytes.Model.Reading.gl f r hv j hj
  have hs : j < (f.writeOut r).size := by omega
  simpa [K12.dense, Array.getD, hs, readE, OnBytes.Model.Reading.gl] using hw.2

/-- Soundness of the complete partial-vector circuit against upstream dense/fixLow.
Only the decoded source recipe, common draws and shape are premises. -/
theorem partial_dense {t f r n : Nat} (i : ProvableVector (TensorInput f r) t (F P))
    (o : ProvableVector Ext n (F P)) (h : PartialSpec i o) (hn : n = 2 ^ r)
    (door : Form) (gamma : List OnBytes.E) (times : OnBytes.E)
    (shared : ∀ a ∈ i.toList,
      a.gamma.toList.map toE = gamma.map OnBytes.Model.Reading.gl.val ∧
        toE a.times = OnBytes.Model.Reading.gl.val times)
    (decode : Reads OnBytes.Model.Reading.gl (sourceRecipe i) door)
    (hf : ∀ v ∈ door.tensors, gamma.length ≤ v.vars ∧ v.InOrder)
    (hr : ∀ a ∈ (sourceRecipe i).tensors, gamma.length ≤ a.vars)
    (shape : ∀ v ∈ (door.fixLow gamma times).tensors, v.vars = r) (j : Fin n) :
    toE o[j] = OnBytes.Slice.toE
      ((K12.dense (door.fixLow gamma times) r).getD j.val Fmt.Fld.zeroE) := by
  rw [dense_read _ _ _ shape (by rw [← hn]; exact j.isLt)]
  exact terms_refines i o[j] (h j) door gamma times shared decode hf hr

/-- Reads alone cannot identify raw words. The canonicality premise is deliberate. -/
theorem words_eq_of_value (o : Ext (F P)) (w : Fmt.M1.E)
    (canonical : Fmt.Fld.two.okE w = true) (h : toE o = OnBytes.Slice.toE w) :
    K12Base.words o = w := by
  apply OnBytes.Slice.toE_inj _ _ (okE_ofE _) canonical
  simpa only [K12Base.words, OnBytes.Slice.toE_ofE] using h

/-- The final zero-row fold belongs to the schedule, after all K12 folds. -/
def baseFold : Fold := ⟨[OnBytes.zeroE], OnBytes.oneE⟩

theorem base_dense_sum (links : List Form) (internal : Form) (row : GroupRow)
    (as : List Fold) (r j : Nat)
    (decomposition : ∀ j, readE (row.c.entry j) =
      (links.map fun f => readE (f.entry j)).sum + readE (internal.entry j))
    (hg : FoldGuards (as ++ [baseFold]) row.c)
    (hv : ∀ v ∈ (settleForm (as ++ [baseFold]) row.c).tensors, v.vars = r)
    (hj : j < 2 ^ r) :
    OnBytes.Slice.toE ((K12.dense (settleForm (as ++ [baseFold]) row.c) r).getD j
      Fmt.Fld.zeroE) =
      (links.map fun f => settleValue (as ++ [baseFold])
        (fun q => readE (f.entry q)) j).sum +
      settleValue (as ++ [baseFold]) (fun q => readE (internal.entry q)) j := by
  rw [dense_read _ _ _ hv hj]
  exact partials_sum _ _ _ _ decomposition hg j

/-- Directly names BASE's actual `claimAt`, including its final row-variable fix.
The decomposition is at the last K12 row; earlier per-link fold propagation is `partials_sum`.
-/
theorem claimAt_sum (K : Codes) (cur : OnBytes.Params.IoppStage) (row : GroupRow) (code : Code)
    (cl : Prox.BaseClaim) (hc : K.base[cur.code]? = some code)
    (hcl : K12.claimAt K cur row = some cl)
    (links : List Form) (internal : Form)
    (decomposition : ∀ j, readE (row.c.entry j) =
      (links.map fun f => readE (f.entry j)).sum + readE (internal.entry j))
    (hg : FoldGuards [baseFold] row.c)
    (hv : ∀ v ∈ (row.c.fixLow [OnBytes.zeroE]).tensors,
      v.vars = ceilLog2 code.ell) (j : Nat) (hj : j < 2 ^ ceilLog2 code.ell) :
    OnBytes.Slice.toE (cl.c.getD j Fmt.Fld.zeroE) =
      (links.map fun f => settleValue [baseFold] (fun q => readE (f.entry q)) j).sum +
        settleValue [baseFold] (fun q => readE (internal.entry q)) j := by
  unfold K12.claimAt at hcl
  rw [hc] at hcl
  by_cases hb : (cur.k != 0 || !row.kept.isEmpty) = true
  · simp [hb] at hcl
  · have he : cl = ⟨K12.dense (row.c.fixLow [OnBytes.zeroE]) (ceilLog2 code.ell),
        row.d.map (·.triple), row.target.triple⟩ := by simpa [hb] using hcl.symm
    rw [he]
    exact base_dense_sum links internal row [] (ceilLog2 code.ell) j decomposition hg hv hj

/-! ## Later link closings: row choices change scalars, never door slices -/

-- Keep metadata projection proofs at upstream's normal recursion bound. The larger
-- bound above is for CLean vector elaboration, not symbolic UInt64 normalization.
set_option maxRecDepth 1000

/-- The request builder's main cut has no row bits. This is not the K12 stage cut. -/
theorem req_main_cut (s : OnBytes.Params.ReqShape) (l : Nat) (alive : List ReqAlive) :
    (reqGroupAt s l alive).1.target.main = ⟨.main, 0, 0⟩ := rfl

theorem stage_main_bits (code maskCode k h answers : Nat) :
    (switchTargetStage code maskCode k h answers).main.bits = k := rfl

/-- A dense variable above the fixed prefix cannot cause a slice fold. -/
theorem uncut_of_lower (v : Tensor) (g : List OnBytes.E)
    (h : ∀ d ∈ v.denseVars, g.length ≤ d) : v.sliceIsCut g.length = false := by
  simp only [Tensor.sliceIsCut, List.any_eq_false, decide_eq_true_eq]
  intro d hd
  exact Nat.not_lt.mpr (h d hd)

theorem scale_uncut (v : Tensor) (x : OnBytes.E) (g : List OnBytes.E)
    (h : v.sliceIsCut g.length = false) :
    (v.scale x).sliceIsCut g.length = false := by
  unfold Tensor.sliceIsCut at h ⊢
  rw [Tensor.denseVars_scale]
  exact h

theorem scale_storage (v : Tensor) (x : OnBytes.E) :
    (v.scale x).values = v.values ∧ (v.scale x).first = v.first ∧
      (v.scale x).denseVars = v.denseVars := by
  refine ⟨?_, ?_, Tensor.denseVars_scale v x⟩
  · unfold Tensor.scale; rfl
  · unfold Tensor.scale; rfl

theorem sliceOf_scale (v : Tensor) (x : OnBytes.E) :
    K10Delta.sliceOf (v.scale x) = K10Delta.sliceOf v := by
  unfold K10Delta.sliceOf Tensor.scale
  rfl

theorem sliceOf_insertChoice (v : Tensor) (pos count value : Nat) :
    K10Delta.sliceOf (v.insertChoice pos count value) = K10Delta.sliceOf v := by
  simp only [K10Delta.sliceOf, Tensor.insertChoice, List.isEmpty_map, List.length_map]

/-- The explicit scalar-only implementation. No slice access or interpolation occurs here. -/
def scalarFold (v : Tensor) (g : List OnBytes.E) : Tensor :=
  { scalar := (fixPairs v.pairs g v.scalar).1
    pairs := v.pairs.drop g.length
    denseVars := v.denseVars.map (· - g.length)
    values := v.values
    first := v.first }

theorem scalarFold_eq (v : Tensor) (g : List OnBytes.E)
    (h : v.sliceIsCut g.length = false) : scalarFold v g = v.fixLow g := by
  have hp := (fixPairs_val OnBytes.Model.Reading.gl v.pairs g v.scalar).2
  unfold scalarFold Tensor.fixLow
  rw [if_neg (by simp [h])]
  dsimp only
  rw [hp]

/-- The scalar is the old scalar times fixK of the public pairs. -/
theorem fixPairs_fixK (ps : List (OnBytes.E × OnBytes.E)) (g : List OnBytes.E)
    (s : OnBytes.E) :
    readE (fixPairs ps g s).1 =
      readE s * fixK (ps.map (readP OnBytes.Model.Reading.gl))
        (g.map OnBytes.Model.Reading.gl.val) := by
  induction ps generalizing g s with
  | nil =>
    rw [fixPairs_nil_left_fun]
    cases g <;> simp only [List.map_nil, List.map_cons, fixK, mul_one]
  | cons p ps ih =>
    cases g with
    | nil =>
      rw [fixPairs_nil_right_fun]
      simp only [List.map_nil, List.map_cons, fixK, mul_one]
    | cons x xs =>
      rw [fixPairs_cons_fun]
      dsimp only
      rw [ih]
      simp only [List.map_cons, fixK, readP, readE,
        OnBytes.Model.Reading.gl.mul, OnBytes.Model.Reading.gl.add,
        OnBytes.Model.Reading.gl.sub]
      ring

theorem insertChoice_lower (v : Tensor) (pos count value lower : Nat)
    (h : ∀ d ∈ v.denseVars, lower ≤ d) :
    ∀ d ∈ (v.insertChoice pos count value).denseVars, lower ≤ d := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  have := h a ha
  split <;> omega

theorem insertChoice_above (v : Tensor) (pos count value : Nat)
    (h : ∀ d ∈ v.denseVars, pos ≤ d) :
    ∀ d ∈ (v.insertChoice pos count value).denseVars, pos + count ≤ d := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  simpa only [if_pos (h a ha)] using Nat.add_le_add_right (h a ha) count

/-- Layout and draws of one later closing. Proof fields are shape facts, not value verdicts.
The batch weight is separate from the closing epsilon. -/
structure Closing where
  vars : Nat
  rowBits : Nat
  tableBits : Nat
  groupBits : Nat
  first : Nat
  weight : OnBytes.E
  fold : Fold
  row_le : rowBits ≤ groupBits
  gamma_len : fold.gamma.length = groupBits

/-- Tensor projection of switchLift with main.bits = 0, then addFormTo's insertion/scale. -/
def Closing.liftTensor (c : Closing) (v : Tensor) : Tensor :=
  (((v.insertChoice 0 c.rowBits 0).insertChoice (c.vars + c.rowBits)
    (c.tableBits - (c.vars + c.rowBits)) 0).insertChoice c.rowBits
      (c.groupBits - c.rowBits) (c.first / 2 ^ c.rowBits)).scale c.weight

def Closing.liftForm (c : Closing) (f : Form) : Form :=
  ((OnBytes.switchLift f c.vars ⟨.main, 0, 0⟩ c.rowBits c.tableBits).insertChoice
    c.rowBits (c.groupBits - c.rowBits) (c.first / 2 ^ c.rowBits)).scale c.weight

theorem Closing.liftForm_tensors (c : Closing) (f : Form) :
    (c.liftForm f).tensors = f.tensors.map c.liftTensor := by
  simp only [Closing.liftForm, OnBytes.switchLift, Form.insertChoice, Form.scale,
    List.map_map, Nat.sub_zero, Nat.pow_zero, Nat.zero_div]
  rfl

theorem Closing.lift_storage (c : Closing) (v : Tensor) :
    (c.liftTensor v).values = v.values ∧ (c.liftTensor v).first = v.first := by
  unfold Closing.liftTensor Tensor.scale Tensor.insertChoice
  exact ⟨rfl, rfl⟩

/-- The two actual upstream insertions put every old dense variable above the group's rows. -/
theorem Closing.dense_lower (c : Closing) (v : Tensor) :
    ∀ d ∈ (c.liftTensor v).denseVars, c.fold.gamma.length ≤ d := by
  have h0 := insertChoice_above v 0 c.rowBits 0 (fun _ _ => Nat.zero_le _)
  have h1 := insertChoice_lower (v.insertChoice 0 c.rowBits 0) (c.vars + c.rowBits)
    (c.tableBits - (c.vars + c.rowBits)) 0 c.rowBits (by simpa using h0)
  have h2 := insertChoice_above _ c.rowBits (c.groupBits - c.rowBits)
    (c.first / 2 ^ c.rowBits) h1
  simpa only [Closing.liftTensor, Tensor.scale, c.gamma_len,
    Nat.add_sub_of_le c.row_le] using h2

theorem Closing.uncut (c : Closing) (v : Tensor) :
    ((c.liftTensor v).scale c.fold.times).sliceIsCut c.fold.gamma.length = false :=
  scale_uncut (c.liftTensor v) c.fold.times c.fold.gamma
    (uncut_of_lower (c.liftTensor v) c.fold.gamma (c.dense_lower v))

/-- A closing's arithmetic updates just a scalar and public pair/variable metadata. -/
def Closing.stepTensor (c : Closing) (v : Tensor) : Tensor :=
  scalarFold ((c.liftTensor v).scale c.fold.times) c.fold.gamma

theorem Closing.stepTensor_eq (c : Closing) (v : Tensor) :
    c.stepTensor v = ((c.liftTensor v).scale c.fold.times).fixLow c.fold.gamma :=
  scalarFold_eq ((c.liftTensor v).scale c.fold.times) c.fold.gamma (c.uncut v)

/-- Raw slice preservation, plus the dense-variable renumbering after the row fold. -/
theorem Closing.slice_unchanged (c : Closing) (v : Tensor) :
    (c.stepTensor v).values = v.values ∧ (c.stepTensor v).first = v.first ∧
    (c.stepTensor v).denseVars =
      (c.liftTensor v).denseVars.map (· - c.groupBits) := by
  rw [c.stepTensor_eq v]
  obtain ⟨h1, h2, h3⟩ := K10Delta.fixLow_uncut
    ((c.liftTensor v).scale c.fold.times) c.fold.gamma (c.uncut v)
  have hs := scale_storage (c.liftTensor v) c.fold.times
  have hl := c.lift_storage v
  refine ⟨h1.trans (hs.1.trans hl.1), h2.trans (hs.2.1.trans hl.2), ?_⟩
  rw [hs.2.2, c.gamma_len] at h3
  exact h3

theorem Closing.scalar_value (c : Closing) (v : Tensor) :
    readE (c.stepTensor v).scalar =
      (readE v.scalar * readE c.weight * readE c.fold.times) *
        fixK ((c.liftTensor v).pairs.map (readP OnBytes.Model.Reading.gl))
          (c.fold.gamma.map OnBytes.Model.Reading.gl.val) := by
  rw [Closing.stepTensor, scalarFold, fixPairs_fixK]
  simp only [Closing.liftTensor, Tensor.scale, Tensor.insertChoice, readE,
    OnBytes.Model.Reading.gl.mul]

/-- Preserve the stored slice in normalized Batch format as well as in upstream raw storage. -/
theorem Closing.normalized_slice (c : Closing) (v : Tensor) :
    K10Delta.sliceOf (c.stepTensor v) = K10Delta.sliceOf v := by
  rw [c.stepTensor_eq, K10Delta.sliceOf_fixLow_uncut
    ((c.liftTensor v).scale c.fold.times) c.fold.gamma (c.uncut v)]
  rw [sliceOf_scale, Closing.liftTensor, sliceOf_scale, sliceOf_insertChoice,
    sliceOf_insertChoice, sliceOf_insertChoice]

/-- Keep upstream's single-entry fold; tensors use only scalarFold. -/
def Closing.stepForm (c : Closing) (f : Form) : Form :=
  { (c.liftForm f).fixLowPlain c.fold.gamma c.fold.times with
    tensors := f.tensors.map c.stepTensor }

theorem Closing.stepForm_eq_plain (c : Closing) (f : Form) :
    c.stepForm f = (c.liftForm f).fixLowPlain c.fold.gamma c.fold.times := by
  have ht : f.tensors.map c.stepTensor =
      ((c.liftForm f).fixLowPlain c.fold.gamma c.fold.times).tensors := by
    simp only [Form.fixLowPlain, c.liftForm_tensors, List.map_map]
    exact List.map_congr_left fun v _ => c.stepTensor_eq v
  unfold Closing.stepForm
  rw [ht]

/-- Soundness of scalar-only closing arithmetic against the fast upstream Form.fixLow. -/
theorem Closing.stepForm_value (c : Closing) (f : Form)
    (h : K10Delta.FixOk c.fold.gamma (c.liftForm f)) (j : Nat) :
    readE ((c.stepForm f).entry j) =
      readE (((c.liftForm f).fixLow c.fold.gamma c.fold.times).entry j) := by
  rw [c.stepForm_eq_plain]
  exact (Form.fixLowPlain_val OnBytes.Model.Reading.gl _ _ _ h j).trans
    (Form.fixLow_val OnBytes.Model.Reading.gl _ _ _ h j).symm

theorem Closing.liftForm_plus (c : Closing) (f g : Form) :
    c.liftForm (f.plus g) = (c.liftForm f).plus (c.liftForm g) := by
  simp only [Closing.liftForm, OnBytes.switchLift, Form.insertChoice, Form.scale,
    Form.plus, List.map_append]

/-- Use Batch's published linearity law for the scalar-only implementation too. -/
theorem Closing.stepForm_plus_val (c : Closing) (f g : Form)
    (hf : K10Delta.FixOk c.fold.gamma (c.liftForm f))
    (hg : K10Delta.FixOk c.fold.gamma (c.liftForm g)) (j : Nat) :
    readE ((c.stepForm (f.plus g)).entry j) =
      readE ((c.stepForm f).entry j) + readE ((c.stepForm g).entry j) := by
  have hfg : K10Delta.FixOk c.fold.gamma (c.liftForm (f.plus g)) := by
    rw [c.liftForm_plus]
    exact K10Delta.fixOk_plus hf hg
  rw [c.stepForm_value _ hfg, c.stepForm_value _ hf, c.stepForm_value _ hg,
    c.liftForm_plus]
  exact K10Delta.fixLow_plus_val OnBytes.Model.Reading.gl _ _ _ _ hf hg j

theorem fixK_take (ps : List (Cb.Gl.E × Cb.Gl.E)) (g : List Cb.Gl.E) :
    fixK (ps.take g.length) g = fixK ps g := by
  induction g generalizing ps with
  | nil => cases ps <;> rfl
  | cons x xs ih =>
    cases ps with
    | nil => rfl
    | cons p ps => simp only [List.length_cons, List.take_succ_cons, fixK, ih]

/-- The existing proved arithmetic circuit at r = 0 computes one scalar factor once;
the dense slice is not an input to this circuit. -/
theorem tensor_scalar_value {f : Nat} (i : TensorInput f 0 (F P)) (o : Ext (F P))
    (h : TensorSpec 0 i o) :
    toE o = toE i.scalar * toE i.times *
      fixK (pairsOf i.low) (i.gamma.toList.map toE) := by
  have hh : pairsOf i.high = [] := List.eq_nil_of_length_eq_zero (by simp [pairsOf])
  have hl : (pairsOf i.low).length = f := by simp [pairsOf]
  unfold TensorSpec RT.val RT.fixLow tensorRecipe at h
  have hd : (pairsOf i.low).drop f = [] := by
    simpa only [hl] using (List.drop_length (l := pairsOf i.low))
  rw [hh, List.append_nil, show (i.gamma.toList.map toE).length = f by simp, hd,
    wVal_nil, mul_one] at h
  exact h

/-- Bind the scalar circuit to an actual lifted door tensor and the carried draws.
The public low pairs are just the prefix; no dense slice is folded at a later closing. -/
theorem Closing.scalar_of_circuit (c : Closing) (v : Tensor)
    (i : TensorInput c.fold.gamma.length 0 (F P)) (o : Ext (F P))
    (h : TensorSpec 0 i o)
    (hs : toE i.scalar = readE (c.liftTensor v).scalar)
    (ht : toE i.times = readE c.fold.times)
    (hg : i.gamma.toList.map toE = c.fold.gamma.map OnBytes.Model.Reading.gl.val)
    (hp : pairsOf i.low = ((c.liftTensor v).pairs.map
      (readP OnBytes.Model.Reading.gl)).take c.fold.gamma.length) :
    toE o = readE (c.stepTensor v).scalar := by
  have hk := fixK_take ((c.liftTensor v).pairs.map (readP OnBytes.Model.Reading.gl))
    (c.fold.gamma.map OnBytes.Model.Reading.gl.val)
  simp only [List.length_map] at hk
  rw [tensor_scalar_value i o h, hs, ht, hg, hp, hk]
  rw [Closing.stepTensor, scalarFold, fixPairs_fixK]
  simp only [Tensor.scale, readE, OnBytes.Model.Reading.gl.mul]

/-- Successive closings include their coordinate insertions. No gamma concatenation here. -/
def settleClosings : List Closing → Form → Form
  | [], f => f
  | c :: cs, f => settleClosings cs (c.stepForm f)

theorem settleClosings_slices (cs : List Closing) (f : Form) :
    ((settleClosings cs f).tensors.map K10Delta.sliceOf) =
      f.tensors.map K10Delta.sliceOf := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [settleClosings, ih]
    simp only [Closing.stepForm, List.map_map, Function.comp_def, c.normalized_slice]

/-- Later closings and K12's slice-cutting stages have different semantics. -/
structure Schedule where
  closings : List Closing
  stages : List Fold

def Schedule.value (a : Schedule) (f : Form) : Nat → Cb.Gl.E :=
  settleValue a.stages (fun j => readE ((settleClosings a.closings f).entry j))

/-! ## Batch's concrete Delta and the collision-tolerant carried state -/

theorem delta_settle_value (d : DeltaI) (door : Form)
    (gamma : List OnBytes.E) (eps : OnBytes.E) (hs : DeltaSpec d door gamma eps)
    (as : List Fold) :
    settleValue as (fun j => readE (d.raw.toForm.entry j)) =
      settleValue as (fun j => readE ((door.fixLow gamma eps).entry j)) := by
  have h : (fun j => readE (d.raw.toForm.entry j)) =
      fun j => readE ((door.fixLow gamma eps).entry j) :=
    funext fun j => hs _ OnBytes.Model.Reading.gl j
  rw [h]

/-- The actual published format's exact size, without assuming position/seed fields. -/
theorem delta_cells (d : DeltaI) :
    (DeltaI.blob.cells d).length =
      K10Delta.deltaCells d.raw + K10Delta.keptCells d.kept :=
  K10Delta.blob_cells d

structure State (k n : Nat) where
  cursor : Nat
  sum : Fin n → Cb.Gl.E
  folds : Fin k → Schedule
  delta : Fin k → DeltaI

abbrev Core (k n : Nat) := Nat × (Fin n → Cb.Gl.E) × (Fin k → Schedule)

def split (k n : Nat) : PartSplit (State k n) (Core k n) 0 k :=
  PartSplit.ofComponents (fun s => (s.cursor, s.sum, s.folds)) (fun _ => Fin.elim0)
    (fun _ => Fin.elim0) (fun _ => DeltaI.blob) (fun i s => s.delta i)
    (by
      intro s t hc _ _ hd
      cases s; cases t
      simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      congr
      exact funext hd)

def relation (k n : Nat) (Cells : TypeMap) [ProvableType Cells]
    (H : CutHashI) (hH : H.InStatement)
    (abs : Cells (F P) → Core k n)
    (view : Cells (F P) → PartView 0 k) : StateRelR (State k n) :=
  StateRelR.ofParts Cells H hH abs view (split k n)

theorem delta_read (k n : Nat) {Cells : TypeMap} [ProvableType Cells]
    (H : CutHashI) (hH : H.InStatement)
    (abs : Cells (F P) → Core k n)
    (view : Cells (F P) → PartView 0 k) {x : Cells (F P)} {s : State k n}
    (hr : (relation k n Cells H hH abs view).Rel x s) (i : Fin k) (d : DeltaI)
    (hd : (view x).handle i = DeltaI.blob.handle H d) :
    d = s.delta i ∨ HashCollision :=
  ofComponents_read H hH abs view _ _ _ _ _ _ hr i hd

theorem relation_unique (k n : Nat) {Cells : TypeMap} [ProvableType Cells]
    (H : CutHashI) (hH : H.InStatement)
    (abs : Cells (F P) → Core k n)
    (view : Cells (F P) → PartView 0 k) (x : Cells (F P)) (s t : State k n)
    (hs : (relation k n Cells H hH abs view).Rel x s)
    (ht : (relation k n Cells H hH abs view).Rel x t) :
    s = t ∨ HashCollision :=
  partRel_unique H hH abs view (split k n) x s t hs ht

def contribution {k n : Nat} (s : State k n) (i : Fin k) (j : Fin n) : Cb.Gl.E :=
  (s.folds i).value (s.delta i).raw.toForm j.val

def advance {k n : Nat} (s : State k n) (i : Fin k) : State k n :=
  { s with cursor := s.cursor + 1, sum := fun j => s.sum j + contribution s i j }

/-- One step consumes exactly the Delta at the cursor. All challenge history and every
handle/component stay fixed. The cap is the number of steps, never a field unrolling. -/
def seq (k n : Nat) : SeqSpec where
  σ := State k n
  len := k
  ω _ := Unit
  inh _ := ⟨()⟩
  step p s _ := if h : p < k then
    if s.cursor = p then some (advance s ⟨p, h⟩) else none
    else none

theorem seq_step (k n : Nat) (p : Fin k) (s : State k n)
    (hc : s.cursor = p.val) :
    (seq k n).step p.val s () = some (advance s p) := by
  simp [seq, p.isLt, hc]

/-- Authentication plus computed partial values gives the actual semantic step, or collision.
No read is asserted to equal the source Delta without the contract's read theorem. -/
theorem authenticated_step (k n : Nat) {Cells : TypeMap} [ProvableType Cells]
    (H : CutHashI) (hH : H.InStatement) (abs : Cells (F P) → Core k n)
    (view : Cells (F P) → PartView 0 k) {x : Cells (F P)} {s : State k n}
    (hr : (relation k n Cells H hH abs view).Rel x s) (p : Fin k) (d : DeltaI)
    (hd : (view x).handle p = DeltaI.blob.handle H d) (part : Fin n → Cb.Gl.E)
    (hp : ∀ j, part j = (s.folds p).value d.raw.toForm j.val) :
    (∀ j, s.sum j + part j = (advance s p).sum j) ∨ HashCollision := by
  rcases delta_read k n H hH abs view hr p d hd with he | hc
  · subst d
    exact Or.inl (fun j => by rw [hp j]; rfl)
  · exact Or.inr hc

theorem advance_relation (k n : Nat) {Cells : TypeMap} [ProvableType Cells]
    (H : CutHashI) (hH : H.InStatement) (abs : Cells (F P) → Core k n)
    (view : Cells (F P) → PartView 0 k) {x x' : Cells (F P)} {s : State k n}
    (hr : (relation k n Cells H hH abs view).Rel x s) (p : Fin k)
    (part : Fin n → Cb.Gl.E)
    (hp : ∀ j, s.sum j + part j = (advance s p).sum j)
    (hc : abs x' = (s.cursor + 1, (fun j => s.sum j + part j), s.folds))
    (handles : ∀ i, (view x').handle i = (view x).handle i) :
    (relation k n Cells H hH abs view).Rel x' (advance s p) := by
  apply partRel_frame H abs view (split k n)
    (fun j => Fin.elim0 j) (fun _ => False) hr
  · change ((advance s p).cursor, (advance s p).sum, (advance s p).folds) = abs x'
    rw [hc]
    exact congrArg (fun v => (s.cursor + 1, v, s.folds)) (funext hp).symm
  · intro j; exact Fin.elim0 j
  · intro j; exact Fin.elim0 j
  · intro _ hf; exact hf.elim
  · intro i _
    exact ⟨handles i, rfl⟩

theorem advance_segment (k n : Nat) (p : Fin k) (s : State k n)
    (hc : s.cursor = p.val) :
    (seq k n).Segment p.val (p.val + 1) s (advance s p) := by
  refine ⟨fun _ => (), ?_⟩
  simp only [show p.val + 1 - p.val = 1 by omega, SeqSpec.runFrom]
  rw [seq_step k n p s hc]
  rfl

/-! G2 adapter: the semantic step duty is fixed here; the format-specific reader and
entry/exit cut-hash circuits are passed by the assembling lane. They must prove their duties;
neither a hash's collision freedom nor `Honest` is assumed. -/

section G2

variable (k n : Nat) (Cells : TypeMap) [ProvableType Cells]
  (H : CutHashI) (hH : H.InStatement) (abs : Cells (F P) → Core k n)
  (view : Cells (F P) → PartView 0 k)
  {N L nP nO : Nat} (cuts : Cuts (seq k n) N)
  (sb : StateBytes Cells L)
  (Start Finish : PubIn nP nO (F P) → Cells (F P) → Prop) (i : Fin N)

/-- A one-shape settle kind. One VM step is one Delta, at arbitrary chunk cap `cap`.
This is a format-independent interface, not a concrete blob reader/export instance. -/
abbrev Kind (cap : Nat) (name : String) :=
  Pilot.ChunkVm.Kind nP nO (relation k n Cells H hH abs view) cuts sb Start Finish i
    Cells (relation k n Cells H hH abs view).Rel 1 cap name

theorem stepOK (cap : Nat) (row : Nat) (x x' : Cells (F P))
    (step : ∀ s, (relation k n Cells H hH abs view).Rel x s →
      (∃ p : Fin k, p.val = cuts.pos i.val + (row - 1) ∧ s.cursor = p.val ∧
        (relation k n Cells H hH abs view).Rel x' (advance s p)) ∨ HashCollision) :
    Pilot.ChunkVm.StepOK cuts i (relation k n Cells H hH abs view).Rel 1 cap row x x' := by
  intro hrow hcap s hs
  rcases step s hs with ⟨p, hp, hc, ho⟩ | he
  · left
    refine ⟨advance s p, ho, ?_⟩
    have hg := advance_segment k n p s hc
    simpa only [Nat.mul_one, hp,
      show cuts.pos i.val + (row - 1) + 1 = cuts.pos i.val + row by omega] using hg
  · exact Or.inr he

/-- Generic G2 soundness, usable once the actual reader and cut-hash circuits have filled `Kind`.
The ensemble must contain its own blob/hash producer tables (the closed-chunk rule). -/
theorem chunkSoundR (cap : Nat) (name : String)
    (K : Kind k n Cells H hH abs view cuts sb Start Finish i cap name)
    {balance : Balance (F P)} (ens : SoundVmEnsemble (F P) (ChunkPub nP nO) balance)
    (hv : ens.verifier = K.vm.verifier)
    (hA : ∀ component ∈ ens.tables, ∀ input data, component.Assumptions input data) :
    ens.ensemble.Soundness balance (fun _ _ => True)
      (ChunkSpecR (relation k n Cells H hH abs view) cuts sb Start Finish i) :=
  K.soundness ens hv hA

end G2

end FlashVerify.Lane.Prox.K12Settle
