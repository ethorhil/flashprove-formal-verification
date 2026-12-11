import FlashVerify.Lane.Prox.K12DeltaRead
import FlashVerify.Lane.Prox.RecordForm

/-!
Native coefficient cells for the published Delta codec. The source coefficients
are serialized by wiring and compared with the authenticated reader's entire
output. This comparison binds single entries as well as dense tensor slices.
-/
namespace FlashVerify.Lane.Prox.K12DeltaWire

open FlashVerify.E3
open FlashVerify.Contract hiding P
open FlashVerify.Lane.Batch FlashVerify.Lane.Batch.K10Delta
open FlashVerify.Lane.Batch.K13Pile
open FlashVerify.Lane.Prox.PartState
open K12DeltaRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure TensorData (p v : Nat) (F : Type) where
  scalar : Ext F
  pairs : Vector (Pair F) p
  slice : Vector (Ext F) v
deriving ProvableStruct

structure Source (t e p v : Nat) (F : Type) where
  tensors : Vector (TensorData p v F) t
  entries : Vector (EntryCells F) e
deriving ProvableStruct

/-- Capacities can differ from the live counts of individual tensors. Only live
prefixes are encoded. Unused capacity never enters the interpreted form. -/
structure Plan (t e p v : Nat) where
  shapes : Vector TensorShape t
  tensors_lt : t < P
  entries_lt : e < P
  pairs_le : ∀ j : Fin t, shapes[j].pairs ≤ p
  slice_le : ∀ j : Fin t, shapes[j].slice ≤ v
  denseCap : Nat
  dense_le : ∀ j : Fin t, shapes[j].dense.length ≤ denseCap

def Plan.shape {t e p v : Nat} (q : Plan t e p v) : DeltaShape :=
  ⟨q.shapes.toList, e, by simpa using q.tensors_lt, q.entries_lt⟩

/-- The wire's blob: the `c` section from the plan, and an empty kept section (a closing with
no kept forms). `KeptPlan` below wires non-empty kept sections. -/
def Plan.blob {t e p v : Nat} (q : Plan t e p v) : BlobShape :=
  ⟨q.shape, [], by decide⟩

def words {α : Type} (x : Ext α) : List α := [x.c0, x.c1, x.c2]

def tensorWords {α : Type} {p v : Nat} (nat : Nat → α)
    (s : TensorShape) (x : TensorData p v α) : List α :=
  words x.scalar ++
    (nat s.pairs :: (x.pairs.toList.take s.pairs).flatMap fun a => words a.a ++ words a.b) ++
    (nat s.dense.length :: s.dense.map nat) ++
    (nat s.slice :: (x.slice.toList.take s.slice).flatMap words)

def secWords {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) : List α :=
  (nat t :: (List.finRange t).flatMap fun j => tensorWords nat q.shapes[j] x.tensors[j]) ++
    (nat e :: x.entries.toList.flatMap fun a => a.index :: words a.coeff)

/-- The blob's words: the `c` section, then the empty kept section (its length cell). -/
def sourceWords {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) : List α :=
  secWords q nat x ++ [nat 0]

def tensorRaw {p v : Nat} (s : TensorShape) (x : TensorData p v (F P)) : DeltaT :=
  ⟨element x.scalar,
    (x.pairs.toList.take s.pairs).map fun a => (element a.a, element a.b),
    s.dense, (x.slice.toList.take s.slice).map element⟩

def sourceRaw {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P)) : DeltaRaw :=
  ⟨(List.finRange t).map fun j => tensorRaw q.shapes[j] x.tensors[j],
    x.entries.toList.map fun a => (a.index.val, element a.coeff)⟩

theorem element_words (x : Ext (F P)) : Codec.e.enc (element x) = words x := by
  change [OnBytes.Slice.toF (OnBytes.Slice.ofF x.c0),
    OnBytes.Slice.toF (OnBytes.Slice.ofF x.c1),
    OnBytes.Slice.toF (OnBytes.Slice.ofF x.c2)] = [x.c0, x.c1, x.c2]
  simp only [OnBytes.Slice.toF_ofF]

theorem element_canon (x : Ext (F P)) : Codec.e.canon (element x) := by
  change FlashVerify.Log.canonE (element x)
  have h := element_canonical x
  simpa only [Fmt.Fld.okE, Fmt.Fld.ok, Fmt.Fld.p, Bool.and_eq_true,
    decide_eq_true_eq, OnBytes.E.triple, FlashVerify.Log.canonE,
    Code.pGold_eq, and_assoc] using h

theorem tensorRaw_canon {p v : Nat} (s : TensorShape) (x : TensorData p v (F P)) :
    deltaTC.canon (tensorRaw s x) := by
  refine ⟨element_canon _, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [tensorRaw, List.length_map, List.length_take, Vector.length_toList]
    exact lt_of_le_of_lt (Nat.min_le_left _ _) s.pairs_lt
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    exact ⟨element_canon _, element_canon _⟩
  · exact s.dense_lt
  · exact s.positions_lt
  · simp only [tensorRaw, List.length_map, List.length_take, Vector.length_toList]
    exact lt_of_le_of_lt (Nat.min_le_left _ _) s.slice_lt
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    exact element_canon b

theorem sourceRaw_canon {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P)) :
    deltaRawC.canon (sourceRaw q x) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa only [sourceRaw, List.length_map, List.length_finRange] using q.tensors_lt
  · intro a ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
    exact tensorRaw_canon _ _
  · simpa only [sourceRaw, List.length_map, Vector.length_toList] using q.entries_lt
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    exact ⟨show b.index.val < P from ZMod.val_lt b.index, element_canon _⟩

def sourceDelta {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P)) : DeltaI :=
  ⟨sourceRaw q x, [], sourceRaw_canon q x, ⟨by decide, fun _ h => nomatch h⟩⟩

theorem tensor_encoded {p v : Nat} (s : TensorShape) (x : TensorData p v (F P))
    (hp : s.pairs ≤ p) (hv : s.slice ≤ v) :
    deltaTC.enc (tensorRaw s x) = tensorWords (fun n => (n : F P)) s x := by
  simp [deltaTC, tensorRaw, tensorWords, isoC, prodC, listC, natC, Codec.encL,
    -List.map_take, List.flatMap_map, Function.comp_def, element_words, Nat.min_eq_left hp,
    Nat.min_eq_left hv, List.append_assoc, ← List.map_eq_flatMap]

/-- Every live scalar, pair, dense position, slice value, and single-entry index
has exactly the published codec representation. No arithmetic result is assumed. -/
theorem source_encoded {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P)) :
    DeltaI.blob.cells (sourceDelta q x) = sourceWords q (fun n => (n : F P)) x := by
  change deltaRawC.enc (sourceRaw q x) ++ (listC deltaRawC).enc [] = secWords q _ x ++ _
  congr 1
  have ht (j : Fin t) := tensor_encoded q.shapes[j] x.tensors[j] (q.pairs_le j) (q.slice_le j)
  simp only [deltaRawC, sourceRaw, isoC, prodC, listC, Codec.encL,
    List.length_map, List.length_finRange, Vector.length_toList, List.flatMap_map,
    ht, natC, element_words, ZMod.natCast_zmod_val,
    List.singleton_append, secWords]

/-- The equality tested by a serialization binding fixes the entire Delta, even
when it is later used under a hash collision alternative. -/
theorem source_eq {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P))
    (d : DeltaI) (h : DeltaI.blob.cells d = sourceWords q (fun n => (n : F P)) x) :
    d = sourceDelta q x :=
  DeltaI.blob.inj (h.trans (source_encoded q x).symm)

theorem tensorWords_length {α : Type} {p v : Nat} (nat : Nat → α)
    (s : TensorShape) (x : TensorData p v α) (hp : s.pairs ≤ p) (hv : s.slice ≤ v) :
    (tensorWords nat s x).length = 6 + 6 * s.pairs + s.dense.length + 3 * s.slice := by
  simp [tensorWords, words, List.length_flatMap, Nat.min_eq_left hp, Nat.min_eq_left hv]
  ring

theorem secWords_length {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) :
    (secWords q nat x).length = secLength q.shape := by
  rw [secLength_eq]
  have hterm (j : Fin t) := tensorWords_length nat q.shapes[j] x.tensors[j]
    (q.pairs_le j) (q.slice_le j)
  simp only [secWords, List.length_append, List.length_cons, List.length_flatMap,
    hterm, words, List.length_nil, Plan.shape]
  have hshape : ((List.finRange t).map fun j =>
      6 + 6 * q.shapes[j].pairs + q.shapes[j].dense.length + 3 * q.shapes[j].slice) =
      q.shapes.toList.map (fun s => 6 + 6 * s.pairs + s.dense.length + 3 * s.slice) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'; simp
  simp only [← hshape]
  have he : (x.entries.toList.map fun _ => (4 : Nat)).sum = 4 * e := by
    simp [List.map_const', List.sum_replicate]
    omega
  rw [he]
  ring

theorem sourceWords_length {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) :
    (sourceWords q nat x).length = blobLength q.blob := by
  rw [blobLength_eq, sourceWords, List.length_append, secWords_length]
  rfl

def sourceVector {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) : Vector α (blobLength q.blob) :=
  ⟨(sourceWords q nat x).toArray, by simp only [List.size_toArray, sourceWords_length]⟩

theorem sourceVector_toList {α : Type} {t e p v : Nat} (q : Plan t e p v)
    (nat : Nat → α) (x : Source t e p v α) :
    (sourceVector q nat x).toList = sourceWords q nat x := by
  simp [sourceVector]

theorem secWords_eval {t e p v : Nat} (q : Plan t e p v) (env : Environment (F P))
    (x : Source t e p v (Expression (F P))) :
    (secWords q (fun n => Expression.const (n : F P)) x).map (Expression.eval env) =
      secWords q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  have hs : (ProvableStruct.eval env x).tensors = eval env x.tensors := by rfl
  have he : (ProvableStruct.eval env x).entries = eval env x.entries := by rfl
  have hscalar (y : TensorData p v (Expression (F P))) :
      (ProvableStruct.eval env y).scalar = ProvableStruct.eval env y.scalar := by
    rcases y with ⟨⟨a,b,c⟩, ps, vs⟩
    simp only [ProvableStruct.eval, TensorData.toComponents_mk, Ext.toComponents_mk]
    unfold_projs
    unfold ProvableStruct.eval.go
    dsimp only
    simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]
  have hpairs (y : TensorData p v (Expression (F P))) :
      (ProvableStruct.eval env y).pairs = eval env y.pairs := by rfl
  have hslice (y : TensorData p v (Expression (F P))) :
      (ProvableStruct.eval env y).slice = eval env y.slice := by rfl
  have hindex (a : EntryCells (Expression (F P))) :
      (ProvableStruct.eval env a).index = env a.index := by
    rcases a with ⟨i, ⟨a,b,c⟩⟩
    simp only [ProvableStruct.eval, EntryCells.toComponents_mk]
    unfold_projs
    unfold ProvableStruct.eval.go
    dsimp only
    simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]
  have hcoeff (a : EntryCells (Expression (F P))) :
      (ProvableStruct.eval env a).coeff = ProvableStruct.eval env a.coeff := by
    rcases a with ⟨i, ⟨a,b,c⟩⟩
    simp only [ProvableStruct.eval, EntryCells.toComponents_mk, Ext.toComponents_mk]
    unfold_projs
    unfold ProvableStruct.eval.go
    dsimp only
    simp [ProvableStruct.eval.go, circuit_norm, explicit_provable_type]
  simp only [secWords, tensorWords, words, hs, he, hscalar, hpairs, hslice,
    eval_vector, Vector.getElem_map, Vector.toList_map, List.map_flatMap,
    List.map_append, List.map_cons, List.map_nil, List.map_map, ← List.map_take,
    List.flatMap_map, Function.comp_def, ProvableStruct.eval_eq_eval,
    Expression.eval, hindex, hcoeff, Record.ext_eval, Record.pair_eval_a, Record.pair_eval_b,
    Fin.getElem_fin]

theorem sourceWords_eval {t e p v : Nat} (q : Plan t e p v) (env : Environment (F P))
    (x : Source t e p v (Expression (F P))) :
    (sourceWords q (fun n => Expression.const (n : F P)) x).map (Expression.eval env) =
      sourceWords q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  simp only [sourceWords, List.map_append, secWords_eval, List.map_cons, List.map_nil]
  rfl

theorem sourceVector_eval {t e p v : Nat} (q : Plan t e p v) (env : Environment (F P))
    (x : Source t e p v (Expression (F P))) :
    Vector.map (Expression.eval env) (sourceVector q (fun n => Expression.const (n : F P)) x) =
      sourceVector q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  apply Vector.toList_inj.1
  simp only [Vector.toList_map, sourceVector_toList, sourceWords_eval]

structure ReadSource (t e p v : Nat) (F : Type) where
  source : Source t e p v F
  handle : Digest32 F
deriving ProvableStruct

variable {t e p v : Nat} (q : Plan t e p v) {H : CutHashI}
  (G : Pilot.CutDigest.Gadget H (fields (blobLength q.blob)))

/-- The reader hashes the exact wiring that supplies the coefficient source;
there are no independently witnessed decoder outputs or result-equality cells. -/
def main (x : Var (ReadSource t e p v) (F P)) : Circuit (F P) (Var (Source t e p v) (F P)) := do
  let _ ← K12DeltaRead.circuit q.blob G
    ⟨sourceVector q (fun n => Expression.const (n : F P)) x.source, x.handle⟩
  return x.source

instance elaborated : ElaboratedCircuit (F P) (ReadSource t e p v)
    (Source t e p v) (main q G) := by
  elaborate_circuit

def ReadSpec (x : ReadSource t e p v (F P)) (o : Source t e p v (F P)) : Prop :=
  o = x.source ∧ digestOf x.handle = DeltaI.blob.handle H (sourceDelta q o)

theorem soundness : GeneralFormalCircuit.Soundness (F P) (main q G)
    (fun _ _ => True) (fun x o _ => ReadSpec q (H := H) x o) := by
  circuit_proof_start [main, K12DeltaRead.circuit]
  have hv := sourceVector_eval q env
    (⟨input_var_source_tensors, input_var_source_entries⟩ : Source t e p v (Expression (F P)))
  change Vector.map (Expression.eval env) _ = _ at hv
  rw [hv] at h_holds
  have heval : ProvableStruct.eval env
      (⟨input_var_source_tensors, input_var_source_entries⟩ : Source t e p v (Expression (F P))) =
      (⟨input_source_tensors, input_source_entries⟩ : Source t e p v (F P)) := by
    simpa only [circuit_norm] using h_input.1
  rw [heval] at h_holds
  have hs := h_holds
  obtain ⟨d, hd, hh⟩ := decoded q.blob G _ _ _ hs
  have he : d = sourceDelta q ⟨input_source_tensors, input_source_entries⟩ := by
    apply source_eq q _
    rw [hd, hs.2.2, sourceVector_toList]
  exact ⟨rfl, by simpa only [he] using hh⟩

def readInput (x : ReadSource t e p v (F P)) : ReadIn (blobLength q.blob) (F P) :=
  ⟨sourceVector q (fun n => (n : F P)) x.source, x.handle⟩

def circuit : GeneralFormalCircuit (F P) (ReadSource t e p v) (Source t e p v) where
  main := main q G
  elaborated := elaborated q G
  Spec x o _ := ReadSpec q (H := H) x o
  ProverAssumptions x data hint := (K12DeltaRead.circuit q.blob G).ProverAssumptions
    (readInput q x) data hint
  ProverSpec x o hint := o = x.source ∧
    (K12DeltaRead.circuit q.blob G).ProverSpec (readInput q x)
      (readInput q x).payload hint
  channelsWithRequirements := (K12DeltaRead.circuit q.blob G).channelsWithRequirements
  soundness := soundness q G
  completeness := by
    circuit_proof_start [main, K12DeltaRead.circuit]
    have hv := sourceVector_eval q env.toEnvironment
      (⟨input_var_source_tensors, input_var_source_entries⟩ : Source t e p v (Expression (F P)))
    change Vector.map (Expression.eval env.toEnvironment) _ = _ at hv
    rw [hv] at h_env ⊢
    simp only [ProvableStruct.eval, Source.toComponents_mk] at h_env ⊢
    unfold_projs at h_env ⊢
    simp only [ProvableStruct.eval.go,
      h_input.1.1, h_input.1.2] at h_env ⊢
    have hs := h_env h_assumptions
    exact ⟨h_assumptions, hs.2⟩

def padded {α : Type} (zero : α) (d : Nat) (xs : List α) : Vector α d :=
  Vector.ofFn fun j => xs.getD j.val zero

theorem padded_prefix {α : Type} (zero : α) (d : Nat) (xs : List α)
    (h : xs.length ≤ d) : (padded zero d xs).toList.take xs.length = xs := by
  apply List.ext_getElem
  · simp [padded, Nat.min_eq_left h]
  · intro j hj hj'
    simp [padded, List.getD_eq_getElem?_getD, hj']

def formTensor {α : Type} (nat : Nat → α) (j : Fin t) (x : TensorData p v α) :
    TensorCells p q.denseCap v α :=
  ⟨x.scalar, nat q.shapes[j].pairs, nat q.shapes[j].dense.length,
    nat q.shapes[j].slice, x.pairs,
    padded (nat 0) q.denseCap (q.shapes[j].dense.map nat), nat 0, x.slice⟩

def formInput {α : Type} (nat : Nat → α) (x : Source t e p v α) :
    FormCells t e p q.denseCap v α :=
  ⟨nat t, nat e, Vector.ofFn (fun j => formTensor q nat j x.tensors[j]), x.entries⟩

theorem formTensor_abs (j : Fin t) (x : TensorData p v (F P)) :
    tensorAbs (formTensor q (fun n => (n : F P)) j x) =
      (tensorRaw q.shapes[j] x).toTensor := by
  have hden := padded_prefix (0 : F P) q.denseCap
    (List.map (fun n : Nat => (n : F P)) q.shapes[j].dense) (by simpa using q.dense_le j)
  have hpos : (List.map (fun n : Nat => (n : F P)) q.shapes[j].dense).map ZMod.val = q.shapes[j].dense := by
    apply List.ext_getElem
    · simp
    · intro a ha ha'
      simp only [List.getElem_map]
      exact ZMod.val_natCast_of_lt
        (q.shapes[j].positions_lt _ (List.getElem_mem ha'))
  simp only [tensorAbs, formTensor, tensorRaw, DeltaT.toTensor,
    ZMod.val_natCast_of_lt q.shapes[j].pairs_lt,
    ZMod.val_natCast_of_lt q.shapes[j].dense_lt,
    ZMod.val_natCast_of_lt q.shapes[j].slice_lt, Nat.cast_zero, ZMod.val_zero]
  simp only [List.length_map] at hden
  rw [hden, hpos]
  simp only [List.map_toArray]

theorem formInput_abs (x : Source t e p v (F P)) :
    formAbs (formInput q (fun n => (n : F P)) x) = (sourceRaw q x).toForm := by
  simp only [formAbs, formInput, sourceRaw, DeltaRaw.toForm,
    ZMod.val_natCast_of_lt q.tensors_lt, ZMod.val_natCast_of_lt q.entries_lt,
    Vector.toList_ofFn,
    List.take_of_length_le (by simp : x.entries.toList.length ≤ e),
    List.map_map, Function.comp_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hjt : j < t := by simpa using hj'
    simpa only [List.getElem_map, List.getElem_take, List.getElem_ofFn,
      List.getElem_finRange] using formTensor_abs q ⟨j, hjt⟩ x.tensors[j]

theorem formTensor_eval (env : Environment (F P)) (j : Fin t)
    (x : TensorData p v (Expression (F P))) :
    ProvableStruct.eval env (formTensor q (fun n => Expression.const (n : F P)) j x) =
      formTensor q (fun n => (n : F P)) j (ProvableStruct.eval env x) := by
  rcases x with ⟨s, ps, vs⟩
  simp only [formTensor, circuit_norm]
  simp [padded, circuit_norm]
  apply Vector.ext
  intro k hk
  simp only [Vector.getElem_ofFn, Function.comp_def]
  cases q.shapes[j].dense[k]? <;> simp [Expression.eval]

theorem formInput_eval (env : Environment (F P)) (x : Source t e p v (Expression (F P))) :
    ProvableStruct.eval env (formInput q (fun n => Expression.const (n : F P)) x) =
      formInput q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  rcases x with ⟨ts, es⟩
  simp only [formInput, circuit_norm]
  apply Vector.ext
  intro j hj
  simpa only [eval_vector, Vector.getElem_map, Vector.getElem_ofFn,
    ProvableStruct.eval_eq_eval, Fin.getElem_fin] using formTensor_eval q env ⟨j, hj⟩ ts[j]

theorem formInput_small (x : Source t e p v (F P)) :
    Record.formSmall (formInput q (fun n => (n : F P)) x) := by
  intro j
  simp [Record.tensorCellsSmall, Record.denseSliceSmall, formInput, formTensor]

/-- Evaluate one source entry using the actual proved tensor/slice/single-entry
consumer. No FV-1 recipe or equality of an alleged partial result is an input. -/
def entryMain (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64)
    (x : Var (Source t e p v) (F P)) : Circuit (F P) (Var Ext (F P)) :=
  Record.formCircuit t e p q.denseCap v q.tensors_lt.le q.entries_lt.le hp hd hv hc j hj hj64
    (formInput q (fun n => Expression.const (n : F P)) x)

instance entryElaborated (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (Source t e p v) Ext (entryMain q hp hd hv hc j hj hj64) := by
  elaborate_circuit

theorem entry_soundness (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P) (entryMain q hp hd hv hc j hj hj64)
      (fun _ _ => True) (fun x o _ => element o = (sourceRaw q x).toForm.entry j) := by
  circuit_proof_start [entryMain, Record.formCircuit]
  have he := formInput_eval q env
    (⟨input_var_tensors, input_var_entries⟩ : Source t e p v (Expression (F P)))
  rw [he] at h_holds
  have hr : ProvableStruct.eval env
      (⟨input_var_tensors, input_var_entries⟩ : Source t e p v (Expression (F P))) =
      (⟨input_tensors, input_entries⟩ : Source t e p v (F P)) := by
    simpa only [circuit_norm] using h_input
  rw [hr] at h_holds
  simpa only [Record.formSpec, formInput_abs] using h_holds

theorem entry_completeness (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P) (entryMain q hp hd hv hc j hj hj64)
      (fun _ _ _ => True) (fun _ _ _ => True) := by
  circuit_proof_start [entryMain, Record.formCircuit]
  rw [formInput_eval]
  exact formInput_small q _

def entryCircuit (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit (F P) (Source t e p v) Ext where
  main := entryMain q hp hd hv hc j hj hj64
  elaborated := entryElaborated q hp hd hv hc j hj hj64
  Spec x o _ := element o = (sourceRaw q x).toForm.entry j
  soundness := entry_soundness q hp hd hv hc j hj hj64
  completeness := entry_completeness q hp hd hv hc j hj hj64

def evalMain (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64)
    (x : Var (ReadSource t e p v) (F P)) : Circuit (F P) (Var Ext (F P)) := do
  let src ← circuit q G x
  entryCircuit q hp hd hv hc j hj hj64 src

instance evalElaborated (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    ElaboratedCircuit (F P) (ReadSource t e p v) Ext (evalMain q G hp hd hv hc j hj hj64) := by
  elaborate_circuit

def EvalSpec (j : Nat) (x : ReadSource t e p v (F P)) (o : Ext (F P)) : Prop :=
  ∃ d : DeltaI, digestOf x.handle = DeltaI.blob.handle H d ∧
    element o = d.raw.toForm.entry j

theorem eval_soundness (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Soundness (F P) (evalMain q G hp hd hv hc j hj hj64)
      (fun _ _ => True) (fun x o _ => EvalSpec (H := H) j x o) := by
  circuit_proof_start [evalMain, circuit, entryCircuit]
  obtain ⟨hr, he⟩ := h_holds
  exact ⟨sourceDelta q ⟨input_source_tensors, input_source_entries⟩, hr.2, he⟩

theorem eval_completeness (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit.Completeness (F P) (evalMain q G hp hd hv hc j hj hj64)
      (fun x data hint => (circuit q G).ProverAssumptions x data hint)
      (fun _ _ _ => True) := by
  circuit_proof_start [evalMain, circuit, entryCircuit]
  exact h_assumptions

/-- A concrete authenticated codec-to-entry evaluator, including dense slices
and single entries. Hash-channel assumptions are discharged by the reader. -/
def evalCircuit (hp : p ≤ P) (hd : q.denseCap ≤ P) (hv : v ≤ P) (hc : q.denseCap ≤ 31)
    (j : Nat) (hj : j < P) (hj64 : j < 2 ^ 64) :
    GeneralFormalCircuit (F P) (ReadSource t e p v) Ext where
  main := evalMain q G hp hd hv hc j hj hj64
  elaborated := evalElaborated q G hp hd hv hc j hj hj64
  Spec x o _ := EvalSpec (H := H) j x o
  ProverAssumptions x data hint := (circuit q G).ProverAssumptions x data hint
  channelsWithRequirements := (circuit q G).channelsWithRequirements
  soundness := eval_soundness q G hp hd hv hc j hj hj64
  completeness := eval_completeness q G hp hd hv hc j hj hj64

/-- An evaluated entry is the carried Delta's entry, or there is an explicit
collision. The conclusion has no caller-supplied `Reads` predicate. -/
theorem eval_core {k n g : Nat} (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x st)
    (i : Fin k) (src : Source t e p v (F P)) (o : Ext (F P)) (j : Nat)
    (he : EvalSpec (H := H) j ⟨src, x.handles[i]⟩ o) :
    element o = (st.delta i).raw.toForm.entry j ∨ HashCollision := by
  obtain ⟨d, hd, hv⟩ := he
  rcases K12Settle.delta_read k n H hH (core schedules) view hr i d hd with h | col
  · exact Or.inl (by simpa only [h] using hv)
  · exact Or.inr col

/-- The interpreted schedule is taken from the same carried history as the
state relation. No equality of a supplied partial claim or recipe is assumed. -/
theorem settle_source {k n g : Nat} (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x st)
    (i : Fin k) (src : Source t e p v (F P))
    (h : ReadSpec q (H := H) ⟨src, x.handles[i]⟩ src) :
    (∀ j : Fin n, (schedules x.history i).value (sourceRaw q src).toForm j.val =
      K12Settle.contribution st i j) ∨ HashCollision := by
  have hc : st.folds = schedules x.history :=
    congrArg (fun c : K12Settle.Core k n => c.2.2) hr.1
  rcases K12Settle.delta_read k n H hH (core schedules) view hr i (sourceDelta q src) h.2 with he | col
  · left
    intro j
    change _ = (st.folds i).value (st.delta i).raw.toForm j.val
    rw [hc, ← he]
    rfl
  · exact Or.inr col

/-- Serialized equality is enough to eliminate the former arithmetic `Reads`
premise: the evaluator's source is the actual authenticated Delta. -/
theorem read_source {t e p v k n g : Nat} (q : Plan t e p v)
    {H : CutHashI} (G : Pilot.CutDigest.Gadget H (fields (blobLength q.blob)))
    (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x st)
    (i : Fin k) (payload out : Vector (F P) (blobLength q.blob))
    (data : ProverData (F P)) (hread : (K12DeltaRead.circuit q.blob G).Spec
      (input q.blob x i payload) out data)
    (src : Source t e p v (F P))
    (hwire : out = sourceVector q (fun j => (j : F P)) src) :
    st.delta i = sourceDelta q src ∨ HashCollision := by
  rcases read_core q.blob G k n g hH schedules x st hr i payload out data hread with h | col
  · left
    apply source_eq q src
    rw [h, hwire, sourceVector_toList]
  · exact Or.inr col

/-! ## Batch's `DeltaPlan` as the reader's `BlobShape` -/

/-- A slot is a tensor shape once its numbers are below `P`. -/
def slotShape (s : TSlot) (h : s.Small) : TensorShape :=
  ⟨s.pairs, s.dense, s.sliceLen, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A section plan's numbers are below `P`: every slot, the slot count and the entry count. -/
def SecSmall (pl : SecPlan) : Prop :=
  (∀ s ∈ pl.slots, s.Small) ∧ pl.slots.length < P ∧ pl.entries < P

def secShape (pl : SecPlan) (h : SecSmall pl) : DeltaShape :=
  ⟨pl.slots.attach.map fun s => slotShape s.1 (h.1 s.1 s.2), pl.entries,
    by simpa using h.2.1, h.2.2⟩

/-- A Δ plan's numbers are below `P`: both kinds of section and the kept count. -/
def PlanSmall (dp : DeltaPlan) : Prop :=
  SecSmall dp.main ∧ (∀ pl ∈ dp.kept, SecSmall pl) ∧ dp.kept.length < P

/-- **Batch's plan as the reader's blob shape**: the `c` section, then one kept sub-section
per kept plan. -/
def planShape (dp : DeltaPlan) (h : PlanSmall dp) : BlobShape :=
  ⟨secShape dp.main h.1, dp.kept.attach.map fun pl => secShape pl.1 (h.2.1 pl.1 pl.2),
    by simpa using h.2.2⟩

theorem secLength_secShape (pl : SecPlan) (h : SecSmall pl) :
    secLength (secShape pl h) = planCells pl := by
  rw [secLength_eq]
  simp only [secShape, slotShape, planCells, List.map_attach_eq_pmap, List.map_pmap,
    List.pmap_eq_map]
  rfl

theorem blobLength_planShape (dp : DeltaPlan) (h : PlanSmall dp) :
    blobLength (planShape dp h) = planCells dp.main + (1 + (dp.kept.map planCells).sum) := by
  rw [blobLength_eq]
  simp only [planShape, List.map_attach_eq_pmap, List.map_pmap, secLength_secShape,
    List.pmap_eq_map]

/-- **The reader's length is Batch's**: a Δ that fits the plan has exactly the cells the reader
reads (`blob_cells_plan`). -/
theorem blob_cells_planShape {dp : DeltaPlan} {δ : DeltaI} (h : PlanSmall dp) (hf : δ.Fits dp) :
    (DeltaI.blob.cells δ).length = blobLength (planShape dp h) := by
  rw [blob_cells_plan hf, blobLength_planShape]
/-! ## Kept sources

The wire above reads a Δ with an empty kept section. Here the kept section is wired too: `m`
kept sub-sections, each with its own tensor shapes and the common capacities `tk` tensors and
`ek` entries (Batch's `DeltaRaw.pad` pads every section to its plan, so the counts are plan
constants). -/

/-- The `c` section's plan and one plan per kept section. -/
structure KeptPlan (t e p v m tk ek : Nat) where
  main : Plan t e p v
  kept : Vector (Plan tk ek p v) m
  kept_lt : m < P

def KeptPlan.blob {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek) : BlobShape :=
  ⟨q.main.shape, q.kept.toList.map Plan.shape, by simpa using q.kept_lt⟩

structure KeptSource (t e p v m tk ek : Nat) (F : Type) where
  main : Source t e p v F
  kept : Vector (Source tk ek p v F) m
deriving ProvableStruct

/-- The blob's words: the `c` section, then the kept count and each kept section. -/
def keptWords {α : Type} {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (nat : Nat → α) (x : KeptSource t e p v m tk ek α) : List α :=
  secWords q.main nat x.main ++
    (nat m :: (List.finRange m).flatMap fun j => secWords q.kept[j] nat x.kept[j])

def keptDelta {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (x : KeptSource t e p v m tk ek (F P)) : DeltaI :=
  ⟨sourceRaw q.main x.main, (List.finRange m).map fun j => sourceRaw q.kept[j] x.kept[j],
    sourceRaw_canon _ _,
    ⟨by simpa using q.kept_lt, fun d hd => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
      exact sourceRaw_canon _ _⟩⟩

theorem sec_encoded {t e p v : Nat} (q : Plan t e p v) (x : Source t e p v (F P)) :
    deltaRawC.enc (sourceRaw q x) = secWords q (fun n => (n : F P)) x := by
  have h := source_encoded q x
  change deltaRawC.enc (sourceRaw q x) ++ (listC deltaRawC).enc [] = secWords q _ x ++ _ at h
  exact List.append_cancel_right h

/-- Every word of every section, kept sections included, is the published codec's. -/
theorem kept_encoded {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (x : KeptSource t e p v m tk ek (F P)) :
    DeltaI.blob.cells (keptDelta q x) = keptWords q (fun n => (n : F P)) x := by
  change deltaRawC.enc (sourceRaw q.main x.main) ++
    (listC deltaRawC).enc ((List.finRange m).map fun j => sourceRaw q.kept[j] x.kept[j]) = _
  simp only [sec_encoded, keptWords, listC, Codec.encL, List.length_map, List.length_finRange,
    List.flatMap_map]

theorem kept_eq {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (x : KeptSource t e p v m tk ek (F P))
    (d : DeltaI) (h : DeltaI.blob.cells d = keptWords q (fun n => (n : F P)) x) :
    d = keptDelta q x :=
  DeltaI.blob.inj (h.trans (kept_encoded q x).symm)

theorem keptWords_length {α : Type} {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (nat : Nat → α) (x : KeptSource t e p v m tk ek α) :
    (keptWords q nat x).length = blobLength q.blob := by
  rw [blobLength_eq]
  have hk : ((List.finRange m).map fun j => secLength q.kept[j].shape) =
      (q.kept.toList.map Plan.shape).map secLength := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'; simp
  simp only [keptWords, List.length_append, List.length_cons, List.length_flatMap,
    secWords_length, KeptPlan.blob]
  rw [hk]
  omega

def keptVector {α : Type} {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (nat : Nat → α) (x : KeptSource t e p v m tk ek α) : Vector α (blobLength q.blob) :=
  ⟨(keptWords q nat x).toArray, by simp only [List.size_toArray, keptWords_length]⟩

theorem keptVector_toList {α : Type} {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (nat : Nat → α) (x : KeptSource t e p v m tk ek α) :
    (keptVector q nat x).toList = keptWords q nat x := by
  simp [keptVector]

theorem keptWords_eval {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (env : Environment (F P)) (x : KeptSource t e p v m tk ek (Expression (F P))) :
    (keptWords q (fun n => Expression.const (n : F P)) x).map (Expression.eval env) =
      keptWords q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  have hm : (ProvableStruct.eval env x).main = eval env x.main := by rfl
  have hk : (ProvableStruct.eval env x).kept = eval env x.kept := by rfl
  simp only [keptWords, List.map_append, List.map_cons, List.map_flatMap, secWords_eval, hm, hk,
    eval_vector, Fin.getElem_fin, Vector.getElem_map, ProvableStruct.eval_eq_eval, Expression.eval]

theorem keptVector_eval {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek)
    (env : Environment (F P)) (x : KeptSource t e p v m tk ek (Expression (F P))) :
    Vector.map (Expression.eval env) (keptVector q (fun n => Expression.const (n : F P)) x) =
      keptVector q (fun n => (n : F P)) (ProvableStruct.eval env x) := by
  apply Vector.toList_inj.1
  simp only [Vector.toList_map, keptVector_toList, keptWords_eval]

/-- Serialized equality with the authenticated reader's output fixes the carried Δ, kept
sections included. -/
theorem read_kept {t e p v m tk ek k n g : Nat} (q : KeptPlan t e p v m tk ek)
    {H : CutHashI} (G : Pilot.CutDigest.Gadget H (fields (blobLength q.blob)))
    (hH : H.InStatement)
    (schedules : Vector (F P) g → Fin k → K12Settle.Schedule)
    (x : Carry k n g (F P)) (st : K12Settle.State k n)
    (hr : (K12Settle.relation k n (Carry k n g) H hH (core schedules) view).Rel x st)
    (i : Fin k) (payload out : Vector (F P) (blobLength q.blob))
    (data : ProverData (F P)) (hread : (K12DeltaRead.circuit q.blob G).Spec
      (input q.blob x i payload) out data)
    (src : KeptSource t e p v m tk ek (F P))
    (hwire : out = keptVector q (fun j => (j : F P)) src) :
    st.delta i = keptDelta q src ∨ HashCollision := by
  rcases read_core q.blob G k n g hH schedules x st hr i payload out data hread with h | col
  · left
    apply kept_eq q src
    rw [h, hwire, keptVector_toList]
  · exact Or.inr col

/-! ## Kept-aware reader circuit

The same wrapper as `circuit` above, for a source whose kept sections are wired too. -/

structure ReadKept (t e p v m tk ek : Nat) (F : Type) where
  source : KeptSource t e p v m tk ek F
  handle : Digest32 F
deriving ProvableStruct

section KeptCircuit

variable {t e p v m tk ek : Nat} (q : KeptPlan t e p v m tk ek) {H : CutHashI}
  (G : Pilot.CutDigest.Gadget H (fields (blobLength q.blob)))

/-- The reader hashes the exact wiring that supplies the coefficient source, kept sections
included. -/
def keptMain (x : Var (ReadKept t e p v m tk ek) (F P)) :
    Circuit (F P) (Var (KeptSource t e p v m tk ek) (F P)) := do
  let _ ← K12DeltaRead.circuit q.blob G
    ⟨keptVector q (fun n => Expression.const (n : F P)) x.source, x.handle⟩
  return x.source

instance keptElaborated : ElaboratedCircuit (F P) (ReadKept t e p v m tk ek)
    (KeptSource t e p v m tk ek) (keptMain q G) := by
  elaborate_circuit

def KeptReadSpec (x : ReadKept t e p v m tk ek (F P)) (o : KeptSource t e p v m tk ek (F P)) :
    Prop :=
  o = x.source ∧ digestOf x.handle = DeltaI.blob.handle H (keptDelta q o)

theorem keptSoundness : GeneralFormalCircuit.Soundness (F P) (keptMain q G)
    (fun _ _ => True) (fun x o _ => KeptReadSpec q (H := H) x o) := by
  circuit_proof_start [keptMain, K12DeltaRead.circuit]
  have hv := keptVector_eval q env
    (⟨⟨input_var_source_main_tensors, input_var_source_main_entries⟩, input_var_source_kept⟩ :
      KeptSource t e p v m tk ek (Expression (F P)))
  change Vector.map (Expression.eval env) _ = _ at hv
  rw [hv] at h_holds
  have heval : ProvableStruct.eval env
      (⟨⟨input_var_source_main_tensors, input_var_source_main_entries⟩, input_var_source_kept⟩ :
        KeptSource t e p v m tk ek (Expression (F P))) =
      (⟨⟨input_source_main_tensors, input_source_main_entries⟩, input_source_kept⟩ :
        KeptSource t e p v m tk ek (F P)) := by
    simpa only [circuit_norm] using h_input.1
  rw [heval] at h_holds
  have hs := h_holds
  obtain ⟨d, hd, hh⟩ := decoded q.blob G _ _ _ hs
  have he : d = keptDelta q ⟨⟨input_source_main_tensors, input_source_main_entries⟩,
      input_source_kept⟩ := by
    apply kept_eq q _
    rw [hd, hs.2.2, keptVector_toList]
  exact ⟨rfl, by simpa only [he] using hh⟩

def keptInput (x : ReadKept t e p v m tk ek (F P)) : ReadIn (blobLength q.blob) (F P) :=
  ⟨keptVector q (fun n => (n : F P)) x.source, x.handle⟩

def keptCircuit : GeneralFormalCircuit (F P) (ReadKept t e p v m tk ek)
    (KeptSource t e p v m tk ek) where
  main := keptMain q G
  elaborated := keptElaborated q G
  Spec x o _ := KeptReadSpec q (H := H) x o
  ProverAssumptions x data hint := (K12DeltaRead.circuit q.blob G).ProverAssumptions
    (keptInput q x) data hint
  ProverSpec x o hint := o = x.source ∧
    (K12DeltaRead.circuit q.blob G).ProverSpec (keptInput q x)
      (keptInput q x).payload hint
  channelsWithRequirements := (K12DeltaRead.circuit q.blob G).channelsWithRequirements
  soundness := keptSoundness q G
  completeness := by
    circuit_proof_start [keptMain, K12DeltaRead.circuit]
    have hv := keptVector_eval q env.toEnvironment
      (⟨⟨input_var_source_main_tensors, input_var_source_main_entries⟩, input_var_source_kept⟩ :
        KeptSource t e p v m tk ek (Expression (F P)))
    change Vector.map (Expression.eval env.toEnvironment) _ = _ at hv
    rw [hv] at h_env ⊢
    have heval : ProvableStruct.eval env.toEnvironment
        (⟨⟨input_var_source_main_tensors, input_var_source_main_entries⟩, input_var_source_kept⟩ :
          KeptSource t e p v m tk ek (Expression (F P))) =
        (⟨⟨input_source_main_tensors, input_source_main_entries⟩, input_source_kept⟩ :
          KeptSource t e p v m tk ek (F P)) := by
      simpa only [circuit_norm] using h_input.1
    rw [heval] at h_env ⊢
    have hs := h_env h_assumptions
    exact ⟨h_assumptions, hs.2⟩

end KeptCircuit

end FlashVerify.Lane.Prox.K12DeltaWire
