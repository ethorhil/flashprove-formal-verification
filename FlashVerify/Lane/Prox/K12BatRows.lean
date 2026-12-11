import FlashVerify.Lane.Batch.OwnBatch
import FlashVerify.Lane.Prox.K12Base
import FlashVerify.Lane.Prox.K12Front

/-! K12-2b arithmetic. BX-1's target/power and dense-mask rows, plus a Boolean
row-validation count. No record predicate or computed coefficient is an assumption. -/

namespace FlashVerify.Lane.Prox.K12BatRows

open FlashVerify.E3
open FlashVerify.Lane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Equal (F : Type) where
  left : Ext F
  right : Ext F
deriving ProvableStruct

def equalMain (i : Var Equal (F P)) : Circuit (F P) Unit := do
  i.left.c0 === i.right.c0
  i.left.c1 === i.right.c1
  i.left.c2 === i.right.c2

instance equalElaborated : ElaboratedCircuit (F P) Equal unit equalMain := by
  elaborate_circuit

theorem equal_soundness : FormalAssertion.Soundness (F P) equalMain (fun _ => True)
    (fun i => toE i.left = toE i.right) := by
  circuit_proof_start [equalMain]
  obtain ⟨h0, h1, h2⟩ := h_holds
  apply Code.Cubic.ext <;> assumption

theorem equal_completeness : FormalAssertion.Completeness (F P) equalMain (fun _ => True)
    (fun i => toE i.left = toE i.right) := by
  circuit_proof_start [equalMain]
  exact ⟨congrArg Code.Cubic.c0 h_spec, congrArg Code.Cubic.c1 h_spec,
    congrArg Code.Cubic.c2 h_spec⟩

def equal : FormalAssertion (F P) Equal where
  main := equalMain
  Spec i := toE i.left = toE i.right
  soundness := equal_soundness
  completeness := equal_completeness

structure State (D : Nat) (F : Type) where
  acc : Ext F
  power : Ext F
  mask : Vector (Ext F) D
  count : F
deriving ProvableStruct

structure Data (D : Nat) (F : Type) where
  target : Ext F
  mask : Vector (Ext F) D
  valid : F
deriving ProvableStruct

structure Row (D : Nat) (F : Type) where
  x : Ext F
  data : Data D F
  before : State D F
  after : State D F
deriving ProvableStruct

def rowMain (D : Nat) (i : Var (Row D) (F P)) : Circuit (F P) Unit := do
  let b ← Batch.K10.BatStep ⟨i.before.acc, i.before.power, i.data.target, i.x⟩
  equal ⟨i.after.acc, b.acc⟩
  equal ⟨i.after.power, b.w⟩
  let ms ← (Batch.OwnBatch.MaskStep D) (Vector.ofFn fun J : Fin D =>
    (⟨i.before.mask[J], i.before.power, i.data.mask[J]⟩ : Var Triple (F P)))
  Circuit.forEach (i.after.mask.zip ms) fun p => equal ⟨p.1, p.2⟩
  i.data.valid * (i.data.valid - 1) === 0
  i.after.count === i.before.count + i.data.valid

instance rowElaborated (D : Nat) : ElaboratedCircuit (F P) (Row D) unit (rowMain D) := by
  elaborate_circuit

def RowOK {D : Nat} (i : Row D (F P)) : Prop :=
  Batch.K10.batSpec ⟨i.before.acc, i.before.power, i.data.target, i.x⟩
    ⟨i.after.acc, i.after.power⟩ ∧
  (∀ J : Fin D, maddSpec ⟨i.before.mask[J], i.before.power, i.data.mask[J]⟩ i.after.mask[J]) ∧
  (i.data.valid = 0 ∨ i.data.valid = 1) ∧
  i.after.count = i.before.count + i.data.valid

theorem row_soundness (D : Nat) :
    FormalAssertion.Soundness (F P) (rowMain D) (fun _ => True) RowOK := by
  circuit_proof_start [rowMain, Batch.K10.BatStep, Batch.OwnBatch.MaskStep, equal]
  obtain ⟨hx, hd, hbefore, hafter⟩ := h_input
  obtain ⟨hb, ha, hw, hm, he, hv, hc⟩ := h_holds
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Batch.K10.batSpec, ← ha, ← hw] using hb
  · intro J
    have h := hm J
    have e := he J
    simp only [Vector.getElem_zip, ← getElem_eval_vector, Vector.getElem_ofFn,
      maddSpec, circuit_norm, explicit_provable_type,
      hbefore.2.1.1, hbefore.2.1.2.1, hbefore.2.1.2.2] at h e
    simpa only [maddSpec,
      ← K12Base.eval_ext_at env _ _ hbefore.2.2.1 J.val J.isLt,
      ← K12Base.eval_ext_at env _ _ hd.2.1 J.val J.isLt,
      ← K12Base.eval_ext_at env _ _ hafter.2.2.1 J.val J.isLt,
      circuit_norm, explicit_provable_type] using e.trans h
  · rcases mul_eq_zero.mp hv with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  · exact hc

theorem row_completeness (D : Nat) :
    FormalAssertion.Completeness (F P) (rowMain D) (fun _ => True) RowOK := by
  circuit_proof_start [rowMain, Batch.K10.BatStep, Batch.OwnBatch.MaskStep, equal]
  obtain ⟨eb, em⟩ := h_env
  obtain ⟨hx, hd, hbefore, hafter⟩ := h_input
  obtain ⟨hb, hm, hv, hc⟩ := h_spec
  refine ⟨hb.1.trans eb.1.symm, hb.2.trans eb.2.symm, ?_, ?_, hc⟩
  · intro J
    have h := em J
    simp only [← getElem_eval_vector, Vector.getElem_ofFn, maddSpec,
      circuit_norm, explicit_provable_type,
      hbefore.2.1.1, hbefore.2.1.2.1, hbefore.2.1.2.2] at h
    have hj := hm J
    simp only [maddSpec,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hbefore.2.2.1 J.val J.isLt,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hd.2.1 J.val J.isLt,
      ← K12Base.eval_ext_at env.toEnvironment _ _ hafter.2.2.1 J.val J.isLt,
      circuit_norm, explicit_provable_type] at hj
    simpa only [Vector.getElem_zip, circuit_norm, explicit_provable_type] using hj.trans h.symm
  · exact mul_eq_zero.mpr (hv.imp id sub_eq_zero.mpr)

def row (D : Nat) : FormalAssertion (F P) (Row D) where
  main := rowMain D
  Spec := RowOK
  soundness := row_soundness D
  completeness := row_completeness D

structure InputsRaw (n s D : Nat) (F : Type) where
  x : Ext F
  states : Vector (State D F) s
  data : Vector (Data D F) n
deriving ProvableStruct

abbrev Inputs (n D : Nat) := InputsRaw n (n + 1) D

def atRow {n D : Nat} {F : Type} (i : Inputs n D F) (k : Fin n) : Row D F :=
  ⟨i.x, i.data[k], i.states[k.val], i.states[k.val + 1]⟩

def main (n D : Nat) (i : Var (Inputs n D) (F P)) : Circuit (F P) Unit := do
  equal ⟨i.states[0].acc, ⟨0, 0, 0⟩⟩
  equal ⟨i.states[0].power, ⟨1, 0, 0⟩⟩
  Circuit.forEach i.states[0].mask fun d => equal ⟨d, ⟨0, 0, 0⟩⟩
  i.states[0].count === 0
  Circuit.forEach (Vector.ofFn fun k : Fin n => atRow i k) fun r => row D r
  i.states[n].count === .const (n : F P)

instance elaborated (n D : Nat) : ElaboratedCircuit (F P) (Inputs n D) unit (main n D) := by
  elaborate_circuit

def Spec {n D : Nat} (i : Inputs n D (F P)) : Prop :=
  toE i.states[0].acc = 0 ∧ toE i.states[0].power = 1 ∧
  (∀ J : Fin D, toE i.states[0].mask[J] = 0) ∧ i.states[0].count = 0 ∧
  (∀ k : Fin n, RowOK (atRow i k)) ∧ i.states[n].count = (n : F P)

theorem eval_state_at {n D : Nat} (env : Environment (F P))
    (v : Var (ProvableVector (State D) n) (F P)) (x : Vector (State D (F P)) n)
    (h : eval env v = x) (k : Nat) (hk : k < n) :
    ProvableStruct.eval env v[k] = x[k] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem eval_data_at {n D : Nat} (env : Environment (F P))
    (v : Var (ProvableVector (Data D) n) (F P)) (x : Vector (Data D (F P)) n)
    (h : eval env v = x) (k : Nat) (hk : k < n) :
    ProvableStruct.eval env v[k] = x[k] := by
  rw [← h, eval_vector]
  simp [ProvableStruct.eval_eq_eval]

theorem soundness (n D : Nat) :
    FormalAssertion.Soundness (F P) (main n D) (fun _ => True) Spec := by
  circuit_proof_start [main, row, equal]
  obtain ⟨hx, hs, hd⟩ := h_input
  have es := eval_state_at env _ _ hs 0 (by omega)
  have ef := eval_state_at env _ _ hs n (by omega)
  obtain ⟨ha, hw, hm, hc, hr, hf⟩ := h_holds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [circuit_norm, explicit_provable_type, es] using ha
  · simpa [circuit_norm, explicit_provable_type, es] using hw
  · intro J
    have h := hm J
    have em := congrArg (fun s : State D (F P) => s.mask) es
    change eval env input_var_states[0].mask = input_states[0].mask at em
    simpa only [K12Base.eval_ext_at env _ _ em J.val J.isLt] using h
  · simpa [circuit_norm, explicit_provable_type, es] using hc
  · intro k
    have h := hr k
    have eb := eval_state_at env _ _ hs k.val (by omega)
    have ea := eval_state_at env _ _ hs (k.val + 1) (by omega)
    have ed := eval_data_at env _ _ hd k.val k.isLt
    simpa [Vector.getElem_ofFn, atRow, circuit_norm, explicit_provable_type,
      hx, eb, ea, ed] using h
  · simpa [circuit_norm, explicit_provable_type, ef] using hf

theorem completeness (n D : Nat) :
    FormalAssertion.Completeness (F P) (main n D) (fun _ => True) Spec := by
  circuit_proof_start [main, row, equal]
  obtain ⟨hx, hs, hd⟩ := h_input
  have es := eval_state_at env.toEnvironment _ _ hs 0 (by omega)
  have ef := eval_state_at env.toEnvironment _ _ hs n (by omega)
  obtain ⟨ha, hw, hm, hc, hr, hf⟩ := h_spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [circuit_norm, explicit_provable_type, es] using ha
  · simpa [circuit_norm, explicit_provable_type, es] using hw
  · intro J
    have em := congrArg (fun s : State D (F P) => s.mask) es
    change eval env.toEnvironment input_var_states[0].mask = input_states[0].mask at em
    simpa only [K12Base.eval_ext_at env.toEnvironment _ _ em J.val J.isLt] using hm J
  · simpa [circuit_norm, explicit_provable_type, es] using hc
  · intro k
    have eb := eval_state_at env.toEnvironment _ _ hs k.val (by omega)
    have ea := eval_state_at env.toEnvironment _ _ hs (k.val + 1) (by omega)
    have ed := eval_data_at env.toEnvironment _ _ hd k.val k.isLt
    simpa [Vector.getElem_ofFn, atRow, circuit_norm, explicit_provable_type,
      hx, eb, ea, ed] using hr k
  · simpa [circuit_norm, explicit_provable_type, ef] using hf

def circuit (n D : Nat) : FormalAssertion (F P) (Inputs n D) where
  main := main n D
  Spec := Spec
  soundness := soundness n D
  completeness := completeness n D

def stateAt {n D : Nat} (i : Inputs n D (F P)) (k : Nat) : State D (F P) :=
  i.states.getD k ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩, Vector.replicate D ⟨0, 0, 0⟩, 0⟩

def dataAt {n D : Nat} (i : Inputs n D (F P)) (k : Nat) : Data D (F P) :=
  i.data.getD k ⟨⟨0, 0, 0⟩, Vector.replicate D ⟨0, 0, 0⟩, 0⟩

theorem stateAt_eq {n D : Nat} (i : Inputs n D (F P)) (k : Nat) (hk : k < n + 1) :
    stateAt i k = i.states[k] := by simp [stateAt, Vector.getD, hk]

theorem dataAt_eq {n D : Nat} (i : Inputs n D (F P)) (k : Nat) (hk : k < n) :
    dataAt i k = i.data[k] := by simp [dataAt, Vector.getD, hk]

theorem chain_spec {n D : Nat} (i : Inputs n D (F P)) (h : Spec i) :
    Batch.OwnBatch.Spec n D (toE i.x) (fun k => toE (dataAt i k).target)
      (fun J k => toE ((dataAt i k).mask.getD J ⟨0, 0, 0⟩))
      (toE i.states[n].acc) (fun J => toE (i.states[n].mask.getD J ⟨0, 0, 0⟩)) := by
  have hb : ∀ k < n, Batch.K10.batSpec
      ⟨(stateAt i k).acc, (stateAt i k).power, (dataAt i k).target, i.x⟩
      ⟨(stateAt i (k + 1)).acc, (stateAt i (k + 1)).power⟩ := by
    intro k hk
    simpa only [stateAt_eq i k (by omega), stateAt_eq i (k + 1) (by omega),
      dataAt_eq i k hk, atRow] using (h.2.2.2.2.1 ⟨k, hk⟩).1
  have hm : ∀ k < n, ∀ J < D, maddSpec
      ⟨(stateAt i k).mask.getD J ⟨0, 0, 0⟩, (stateAt i k).power,
        (dataAt i k).mask.getD J ⟨0, 0, 0⟩⟩
      ((stateAt i (k + 1)).mask.getD J ⟨0, 0, 0⟩) := by
    intro k hk J hJ
    simpa [stateAt_eq i k (by omega), stateAt_eq i (k + 1) (by omega),
      dataAt_eq i k hk, Vector.getD, Array.getD, hJ, atRow] using
      (h.2.2.2.2.1 ⟨k, hk⟩).2.1 ⟨J, hJ⟩
  have e := Batch.OwnBatch.chain_spec n D i.x
    (fun k => (stateAt i k).acc) (fun k => (stateAt i k).power)
    (fun k => (dataAt i k).target)
    (fun J k => (stateAt i k).mask.getD J ⟨0, 0, 0⟩)
    (fun J k => (dataAt i k).mask.getD J ⟨0, 0, 0⟩) hb
    (by simpa only [stateAt_eq i 0 (by omega)] using h.1)
    (by simpa only [stateAt_eq i 0 (by omega)] using h.2.1) hm
    (fun J hJ => by simpa [stateAt_eq i 0 (by omega), Vector.getD, hJ] using h.2.2.1 ⟨J, hJ⟩)
  simpa only [stateAt_eq i n (by omega)] using e

/-- A count of Boolean cells is computed by the increment constraints, never assumed. -/
theorem count_chain (xs : List (F P)) (c : Nat → F P)
    (hb : ∀ x ∈ xs, x = 0 ∨ x = 1)
    (hc : ∀ k (hk : k < xs.length), c (k + 1) = c k + xs[k]) :
    c xs.length = c 0 + ((xs.filter (· == 1)).length : F P) := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    have h0 := hc 0 (by simp)
    have ht := ih (fun k => c (k + 1)) (fun y hy => hb y (by simp [hy]))
      (fun k hk => hc (k + 1) (by simpa using hk))
    rcases hb x (by simp) with hx | hx
    · simpa [List.filter_cons, hx, h0] using ht
    · simpa [List.filter_cons, hx, h0, Nat.cast_add, add_assoc, add_comm, add_left_comm] using ht

/-- With `n < P`, the counted validation flags must all be one. Includes the empty batch. -/
theorem valid_all {n D : Nat} (i : Inputs n D (F P)) (hn : n < P) (h : Spec i)
    (k : Fin n) : i.data[k].valid = 1 := by
  let xs := i.data.toList.map Data.valid
  have hx : xs.length = n := by simp [xs]
  have hb : ∀ x ∈ xs, x = 0 ∨ x = 1 := by
    intro x hm
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
    have hjn : j < n := by simpa [hx] using hj
    have hv := (h.2.2.2.2.1 ⟨j, hjn⟩).2.2.1
    have hv' : xs[j] = 0 ∨ xs[j] = 1 := by simpa [xs, atRow] using hv
    exact he ▸ hv'
  have hc : ∀ j (hj : j < xs.length),
      (stateAt i (j + 1)).count = (stateAt i j).count + xs[j] := by
    intro j hj
    have hjn : j < n := by simpa [hx] using hj
    simpa [stateAt_eq i j (by omega), stateAt_eq i (j + 1) (by omega), xs, atRow] using
      (h.2.2.2.2.1 ⟨j, hjn⟩).2.2.2
  have he := count_chain xs (fun j => (stateAt i j).count) hb hc
  dsimp only at he
  rw [hx, stateAt_eq i n (by omega), stateAt_eq i 0 (by omega), h.2.2.2.1,
    h.2.2.2.2.2, zero_add] at he
  have hlen : (xs.filter (· == 1)).length = xs.length := by
    rw [hx]
    apply K12Front.nat_eq_of_cast_eq (lt_of_le_of_lt (List.length_filter_le _ _) (by simpa [hx] using hn)) hn
    exact he.symm
  have hall := List.length_filter_eq_length_iff.mp hlen
  have hm : i.data[k].valid ∈ xs := by
    apply List.mem_map.mpr
    exact ⟨i.data[k], by simp, rfl⟩
  simpa using hall _ hm

end FlashVerify.Lane.Prox.K12BatRows
