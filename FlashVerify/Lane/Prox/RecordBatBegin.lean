import FlashVerify.Lane.Prox.K12Group
import FlashVerify.Lane.Prox.K12Bat
import Johnson.Desc.Own.LayoutAgree

/-! BAT's begin state and exact run length. Natural count readings use field
values, not casts modulo P. All summands are range checked, and the fixed
member capacity bounds their sum below P. No run-length/range premise about
the witness is used in soundness. -/
namespace FlashVerify.Lane.Prox.RecordBatBegin
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def Spec (m n : Nat) (i : K12Group.BeginInputs m (F P)) : Prop :=
  K12Group.BeginSpec m i ∧ i.plainRows.val < 2 ^ 32 ∧ i.generatorRows.val < 2 ^ 32 ∧
    (∀ j : Fin m, i.samples[j].val < 2 ^ 32) ∧ i.rows = (n : F P)

def main (m n : Nat) (i : Var (K12Group.BeginInputs m) (F P)) : Circuit (F P) Unit := do
  K12Group.beginCircuit m i
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.plainRows
  Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) i.generatorRows
  Circuit.forEach i.samples fun x => Gadgets.ToBits.rangeCheck 32 (record_pow_lt 32 (by omega)) x
  i.rows === Expression.const (n : F P)

instance elaborated (m n : Nat) :
    ElaboratedCircuit (F P) (K12Group.BeginInputs m) unit (main m n) := by elaborate_circuit

theorem soundness (m n : Nat) :
    FormalAssertion.Soundness (F P) (main m n) (fun _ => True) (Spec m n) := by
  circuit_proof_start [main, K12Group.beginCircuit, Gadgets.ToBits.rangeCheck]
  obtain ⟨hi, hm, hv, hp, hs, hg, hr⟩ := h_input
  have hsample (k : Fin m) :
      Expression.eval env input_var_samples[k.val] = input_samples[k.val] := by
    have hh := congrArg (fun xs : Vector (F P) m => xs[k.val]) hs
    simpa only [eval_vector, Vector.getElem_map] using hh
  simpa only [Spec, K12Group.BeginSpec, circuit_norm, explicit_provable_type,
    hi, hm, hv, hp, hs, hg, hr, eval_vector, Vector.getElem_map, hsample] using h_holds

theorem completeness (m n : Nat) :
    FormalAssertion.Completeness (F P) (main m n) (fun _ => True) (Spec m n) := by
  circuit_proof_start [main, K12Group.beginCircuit, Gadgets.ToBits.rangeCheck]
  obtain ⟨hi, hm, hv, hp, hs, hg, hr⟩ := h_input
  have hsample (k : Fin m) :
      Expression.eval env.toEnvironment input_var_samples[k.val] = input_samples[k.val] := by
    have hh := congrArg (fun xs : Vector (F P) m => xs[k.val]) hs
    simpa only [eval_vector, Vector.getElem_map] using hh
  simpa only [Spec, K12Group.BeginSpec, circuit_norm, explicit_provable_type,
    hi, hm, hv, hp, hs, hg, hr, eval_vector, Vector.getElem_map, hsample] using h_spec

def circuit (m n : Nat) : FormalAssertion (F P) (K12Group.BeginInputs m) where
  main := main m n
  Spec := Spec m n
  soundness := soundness m n
  completeness := completeness m n

structure Reading {m : Nat} (S : OnBytes.Statement) (G : OnBytes.Group)
    (i : K12Group.BeginInputs m (F P)) : Prop where
  inRun : i.inRun = K12Front.bit G.inRun
  members : i.members.val = G.members.size
  plainRows : i.plainRows.val = (G.rows.filter (·.kind == .plain)).size
  samples : i.samples.toList.map ZMod.val = K12Group.sampleCounts S G
  generatorRows : i.generatorRows.val = (G.rows.filter (·.kind == .generator)).size

theorem sum_bound (xs : List Nat) (B : Nat) (h : ∀ x ∈ xs, x < B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem run_bound {m n : Nat} (hm : (m + 2) * 2 ^ 32 < P)
    (S : OnBytes.Statement) (G : OnBytes.Group) (i : K12Group.BeginInputs m (F P))
    (rd : Reading S G i) (h : Spec m n i) : (OnBytes.Slice.runRows S G).size < P := by
  rw [K12Group.runRows_size, ← rd.plainRows, ← rd.generatorRows, ← rd.samples]
  have hs : (i.samples.toList.map ZMod.val).sum ≤ m * 2 ^ 32 := by
    simpa using sum_bound (i.samples.toList.map ZMod.val) (2 ^ 32) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hy
      rw [Vector.getElem_toList] at hky
      subst y
      exact h.2.2.2.1 ⟨k, by simpa using hk⟩)
  have hp := h.2.1
  have hg := h.2.2.1
  have he : (m + 2) * 2 ^ 32 = m * 2 ^ 32 + 2 * 2 ^ 32 := by omega
  omega

theorem bindings_of_spec {m n : Nat} (hm : (m + 2) * 2 ^ 32 < P)
    (s : H2K.PS) (G : OnBytes.Group) (i : K12Group.BeginInputs m (F P))
    (rd : Reading s.d.st G i) (h : Spec m n i) : K12Group.BeginBindings s G i := by
  refine ⟨rd.inRun, ?_, ?_, ?_, ?_, run_bound hm s.d.st G i rd h⟩
  · rw [← rd.members]; exact (ZMod.natCast_zmod_val i.members).symm
  · rw [← rd.plainRows]; exact (ZMod.natCast_zmod_val i.plainRows).symm
  · rw [← rd.samples, List.map_map]
    exact (List.map_id'' (fun x => ZMod.natCast_zmod_val x) _).symm
  · rw [← rd.generatorRows]; exact (ZMod.natCast_zmod_val i.generatorRows).symm

structure Facts (t : T12) (G : OnBytes.Group) (n : Nat) : Prop where
  group : t.st.groups[t.g]? = some G
  layout : t.st.layout t.g = some (K12Bat.inputFor t G).layout
  begin : Ground.ok (Ground.beginRunL t.st t.g) = true
  length : (K12Bat.inputFor t G).rows.size = n

theorem facts_of_spec {m n : Nat} (hm : (m + 2) * 2 ^ 32 < P) (hn : n < P)
    (p : P12) (t : T12) (G : OnBytes.Group) (i : K12Group.BeginInputs m (F P))
    (rd : Reading t.st G i) (h : Spec m n i)
    (hg : t.st.groups[t.g]? = some G)
    (ho : G.members.all (fun o => decide (o < t.st.oracles.size)) = true) : Facts t G n := by
  let ps := lay p [] none t [] []
  have hb : K12Group.BeginBindings ps G i := bindings_of_spec hm ps G i rd h
  have hbegin := K12Group.begin_checks_of_spec ps t.g G ⟨hg, ho⟩ i hb h.1
  have he := K12Group.begin_rows_of_spec ps G i hb h.1
  have hcount : ((K12Bat.inputFor t G).rows.size : F P) = (n : F P) := he.symm.trans h.2.2.2.2
  exact ⟨hg, Own.layout_of_group hg, hbegin,
    K12Front.nat_eq_of_cast_eq (run_bound hm t.st G i rd h) hn hcount⟩

end FlashVerify.Lane.Prox.RecordBatBegin
