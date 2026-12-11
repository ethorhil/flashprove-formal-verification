import FlashVerify.Lane.Prox.RecordBatFrame
import FlashVerify.Lane.Prox.RecordBatchKept
import FlashVerify.Lane.Prox.RecordGroup

/-! BAT's post-batch code and kept checks. Code indices and all kept marks
are cells. Structural preservation proves the no-kept result for the actual
batch; no output row or successful batching is an input verdict. -/
namespace FlashVerify.Lane.Prox.RecordBatPost
open FlashVerify.E3 PartState Record RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

structure Inputs (n : Nat) (F : Type) where
  code : F
  maskCode : F
  keptCount : F
  kept : Vector F n
deriving ProvableStruct

def Spec {n : Nat} (first : Nat × Nat) (i : Inputs n (F P)) : Prop :=
  (first.1 < P ∧ first.2 < P) ∧ i.code = (first.1 : F P) ∧
    i.maskCode = (first.2 : F P) ∧ ∀ k : Fin n, k.val < i.keptCount.val → i.kept[k] ≠ 1

def main (n : Nat) (hn : n ≤ P) (first : Nat × Nat)
    (i : Var (Inputs n) (F P)) : Circuit (F P) Unit := do
  RecordGroup.publicGuard (decide (first.1 < P ∧ first.2 < P)) ()
  i.code === Expression.const (first.1 : F P)
  i.maskCode === Expression.const (first.2 : F P)
  let active ← prefixCircuit n hn i.keptCount
  Circuit.forEach (i.kept.zip active) fun x => do
    let marked ← Gadgets.IsZeroField.circuit (x.1 - 1)
    x.2 * marked === 0

instance elaborated (n : Nat) (hn : n ≤ P) (first : Nat × Nat) :
    ElaboratedCircuit (F P) (Inputs n) unit (main n hn first) := by elaborate_circuit

theorem soundness (n : Nat) (hn : n ≤ P) (first : Nat × Nat) :
    FormalAssertion.Soundness (F P) (main n hn first) (fun _ => True) (Spec first) := by
  circuit_proof_start [main, RecordGroup.publicGuard, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨hc, hm, hcount, hk⟩ := h_input
  obtain ⟨hpub, hc', hm', ha, hs⟩ := h_holds
  refine ⟨hpub, hc', hm', ?_⟩
  intro k hactive hbad
  have ham := ha k
  have hslot := hs k
  have hread := congrArg (fun xs : Vector (F P) n => xs[k]) hk
  simp only [Fin.getElem_fin, Vector.getElem_zip, Vector.getElem_map,
    circuit_norm, if_pos hactive] at ham hslot hread
  rw [ham, hread, hbad, sub_self, if_pos rfl] at hslot
  simp only [one_mul] at hslot
  exact one_ne_zero (hslot.1.symm.trans hslot.2)

theorem completeness (n : Nat) (hn : n ≤ P) (first : Nat × Nat) :
    FormalAssertion.Completeness (F P) (main n hn first) (fun _ => True) (Spec first) := by
  circuit_proof_start [main, RecordGroup.publicGuard, prefixCircuit, Gadgets.IsZeroField.circuit]
  obtain ⟨hc, hm, hcount, hk⟩ := h_input
  obtain ⟨hpub, hc', hm', hs⟩ := h_spec
  refine ⟨by simpa using hpub, hc', hm', ?_⟩
  intro k
  have ha := h_env.1 k
  have he := h_env.2 k
  have hread := congrArg (fun xs : Vector (F P) n => xs[k]) hk
  simp only [Fin.getElem_fin, Vector.getElem_zip, Vector.getElem_map,
    circuit_norm] at ha he hread ⊢
  rw [ha, he, hread]
  by_cases hactive : k.val < input_keptCount.val
  · simp [hactive, sub_ne_zero.mpr (hs k hactive)]
  · simp [hactive]

def circuit (n : Nat) (hn : n ≤ P) (first : Nat × Nat) : FormalAssertion (F P) (Inputs n) where
  main := main n hn first
  Spec := Spec first
  soundness := soundness n hn first
  completeness := completeness n hn first

structure Reading {n : Nat} (i : Inputs n (F P)) (G : OnBytes.Group) : Prop where
  code : G.code = i.code.val
  maskCode : G.maskCode = i.maskCode.val
  kept : G.kept = ((i.kept.toList.take i.keptCount.val).map fun x => decide (x = 1)).toArray

theorem kept_of_spec {n : Nat} (first : Nat × Nat) (i : Inputs n (F P))
    (G : OnBytes.Group) (rd : Reading i G) (h : Spec first i) :
    ∀ j, G.kept.getD j false = false := by
  intro j
  rw [rd.kept]
  by_cases hj : j < n
  · by_cases hc : j < i.keptCount.val
    · have hfalse := h.2.2.2 ⟨j, hj⟩ hc
      simp only [Fin.getElem_fin] at hfalse
      simp [Array.getD, hc, hj, hfalse]
    · simp [Array.getD, hc]
  · simp [Array.getD, hj]

theorem codes_of_spec {n : Nat} (first : Nat × Nat) (i : Inputs n (F P))
    (G : OnBytes.Group) (rd : Reading i G) (h : Spec first i) :
    G.code = first.1 ∧ G.maskCode = first.2 := by
  rw [rd.code, rd.maskCode, h.2.1, h.2.2.1,
    ZMod.val_natCast_of_lt h.1.1, ZMod.val_natCast_of_lt h.1.2]
  exact ⟨rfl, rfl⟩

theorem codes_after (p : P12) (t : T12) (G : OnBytes.Group) (first : Nat × Nat)
    (hg : t.st.groups[t.g]? = some G) (hc : G.code = first.1 ∧ G.maskCode = first.2)
    (row : OnBytes.GroupRow) :
    ((K12Bat.after p t G row).st.groups[t.g]?).any
      (fun H => H.code == first.1 && H.maskCode == first.2) = true := by
  rw [show (K12Bat.after p t G row).st = OnBytes.Slice.begun t.st t.g G from rfl,
    RecordBatRows.begun_group t.st t.g G hg]
  simp [hc.1, hc.2]

theorem noKept_of_batch (p : P12) (t : T12) (G : OnBytes.Group)
    (hkept : ∀ j, G.kept.getD j false = false)
    (x : OnBytes.E) (row : OnBytes.GroupRow)
    (hbatch : Own.batch (OnBytes.Slice.begun t.st t.g G) t.g (K12Bat.inputFor t G) x = some row) :
    noKept (K12Bat.after p t G row) = true := by
  have hrowKept := RecordBatchKept.batch_kept_empty (OnBytes.Slice.begun t.st t.g G) t.g
    (K12Bat.inputFor t G) x hkept row hbatch
  simp only [noKept, K12Bat.after, hrowKept, Array.isEmpty_empty, Bool.true_and,
    List.all_eq_true]
  intro j hj
  simp only [K12Bat.inputFor, Own.layoutOf, hkept, Bool.not_false]

end FlashVerify.Lane.Prox.RecordBatPost
