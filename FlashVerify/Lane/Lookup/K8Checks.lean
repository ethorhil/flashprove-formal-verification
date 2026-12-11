import FlashVerify.Lane.Lookup.K8Arith
import FlashVerify.Lane.Lookup.K8Second

/-! Static lists of arithmetic assertions on shared source cells. The circuit
computes every checked expression; no expected value or success bit is supplied
by the prover. The word bridge retains canonicity only at compared words. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Checks
open FlashVerify.E3 OnBytes OnBytes.Model
open Arith
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

abbrev Rule (n : Nat) := Term n × Bool
def Holds {n : Nat} (rules : List (Rule n))
    (xs : Vector (Ext (ZMod Code.pGold)) n) : Prop :=
  ∀ r ∈ rules, Test r.2 (r.1.value xs)

def nilMain {n : Nat} (_ : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := pure ⟨0,0,0⟩
instance nilElaborated {n : Nat} :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (nilMain (n := n)) := by
  elaborate_circuit
def nilCircuit {n : Nat} : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext where
  main := nilMain
  Spec _ _ _ := True
  soundness := by circuit_proof_start [nilMain]
  completeness := by circuit_proof_start [nilMain]

def consMain {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let _ ← assertion r.1 r.2 xs
  C xs
instance consElaborated {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (consMain r C) := by
  elaborate_circuit

theorem cons_soundness {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (P : Vector (Ext (ZMod Code.pGold)) n → Prop)
    (hA : ∀ xs d, C.Assumptions xs d)
    (hC : ∀ xs o a, C.Spec xs o a → P xs)
    :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (consMain r C)
      (fun _ _ => True) (fun xs _ _ => Test r.2 (r.1.value xs) ∧ P xs) := by
  circuit_proof_start [consMain, Arith.assertion]
  obtain ⟨hr,hc⟩ := h_holds
  exact ⟨⟨by simpa only [← h_input] using hr,
    by simpa only [← h_input] using hC _ _ _ (hc (hA _ _))⟩, Or.inr (hA _ _)⟩

theorem cons_completeness {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (P : Vector (Ext (ZMod Code.pGold)) n → Prop)
    (aC : ∀ xs o a, P xs → C.ProverAssumptions xs o a) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (consMain r C)
      (fun xs _ _ => Test r.2 (r.1.value xs) ∧ P xs) (fun _ _ _ => True) := by
  circuit_proof_start [consMain, Arith.assertion]
  exact ⟨h_assumptions.1, aC _ _ _ h_assumptions.2⟩

def compiled {n : Nat} : (rules : List (Rule n)) →
    { C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext //
      (∀ xs o a, C.Spec xs o a → Holds rules xs) ∧
      (∀ xs o a, Holds rules xs → C.ProverAssumptions xs o a) ∧
      C.channelsWithRequirements = [] ∧ (∀ xs d, C.Assumptions xs d) }
  | [] => ⟨nilCircuit, by simp [Holds], by intros; trivial, rfl, by intros; trivial⟩
  | r :: rs =>
    let C := compiled rs
    let h : Holds (r :: rs) = fun xs => Test r.2 (r.1.value xs) ∧ Holds rs xs := by
      funext xs; exact propext (by simp [Holds])
    ⟨{ main := consMain r C.1
       Spec xs _ _ := Test r.2 (r.1.value xs) ∧ Holds rs xs
       ProverAssumptions xs _ _ := Test r.2 (r.1.value xs) ∧ Holds rs xs
       requirementsChannelsLawful := by
         preserve_tactic_target
         dsimp only [consMain]
         simp only [circuit_norm, seval]
         try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
         all_goals simp [C.2.2.2.1]
       soundness := cons_soundness r C.1 (Holds rs) C.2.2.2.2 C.2.1
       completeness := cons_completeness r C.1 (Holds rs) C.2.2.1 },
      by simpa only [h] using fun _ _ _ h => h,
      by simpa only [h] using fun _ _ _ h => h, rfl, by intros; trivial⟩

def circuit {n : Nat} (rules : List (Rule n)) :
    GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext := (compiled rules).1
theorem circuit_spec {n : Nat} (rs : List (Rule n)) {xs : Inputs n (ZMod Code.pGold)}
    {o : Ext (ZMod Code.pGold)} {a : ProverData (ZMod Code.pGold)}
    (h : (circuit rs).Spec xs o a) : Holds rs xs := (compiled rs).2.1 xs o a h
theorem circuit_assumptions {n : Nat} (rs : List (Rule n))
    (xs : Inputs n (ZMod Code.pGold)) (o : ProverData (ZMod Code.pGold))
    (a : ProverHint (ZMod Code.pGold))
    (h : Holds rs xs) : (circuit rs).ProverAssumptions xs o a :=
  (compiled rs).2.2.1 xs o a h

def equal {n : Nat} (a b : Term n) : Rule n := ⟨.sub a b,false⟩
def nonzero {n : Nat} (a : Term n) : Rule n := ⟨a,true⟩
theorem holds_append {n : Nat} (a b : List (Rule n)) (xs : Inputs n (ZMod Code.pGold)) :
    Holds (a ++ b) xs ↔ Holds a xs ∧ Holds b xs := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append_left _ hr),
      fun r hr => h r (List.mem_append_right _ hr)⟩
  · rintro ⟨ha,hb⟩ r hr
    exact (List.mem_append.mp hr).elim (ha r) (hb r)
theorem holds_flatMap {α : Type} {n : Nat} (as : List α) (f : α → List (Rule n))
    (xs : Inputs n (ZMod Code.pGold)) :
    Holds (as.flatMap f) xs ↔ ∀ a ∈ as, Holds (f a) xs := by
  constructor
  · intro h a ha r hr
    exact h r (List.mem_flatMap.mpr ⟨a,ha,hr⟩)
  · intro h r hr
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
    exact h a ha r hr
theorem holds_equal {n : Nat} (a b : Term n) (xs : Inputs n (ZMod Code.pGold)) :
    Holds [equal a b] xs ↔ a.value xs = b.value xs := by
  simp [Holds, equal, Test, Term.value, sub_eq_zero]
theorem holds_nonzero {n : Nat} (a : Term n) (xs : Inputs n (ZMod Code.pGold)) :
    Holds [nonzero a] xs ↔ a.value xs ≠ 0 := by simp [Holds, nonzero, Test]

theorem equal_words {n : Nat} (a b : Term n) (xs : Vector E n)
    (ca : okE (a.word xs) = true) (cb : okE (b.word xs) = true) :
    Holds [equal a b] (xs.map Self.readExt) ↔ (a.word xs == b.word xs) = true := by
  rw [holds_equal, Second.beq_read _ _ ca cb, Arith.readE_same, Arith.readE_same,
    word_value, word_value]

theorem nonzero_words {n : Nat} (a : Term n) (xs : Vector E n)
    (ca : okE (a.word xs) = true) :
    Holds [nonzero a] (xs.map Self.readExt) ↔ (!isZeroE (a.word xs)) = true := by
  rw [holds_nonzero, Bool.not_eq_true', ← Self.nonzero_iff _ ca,
    Arith.readE_same, word_value]

end FlashVerify.Lane.Lookup.K8Claims.Checks
