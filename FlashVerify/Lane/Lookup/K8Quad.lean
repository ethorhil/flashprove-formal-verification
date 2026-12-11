import FlashVerify.Lane.Lookup.K8Checks

/-! K8-7 lowering, G1: a shallow compiler for the same rule lists.

`Checks.circuit` gives every `.mul` its own `E3.Mul` (3 cells). `circuitQ` instead writes each
rule as one assertion on the three coordinates of the term, read as cell expressions
(`Term.expr`: `.mul` is the cubic product formula, no cells). A zero rule costs 3 constraints
and no cell; a nonzero rule keeps the witnessed inverse (3 cells). The Spec is the same
`Holds rs xs`, so every relation proved about a rule list carries over.

Shared intermediate values (powers of theta, the read factors) are not witnessed here: they
are extra source cells of the plan, and the rules constrain them; soundness holds for every
value of those cells. A rule's constraint degree is `Term.deg` of its term (`Shallow`: at
most 2; a nonzero rule adds 1 for the inverse). Degree is checked by the tests. -/
namespace FlashVerify.Lane.Lookup.K8Claims.Arith
open FlashVerify.E3 OnBytes OnBytes.Model
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

/-- The term as cell expressions; no cells are allocated. -/
def Term.expr {n : Nat} (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Term n → Var Ext (ZMod Code.pGold)
  | .source j => xs[j]
  | .literal x => ⟨.const x.c0, .const x.c1, .const x.c2⟩
  | .add a b => addV (a.expr xs) (b.expr xs)
  | .sub a b => subV (a.expr xs) (b.expr xs)
  | .mul a b => mulExpr (a.expr xs) (b.expr xs)

/-- Polynomial degree of the term in the source cells. -/
def Term.deg {n : Nat} : Term n → Nat
  | .source _ => 1
  | .literal _ => 0
  | .add a b => max a.deg b.deg
  | .sub a b => max a.deg b.deg
  | .mul a b => a.deg + b.deg

/-- G1's side condition: degree at most 2 in the leaves. -/
def Shallow {n : Nat} (t : Term n) : Prop := t.deg ≤ 2
instance {n : Nat} (t : Term n) : Decidable (Shallow t) := inferInstanceAs (Decidable (_ ≤ _))

theorem eval_mulExpr (env : Environment (ZMod Code.pGold)) (a b : Var Ext (ZMod Code.pGold)) :
    toE (ProvableStruct.eval env (mulExpr a b)) =
      toE (ProvableStruct.eval env a) * toE (ProvableStruct.eval env b) := by
  apply Code.Cubic.ext <;> simp [mulExpr, toE, circuit_norm, explicit_provable_type]

theorem expr_eval {n : Nat} (env : Environment (ZMod Code.pGold))
    (xs : Var (Inputs n) (ZMod Code.pGold)) (t : Term n) :
    toE (ProvableStruct.eval env (t.expr xs)) = t.value (eval env xs) := by
  induction t with
  | source j =>
    simp only [Term.expr, Term.value, Fin.getElem_fin]
    rw [← getElem_eval_vector env xs j.val j.isLt, ProvableStruct.eval_eq_eval]
  | literal x =>
    apply Code.Cubic.ext <;> simp [Term.expr, Term.value, toE, circuit_norm, explicit_provable_type]
  | add a b ha hb => simp only [Term.expr, Term.value, eval_addV, ha, hb]
  | sub a b ha hb => simp only [Term.expr, Term.value, eval_subV, ha, hb]
  | mul a b ha hb => simp only [Term.expr, Term.value, eval_mulExpr, ha, hb]

def assertQMain {n : Nat} (t : Term n) (nz : Bool)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) :=
  finishCircuit nz (t.expr xs)
instance assertQElaborated {n : Nat} (t : Term n) (nz : Bool) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (assertQMain t nz) := by
  cases nz <;> elaborate_circuit

theorem assertQ_soundness {n : Nat} (t : Term n) (nz : Bool) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (assertQMain t nz)
      (fun _ _ => True) (fun xs _ _ => Test nz (t.value xs)) := by
  circuit_proof_start [assertQMain, finishCircuit]
  simpa only [expr_eval, h_input] using h_holds
theorem assertQ_completeness {n : Nat} (t : Term n) (nz : Bool) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (assertQMain t nz)
      (fun xs _ _ => Test nz (t.value xs)) (fun _ _ _ => True) := by
  circuit_proof_start [assertQMain, finishCircuit]
  simpa only [expr_eval, h_input] using h_assumptions

def assertionQ {n : Nat} (t : Term n) (nz : Bool) :
    GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext where
  main := assertQMain t nz
  Spec xs _ _ := Test nz (t.value xs)
  ProverAssumptions xs _ _ := Test nz (t.value xs)
  requirementsChannelsLawful := by
    preserve_tactic_target
    dsimp only [assertQMain]
    simp only [circuit_norm, seval]
    try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
  soundness := assertQ_soundness t nz
  completeness := assertQ_completeness t nz

end FlashVerify.Lane.Lookup.K8Claims.Arith

namespace FlashVerify.Lane.Lookup.K8Claims.Checks
open FlashVerify.E3 OnBytes OnBytes.Model
open Arith
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option Elab.async false

def consQMain {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (xs : Var (Inputs n) (ZMod Code.pGold)) :
    Circuit (ZMod Code.pGold) (Var Ext (ZMod Code.pGold)) := do
  let _ ← assertionQ r.1 r.2 xs
  C xs
instance consQElaborated {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext) :
    ElaboratedCircuit (ZMod Code.pGold) (Inputs n) Ext (consQMain r C) := by
  elaborate_circuit

theorem consQ_soundness {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (P : Vector (Ext (ZMod Code.pGold)) n → Prop)
    (hA : ∀ xs d, C.Assumptions xs d)
    (hC : ∀ xs o a, C.Spec xs o a → P xs) :
    GeneralFormalCircuit.Soundness (ZMod Code.pGold) (consQMain r C)
      (fun _ _ => True) (fun xs _ _ => Test r.2 (r.1.value xs) ∧ P xs) := by
  circuit_proof_start [consQMain, Arith.assertionQ]
  obtain ⟨hr,hc⟩ := h_holds
  exact ⟨⟨by simpa only [← h_input] using hr,
    by simpa only [← h_input] using hC _ _ _ (hc (hA _ _))⟩, Or.inr (hA _ _)⟩

theorem consQ_completeness {n : Nat} (r : Rule n)
    (C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext)
    (P : Vector (Ext (ZMod Code.pGold)) n → Prop)
    (aC : ∀ xs o a, P xs → C.ProverAssumptions xs o a) :
    GeneralFormalCircuit.Completeness (ZMod Code.pGold) (consQMain r C)
      (fun xs _ _ => Test r.2 (r.1.value xs) ∧ P xs) (fun _ _ _ => True) := by
  circuit_proof_start [consQMain, Arith.assertionQ]
  exact ⟨h_assumptions.1, aC _ _ _ h_assumptions.2⟩

def compiledQ {n : Nat} : (rules : List (Rule n)) →
    { C : GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext //
      (∀ xs o a, C.Spec xs o a → Holds rules xs) ∧
      (∀ xs o a, Holds rules xs → C.ProverAssumptions xs o a) ∧
      C.channelsWithRequirements = [] ∧ (∀ xs d, C.Assumptions xs d) }
  | [] => ⟨nilCircuit, by simp [Holds], by intros; trivial, rfl, by intros; trivial⟩
  | r :: rs =>
    let C := compiledQ rs
    let h : Holds (r :: rs) = fun xs => Test r.2 (r.1.value xs) ∧ Holds rs xs := by
      funext xs; exact propext (by simp [Holds])
    ⟨{ main := consQMain r C.1
       Spec xs _ _ := Test r.2 (r.1.value xs) ∧ Holds rs xs
       ProverAssumptions xs _ _ := Test r.2 (r.1.value xs) ∧ Holds rs xs
       requirementsChannelsLawful := by
         preserve_tactic_target
         dsimp only [consQMain]
         simp only [circuit_norm, seval]
         try (unfold_formal_circuit_consts; simp only [circuit_norm, seval])
         all_goals simp [C.2.2.2.1]
       soundness := consQ_soundness r C.1 (Holds rs) C.2.2.2.2 C.2.1
       completeness := consQ_completeness r C.1 (Holds rs) C.2.2.1 },
      by simpa only [h] using fun _ _ _ h => h,
      by simpa only [h] using fun _ _ _ h => h, rfl, by intros; trivial⟩

/-- G1: the shallow compiler. Same rule list and Spec as `circuit`, no product cells. -/
def circuitQ {n : Nat} (rules : List (Rule n)) :
    GeneralFormalCircuit (ZMod Code.pGold) (Inputs n) Ext := (compiledQ rules).1
theorem circuitQ_spec {n : Nat} (rs : List (Rule n)) {xs : Inputs n (ZMod Code.pGold)}
    {o : Ext (ZMod Code.pGold)} {a : ProverData (ZMod Code.pGold)}
    (h : (circuitQ rs).Spec xs o a) : Holds rs xs := (compiledQ rs).2.1 xs o a h
theorem circuitQ_assumptions {n : Nat} (rs : List (Rule n))
    (xs : Inputs n (ZMod Code.pGold)) (o : ProverData (ZMod Code.pGold))
    (a : ProverHint (ZMod Code.pGold))
    (h : Holds rs xs) : (circuitQ rs).ProverAssumptions xs o a :=
  (compiledQ rs).2.2.1 xs o a h
theorem circuitQ_requirements {n : Nat} (rs : List (Rule n)) :
    (circuitQ rs).channelsWithRequirements = [] := (compiledQ rs).2.2.2.1

end FlashVerify.Lane.Lookup.K8Claims.Checks
