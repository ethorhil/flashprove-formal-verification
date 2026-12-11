import FlashVerify.Lane.Prox.RecordGroup
import FlashVerify.Lane.Prox.K12Bat

/-! BAT public-plan and view-shape checks. The view input is three data
lengths. Their representation equations bind them to the RC-1 view; the circuit
checks emptiness and derives the heard, keyed and range tests. -/
namespace FlashVerify.Lane.Prox.RecordBatView
open FlashVerify.E3 PartState RecordFront
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure Inputs (F : Type) where
  vals : F
  poss : F
  trits : F
deriving ProvableStruct

def publicCheck (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) : Bool :=
  (guardedProximityTestParts.bat p [d]).planOk &&
  codesFit p { codes := codes } && d.opens.isEmpty &&
  (d.entry.name == "BAT" && d.entry.drawNZ == 0 && d.entry.count == 1 &&
    d.entry.msg == 0 && d.entry.roots == 0 && d.entry.answers == 0 &&
    d.entry.poss == 0 && d.entry.trits == 0 && d.entry.drawE == 1)

def Spec (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) (i : Inputs (F P)) : Prop :=
  publicCheck p d codes = true ∧ i.vals = 0 ∧ i.poss = 0 ∧ i.trits = 0

def main (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes)
    (i : Var Inputs (F P)) : Circuit (F P) Unit := do
  RecordGroup.publicGuard (publicCheck p d codes) ()
  i.vals === 0
  i.poss === 0
  i.trits === 0

instance elaborated (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) :
    ElaboratedCircuit (F P) Inputs unit (main p d codes) := by elaborate_circuit

theorem soundness (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) :
    FormalAssertion.Soundness (F P) (main p d codes) (fun _ => True) (Spec p d codes) := by
  circuit_proof_start [main, RecordGroup.publicGuard]
  exact h_holds

theorem completeness (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) :
    FormalAssertion.Completeness (F P) (main p d codes) (fun _ => True) (Spec p d codes) := by
  circuit_proof_start [main, RecordGroup.publicGuard]
  exact h_spec

def circuit (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes) :
    FormalAssertion (F P) Inputs where
  main := main p d codes
  Spec := Spec p d codes
  soundness := soundness p d codes
  completeness := completeness p d codes

structure Reading (i : Inputs (F P)) (r : Fmt.RoundView) : Prop where
  vals : i.vals.val = r.vals.length
  poss : i.poss.val = r.drawn.poss.length
  trits : i.trits.val = r.drawn.trits.length

structure Facts (p : P12) (d : Fmt.DeclaredRound) (S : OnBytes.Statement)
    (r : Fmt.RoundView) (gs : List (List (Nat × List UInt64))) : Prop where
  plan : (guardedProximityTestParts.bat p [d]).planOk = true
  codes : codesFit p S = true
  heard : K12Bat.heardChecks d.entry r = true
  noOpen : keyed p [d] gs = []
  range : inRange [d] [r] = true

theorem facts_of_spec (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes)
    (i : Inputs (F P)) (S : OnBytes.Statement) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hc : S.codes = codes)
    (reading : Reading i r) (h : Spec p d codes i) : Facts p d S r gs := by
  obtain ⟨hpub, hv, hp, ht⟩ := h
  have hv0 : r.vals = [] := List.length_eq_zero_iff.mp (by simpa [hv] using reading.vals.symm)
  have hp0 : r.drawn.poss = [] := List.length_eq_zero_iff.mp (by simpa [hp] using reading.poss.symm)
  have ht0 : r.drawn.trits = [] := List.length_eq_zero_iff.mp (by simpa [ht] using reading.trits.symm)
  change (_ && _ && _ && _) = true at hpub
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hpub
  obtain ⟨⟨⟨hplan, hcodes⟩, hopen⟩, hentry⟩ := hpub
  have ho : d.opens = [] := List.isEmpty_iff.mp hopen
  refine ⟨hplan, ?_, ?_, ?_, ?_⟩
  · simpa only [codesFit, hc] using hcodes
  · simpa only [K12Bat.heardChecks, hv0, hp0, ht0, List.isEmpty_nil, Bool.and_true] using hentry
  · simp [keyed, ho]
  · simp [inRange, hp0]

theorem facts_of_circuit (p : P12) (d : Fmt.DeclaredRound) (codes : OnBytes.Codes)
    (i : Inputs (F P)) (S : OnBytes.Statement) (r : Fmt.RoundView)
    (gs : List (List (Nat × List UInt64))) (hc : S.codes = codes) (reading : Reading i r)
    (offset : Nat) (env : Environment (F P)) (iv : Var Inputs (F P))
    (hi : eval env iv = i)
    (hh : ConstraintsHold.Soundness env ((main p d codes iv).operations offset)) :
    Facts p d S r gs :=
  facts_of_spec p d codes i S r gs hc reading
    ((soundness p d codes offset env iv i hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordBatView
