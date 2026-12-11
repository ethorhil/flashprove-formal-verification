import FlashVerify.Lane.Prox.K12Front
import Johnson.G.PackLit
import Johnson.Desc.K12.Law.PlacesFull
import Johnson.Desc.K12.Law.PlaceKeyRangesFull
import Johnson.Desc.K15.TypedP

/-! Instantiation of the front's public code representation at the three
full-size code catalogues. No public-file bytes or hash oracle are reduced.
Container capacities remain explicit layout parameters; these certificates
do not assert that arbitrary producer rows fit a chosen finite carrier. -/
namespace FlashVerify.Lane.Prox.RecordFront
open FlashVerify.E3 PartState Record
open VerifiableInference.Desc VerifiableInference.Desc.K12
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

inductive StoredFile where
  | key | entry | proof
  deriving DecidableEq

def storedCodes : StoredFile → OnBytes.Codes
  | .key => Johnson.G.codesFull0
  | .entry => Johnson.G.codesFull1
  | .proof => Johnson.G.codesFull2

theorem storedCodeBounds (file : StoredFile) : RowCodeBounds (storedCodes file) := by
  cases file <;> constructor <;> decide +kernel

theorem storedCodeSizes (file : StoredFile) :
    (storedCodes file).base.size < P ∧ (storedCodes file).mask.size < P := by
  cases file <;> decide +kernel

/-- All code lengths fit the range-comparison circuit's honest-prover domain. -/
theorem storedCodeLengths (file : StoredFile) :
    (∀ c ∈ (storedCodes file).base, c.ell < 2 ^ 32) ∧
    (∀ c ∈ (storedCodes file).mask, c.ell < 2 ^ 32) := by
  cases file <;> constructor <;> decide +kernel

/-- A stored-code front needs no separate public-code encoding hypothesis.
This is the circuit used by K12Front, not a value-level row-validity premise. -/
theorem guarded_front_stored_of_circuit (file : StoredFile) (p : P12) (w : FrontSize)
    (bounds : FrontBounds w (storedCodes file)) (capacity : RowCapacity w.row)
    (layout : FrontCells w (F P)) (frame : T12) (x : FrontCells w (F P))
    (t : T12) (state : t = frontAbs (storedCodes file) frame x)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Front.Inputs w (storedCodes file)) (F P))
    (hi : eval env iv = fullInputOf (storedCodes file) x)
    (hh : ConstraintsHold.Soundness env
      ((K12Front.main p w (storedCodes file) bounds capacity layout iv).operations offset)) :
    (guardedProximityTestParts.front p).planOk = true ∧
      (guardedProximityTestParts.front p).decide t rs gs = .ok t :=
  K12Front.guarded_front_of_circuit p w (storedCodes file) bounds capacity
    (storedCodeBounds file) layout frame x t state rs gs offset env iv hi hh

/-- The nine written instances, named as in K12Kind. Keeping the parameter
projection here avoids importing the unrelated whole-kind contract closure. -/
inductive StoredFront where
  | proof_1_2 | proof_2_9 | proof_2_10 | proof_3_2
  | key_1_5 | key_2_9 | key_2_10 | key_3_2 | link_7
  deriving DecidableEq

def storedParams : StoredFront → P12
  | .proof_1_2 => H2K.Member.piLFull
  | .proof_2_9 => { H2K.Member.piUFull with place := ⟨2, none, 9, .K12⟩ }
  | .proof_2_10 => { H2K.Member.piOFull with place := ⟨2, none, 10, .K12⟩ }
  | .proof_3_2 => { H2K.Member.piWFull with place := ⟨3, none, 2, .K12⟩ }
  | .key_1_5 => H2K.Member.piKRFull
  | .key_2_9 => H2K.Member.piKUFull
  | .key_2_10 => H2K.Member.piKOFull
  | .key_3_2 => H2K.Member.piKWFull
  | .link_7 =>
    let place : Place := ⟨1, none, 6, .K12⟩
    ((Desc.K15.numsOf Desc.K15.frP).map (H2U.proximityTestParametersAt place)).getD
      (H2U.noP12 place)

def instanceFile : StoredFront → StoredFile
  | .proof_1_2 | .proof_2_9 | .proof_2_10 | .proof_3_2 => .proof
  | .key_1_5 | .key_2_9 | .key_2_10 | .key_3_2 => .key
  | .link_7 => .entry

/-- The actual written P12 values, including their piece addresses. -/
abbrev storedFrontMain (inst : StoredFront) (w : FrontSize)
    (bounds : FrontBounds w (storedCodes (instanceFile inst)))
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P)) :=
  K12Front.main (storedParams inst) w (storedCodes (instanceFile inst)) bounds capacity layout

theorem storedFrontPlan_ok (inst : StoredFront) :
    (guardedProximityTestParts.front (storedParams inst)).planOk = true := by
  cases inst <;> decide +kernel

/-- All nine written stored-plan fronts use the cell-computed row checker.
The remaining state equality is the carried-state authentication boundary.
No record predicate, code-encoding bound, or fixed row geometry is assumed. -/
theorem stored_front_of_circuit (inst : StoredFront) (w : FrontSize)
    (bounds : FrontBounds w (storedCodes (instanceFile inst)))
    (capacity : RowCapacity w.row) (layout : FrontCells w (F P))
    (frame : T12) (x : FrontCells w (F P))
    (t : T12) (state : t = frontAbs (storedCodes (instanceFile inst)) frame x)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (offset : Nat) (env : Environment (F P))
    (iv : Var (K12Front.Inputs w (storedCodes (instanceFile inst))) (F P))
    (hi : eval env iv = fullInputOf (storedCodes (instanceFile inst)) x)
    (hh : ConstraintsHold.Soundness env
      ((storedFrontMain inst w bounds capacity layout iv).operations offset)) :
    (guardedProximityTestParts.front (storedParams inst)).planOk = true ∧
      (guardedProximityTestParts.front (storedParams inst)).decide t rs gs = .ok t :=
  guarded_front_stored_of_circuit (instanceFile inst) (storedParams inst) w bounds capacity
    layout frame x t state rs gs offset env iv hi hh

end FlashVerify.Lane.Prox.RecordFront
