import FlashVerify.Lane.Prox.RecordBasePlan

/-! BASE's claim and one-member layout are data cells. The one-entry array
capacities are a layout choice for this consumer: every accepted BASE layout
has exactly one entry. Counts still decode missing entries and are constrained.
The claim's coefficient payload is framed; its kept length is a cell. -/
namespace FlashVerify.Lane.Prox.RecordBaseClaim
open FlashVerify.E3
open PartState
open VerifiableInference.Desc VerifiableInference.Desc.K12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure Data (F : Type) where
  rowKept : F
  k : F
  h : F
  logEll : F
  logEllZk : F
  memberCount : F
  member : F
  keptCount : F
  kept : F
  mainCount : F
  mainPresent : F
  mainFirst : F
  maskCount : F
  maskPresent : F
  maskFirst : F
deriving ProvableStruct

def optionAbs (tag value : F P) : Option Nat :=
  if tag = 1 then some value.val else none

def layoutAbs (x : Data (F P)) : OnBytes.GroupLayout where
  k := x.k.val
  h := x.h.val
  logEll := x.logEll.val
  logEllZk := x.logEllZk.val
  members := ([x.member.val].take x.memberCount.val).toArray
  kept := ([decide (x.kept = 1)].take x.keptCount.val).toArray
  mainFirst := ([optionAbs x.mainPresent x.mainFirst].take x.mainCount.val).toArray
  maskFirst := ([optionAbs x.maskPresent x.maskFirst].take x.maskCount.val).toArray

def rowAbs (frame : OnBytes.GroupRow) (x : Data (F P)) : OnBytes.GroupRow :=
  { frame with kept := Array.ofFn fun k : Fin x.rowKept.val => frame.kept.getD k.val default }

def claimRow (frame : T12) : OnBytes.GroupRow :=
  match frame.pass with | .claim r _ => r | _ => default

/-- The underlying front state remains available unchanged. Only the claim
payload's data encoding is extended, including the full layout. -/
def abs {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (a : Data (F P)) : T12 :=
  { frontAbs codes frame x with
    pass := if x.passing = 1 then .claim (rowAbs (claimRow frame) a) (layoutAbs a)
      else (frontAbs codes frame x).pass }

abbrev Inputs := ProvablePair FrontMetaCells Data

def inputOf {w : FrontSize} {F : Type} (x : FrontCells w F) (a : Data F) : Inputs F :=
  (x.counts, a)

def Spec (i : Inputs (F P)) : Prop :=
  i.1.passing = 1 ∧ i.1.maskPresent = 1 ∧ i.2.rowKept = 0 ∧
  i.2.k = 1 ∧ i.2.h = 0 ∧ i.2.memberCount = 1 ∧ i.2.keptCount = 1 ∧ i.2.kept ≠ 1 ∧
  i.2.mainCount = 1 ∧ i.2.mainPresent = 1 ∧ i.2.mainFirst = 0 ∧
  i.2.maskCount = 1 ∧ i.2.maskPresent = 1 ∧ i.2.maskFirst = 0

def main (i : Var Inputs (F P)) : Circuit (F P) Unit := do
  i.1.passing === 1
  i.1.maskPresent === 1
  i.2.rowKept === 0
  i.2.k === 1
  i.2.h === 0
  i.2.memberCount === 1
  i.2.keptCount === 1
  let kept ← Gadgets.IsZeroField.circuit (i.2.kept - 1)
  kept === 0
  i.2.mainCount === 1
  i.2.mainPresent === 1
  i.2.mainFirst === 0
  i.2.maskCount === 1
  i.2.maskPresent === 1
  i.2.maskFirst === 0

instance elaborated : ElaboratedCircuit (F P) Inputs unit main := by elaborate_circuit

theorem soundness : FormalAssertion.Soundness (F P) main (fun _ => True) Spec := by
  circuit_proof_start [main, Gadgets.IsZeroField.circuit]
  have hi : (ProvableStruct.eval env input_var.1, ProvableStruct.eval env input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  obtain ⟨hp, hm, hr, hk, hh, hn, hkn, hz, hz0, hmn, hmp, hmf, hzn, hzp, hzf⟩ := h_holds
  refine ⟨hp, hm, hr, hk, hh, hn, hkn, ?_, hmn, hmp, hmf, hzn, hzp, hzf⟩
  intro he
  change (ProvableStruct.eval env input_var.2).kept = 1 at he
  rw [he, sub_self, if_pos rfl] at hz
  exact one_ne_zero (hz.symm.trans hz0)

theorem completeness : FormalAssertion.Completeness (F P) main (fun _ => True) Spec := by
  circuit_proof_start [main, Gadgets.IsZeroField.circuit]
  have hi : (ProvableStruct.eval env.toEnvironment input_var.1,
      ProvableStruct.eval env.toEnvironment input_var.2) = input := by
    simpa only [circuit_norm] using h_input
  obtain rfl := hi
  obtain ⟨hp, hm, hr, hk, hh, hn, hkn, hkept, hmn, hmp, hmf, hzn, hzp, hzf⟩ := h_spec
  refine ⟨hp, hm, hr, hk, hh, hn, hkn, ?_, hmn, hmp, hmf, hzn, hzp, hzf⟩
  simpa only [if_neg (sub_ne_zero.mpr hkept)] using h_env

def circuit : FormalAssertion (F P) Inputs where
  main := main
  Spec := Spec
  soundness := soundness
  completeness := completeness

theorem layout_of_spec (i : Inputs (F P)) (h : Spec i) :
    lastMember (layoutAbs i.2) = some i.2.member.val := by
  obtain ⟨_, _, _, hk, hh, hn, hkn, hkept, hmn, hmp, hmf, hzn, hzp, hzf⟩ := h
  have hv1 : (1 : F P).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by norm_num [P, Code.pGold_eq])
  simp [lastMember, layoutAbs, optionAbs, hk, hh, hn, hkn, hkept, hmn, hmp, hmf,
    hzn, hzp, hzf, hv1]

structure Facts {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (a : Data (F P)) : Prop where
  pass : (abs codes frame x a).pass = .claim (rowAbs (claimRow frame) a) (layoutAbs a)
  noKept : (rowAbs (claimRow frame) a).kept.isEmpty = true
  lastMember : lastMember (layoutAbs a) = some a.member.val
  mask : (abs codes frame x a).mask = some x.mask.val

theorem facts_of_spec {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (a : Data (F P)) (h : Spec (inputOf x a)) :
    Facts codes frame x a := by
  refine ⟨?_, ?_, layout_of_spec _ h, ?_⟩
  · simp only [abs, inputOf, FrontCells.passing, FrontCells.counts] at h ⊢
    rw [if_pos h.1]
  · have hr : a.rowKept = 0 := h.2.2.1
    simp [rowAbs, hr]
  · change (if x.maskPresent = 1 then some x.mask.val else none) = _
    exact if_pos h.2.1

theorem facts_of_circuit {w : FrontSize} (codes : OnBytes.Codes) (frame : T12)
    (x : FrontCells w (F P)) (a : Data (F P))
    (offset : Nat) (env : Environment (F P)) (iv : Var Inputs (F P))
    (hi : eval env iv = inputOf x a)
    (hh : ConstraintsHold.Soundness env ((main iv).operations offset)) :
    Facts codes frame x a :=
  facts_of_spec codes frame x a ((soundness offset env iv _ hi trivial hh).1)

end FlashVerify.Lane.Prox.RecordBaseClaim
