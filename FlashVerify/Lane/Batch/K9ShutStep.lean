import FlashVerify.Lane.Batch.K9ShutState
import FlashVerify.Lane.Batch.K9Seq

/-!
# A shut row that carries the whole upstream state

The row checks link presence, writes the three flags, and forwards the rest's 20 cells.
`simulates` quantifies every upstream state represented by the input. The K10-C owner
splices this row after closing; no closing guard or clear effect is assumed proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FlashVerify.Lane.Batch.K9ShutStep

open FlashVerify.Contract
open FlashVerify.Serial
open VerifiableInference.Desc.First (S linkP linkP_lawful)
open K9ShutState

abbrev Cells := ProvablePair Core RestCut

def post (x : Cells (F P)) : Cells (F P) := (⟨1, 0, 1, 1⟩, x.2)

def Spec (x o : Cells (F P)) : Prop := x.1.live = 1 ∧ o = post x

def main (x : Var Cells (F P)) : Circuit (F P) (Var Cells (F P)) := do
  x.1.live === 1
  return (⟨1, 0, 1, 1⟩, x.2)

instance elaborated : ElaboratedCircuit (F P) Cells Cells main := by
  elaborate_circuit

theorem soundness :
    GeneralFormalCircuit.Soundness (F P) main (fun _ _ => True)
      (fun x o _ => Spec x o) := by
  circuit_proof_start [main, Spec, post]
  have hc : ProvableStruct.eval env input_var.1 = input.1 := by
    simpa only [ProvableStruct.eval_eq_eval] using congrArg Prod.fst h_input
  have ht : ProvableStruct.eval env input_var.2 = input.2 := by
    simpa only [ProvableStruct.eval_eq_eval] using congrArg Prod.snd h_input
  rw [hc] at h_holds
  exact ⟨h_holds, by rw [ht]⟩

theorem completeness :
    GeneralFormalCircuit.Completeness (F P) main (fun x _ _ => x.1.live = 1)
      (fun x o _ => Spec x o) := by
  circuit_proof_start [main, Spec, post]
  have hc : ProvableStruct.eval env.toEnvironment input_var.1 = input.1 := by
    simpa only [ProvableStruct.eval_eq_eval, ProvableStruct.eval_eq_eval_prover] using
      congrArg Prod.fst h_input
  have ht : ProvableStruct.eval env.toEnvironment input_var.2 = input.2 := by
    simpa only [ProvableStruct.eval_eq_eval, ProvableStruct.eval_eq_eval_prover] using
      congrArg Prod.snd h_input
  rw [hc, ht]
  exact ⟨h_assumptions, h_assumptions, rfl⟩

def circuit : GeneralFormalCircuit (F P) Cells Cells where
  main := main
  elaborated := elaborated
  Spec x o _ := Spec x o
  ProverAssumptions x _ _ := x.1.live = 1
  ProverSpec x o _ := Spec x o
  soundness := soundness
  completeness := completeness

theorem localLength (x : Var Cells (F P)) : circuit.localLength x = 0 := by
  simp [circuit, circuit_norm]

/-- Link presence is read from the whole-state relation, rather than assumed of the row. -/
theorem link_present {x : Cells (F P)} {s : S} (hR : rel.Rel x s) (h : x.1.live = 1) :
    ∃ L, s.link? = some L := by
  have hg : K9ShutState.get s = absCore x.1 := Sum.inl.inj hR.1
  cases hs : s.link? with
  | none => simp [K9ShutState.get, hs, absCore, h] at hg
  | some L => exact ⟨L, rfl⟩

theorem rel_post {x : Cells (F P)} {s : S} {L : OnBytes.Model.LinkCtx}
    (hR : rel.Rel x s) (hL : s.link? = some L) :
    rel.Rel (post x) (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)) := by
  have hp : (s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)).link? =
      some (VerifiableInference.Desc.K9.closed L L.check.frame) :=
    linkP_lawful.get_set s (VerifiableInference.Desc.K9.closed L L.check.frame) L hL
  have hf := shut_log_frame hL
  refine ⟨?_, ?_⟩
  · change Sum.inl (((s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame)).link?).map
      flags) = Sum.inl (absCore (post x).1)
    rw [hp]
    simp [absCore, post, flags, closed_eq, withFlags]
  · intro j
    have hi := hR.2 j
    change (restView x.2).dig j = logDigest (split.closed _ j) ∧
      (split.closed _ j).length = (restView x.2).cnt j ∧
      split.tail _ j = (restView x.2).tail j
    rw [hf.1, hf.2]
    exact hi

/-- Full-state forward simulation of the actual upstream shut block, ready for an enclosing
VM's segment proof. No new boundary is placed around this component. -/
theorem simulates (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    {x o : Cells (F P)} (hS : Spec x o) (s : S) (hR : rel.Rel x s) :
    ∃ s', rel.Rel o s' ∧
      blockStep ft (VerifiableInference.Desc.K9.shut (Cl := VerifiableInference.Desc.Claim)
        p piece) s ([], []) = some s' := by
  obtain ⟨L, hL⟩ := link_present hR hS.1
  refine ⟨s.putLink (VerifiableInference.Desc.K9.closed L L.check.frame), ?_,
    K9Seq.shut_blockStep ft p piece s L hL⟩
  rw [hS.2]
  exact rel_post hR hL

/-- One component position, with the upstream executable as its step. The enclosing chunk
decides its actual offset and joins it to closing and clear. -/
def sequence (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat) : SeqSpec :=
  K9Seq.roundlessSeq ft
    [VerifiableInference.Desc.K9.shut (Cl := VerifiableInference.Desc.Claim) p piece]

theorem segment_of_spec (ft : Nat) (p : VerifiableInference.Desc.K9.Where) (piece : Nat)
    {x o : Cells (F P)} (hS : Spec x o) (s : S) (hR : rel.Rel x s) :
    ∃ s', rel.Rel o s' ∧ (sequence ft p piece).Segment 0 1 s s' := by
  obtain ⟨s', ho, hs⟩ := simulates ft p piece hS s hR
  refine ⟨s', ho, fun _ => (), ?_⟩
  change (blockStep ft (VerifiableInference.Desc.K9.shut
    (Cl := VerifiableInference.Desc.Claim) p piece) s ([], [])).bind some = some s'
  rw [hs]
  rfl

end FlashVerify.Lane.Batch.K9ShutStep

