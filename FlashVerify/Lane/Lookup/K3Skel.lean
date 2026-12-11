import FlashVerify.Lane.Batch.ClaimSplit
import FlashVerify.Lane.Lookup.K3Claims
import Johnson.Desc.ProofFile.Honest.K3.Shape.ClaimRuns

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# K3a's CL-1e skeleton laws

The measured B/C prefix is the layers link's first claim stretch: K3a objects,
K3a guests (empty), K4-front. There is no planes run in this stretch
(`Driver/Chain.lean:142`). The two K3 laws below also cover the digits seat.

`plan` is upstream's field-free `chainSh`, `Inv` is True, and the skeleton
runs are upstream's `objectsG` / `guestsG`, converted from Except to Option.
These are strong laws at every successful return, not merely RunLaw.carries
conditioned on a separate successful shape run. No hypothesis assumes the
desired skeleton equality. See docs/lane-notes/K3-skel.md for scope.
-/

namespace FlashVerify.Lane.Lookup.K3Skel

open VerifiableInference.Desc (Claim Block Place)
open VerifiableInference.Desc.First (S ModelPart orderCuts)
open VerifiableInference.Desc.First.Shape (ChainSh chainSh)
open VerifiableInference.Desc.K3 (theStated pieceAt)
open FlashVerify.Lane.Batch.ClaimSplit

/-- The public structural projection used by the upstream strong claim laws. -/
abbrev plan : S → ChainSh := chainSh

/-- No extra invariant or value test is needed for objects or empty guests. -/
def Inv (_ : S) : Prop := True

/-- `false` is the calls seat (K3a); `true` is the digits seat (K3b). -/
def objectsG (d : Bool) : SkRun ChainSh :=
  fun n p => (ProofFile.Honest.K3.Shape.objectsG d n p).toOption

/-- Empty guests produce no skeletons and preserve the structural projection. -/
def guestsG : SkRun ChainSh :=
  fun n p => (ProofFile.Honest.K3.Shape.guestsG n p).toOption

/-- K3's actual claim constructor, with no runs and `eqFirst = none`. -/
abbrev ofForm := K3Lot.ofForm

/-- The objects skeletons and the ledger payment are computed from `plan` alone. -/
theorem objects_skelLaw (d : Bool) :
    SkelLaw plan Inv (K3Claims.objectsR (K3Claims.seatOf ofForm d)) (objectsG d) := by
  exact skelLaw_of_strong plan _ (ProofFile.Honest.K3.Shape.objectsG d)
    (ProofFile.Honest.K3.Shape.objects_strong d)

/-- Empty guests satisfy CL-1e's law without any premise on the state. -/
theorem guests_skelLaw :
    SkelLaw plan Inv (K3Claims.guestsR (Cl := Claim)) guestsG := by
  exact skelLaw_of_strong plan _ ProofFile.Honest.K3.Shape.guestsG
    ProofFile.Honest.K3.Shape.guests_strong

/-- A successful objects run needs no separate success premise on the shape run. -/
theorem objects_skeleton (d : Bool) (n : Nat) (s s' : S) (cs : List Claim)
    (h : K3Claims.objectsR (K3Claims.seatOf ofForm d) n s = .ok (cs, s')) :
    objectsG d n (plan s) = some (cs.map skel, plan s') :=
  (objects_skelLaw d n s cs s' trivial h).2

/-- At every stated K3 block, its objects lookup carries the corresponding law. -/
theorem stated_objects_skelLaw {readers : Nat → Option (VerifiableInference.Desc.K3.Readers S)}
    {X : OnBytes.Model.Verify.Public} {codes : OnBytes.Codes} {shape : OnBytes.Params.ReqShape}
    {a : Place} {b : Block S Claim}
    (h : theStated ofForm readers X codes shape a = some b) :
    ∃ i d, a.link = some i ∧ a.piece = pieceAt X i d ∧
      ∀ run, b.claims.lookup "objects" = some run → SkelLaw plan Inv run (objectsG d) := by
  obtain ⟨i, d, hi, hp, hc⟩ := K3Claims.theStated_claims h
  refine ⟨i, d, hi, hp, ?_⟩
  intro run hr
  rw [hc] at hr
  simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hr
  subst run
  exact objects_skelLaw d

/-- At every stated K3 block, its guests lookup carries the empty-guests law. -/
theorem stated_guests_skelLaw {readers : Nat → Option (VerifiableInference.Desc.K3.Readers S)}
    {X : OnBytes.Model.Verify.Public} {codes : OnBytes.Codes} {shape : OnBytes.Params.ReqShape}
    {a : Place} {b : Block S Claim}
    (h : theStated ofForm readers X codes shape a = some b)
    {run : Nat → S → Except String (List Claim × S)}
    (hr : b.claims.lookup "guests" = some run) : SkelLaw plan Inv run guestsG := by
  obtain ⟨i, d, _, _, hc⟩ := K3Claims.theStated_claims h
  rw [hc] at hr
  simp only [List.cons_append, List.lookup,
    show ("guests" == "objects") = false from rfl,
    beq_self_eq_true, Option.some.injEq] at hr
  subst run
  exact guests_skelLaw

/-- The measured layers-link B/C stretch has exactly these two K3a runs and K4-front. -/
theorem layers_front_order :
    (orderCuts ModelPart.layers).head? =
      some [(1, "objects"), (1, "guests"), (2, "front")] := rfl

end FlashVerify.Lane.Lookup.K3Skel
