import FlashVerify.Lane.Prox.K12ShapeKeyFirst
import FlashVerify.Lane.Prox.K12ShapeOwn
import FlashVerify.Lane.Prox.K12ShapeSharedEnd

/-! Key shared-end and own-entry provenance, after the first chain. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc
open Key Johnson.RunOne.KeyKeeps
open Johnson.Desc.First.Walk.Tied (Reach)

theorem key_shared_end_sources
    (Xs : Source) (N : H2U.PlaceNums) (Pl : LaterPlaces) (nO : H2U.PlaceNums)
    (hO : Pl.O = some nO)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks (sharedPar Xs.chains (beforeSharedPoint Pl)) = some bs)
    (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Xs.chains.made.sized.key.codes.lengthsOk = true)
    (x : Xi) (d : _root_.Desc.K14.St)
    (rs rest : List Fmt.RoundView) (cols left : List OpenedColumn)
    (hf : foldBlocks 0 (descriptionFromSource Xs N Pl).shared.blocksInOrder
      ((descriptionFromSource Xs N Pl).start₂ x) rs cols = .ok (d, rest, left)) :
    SourceValid d.st := by
  have ht : sharedTests Pl =
      [K12.Seat.onGu (K12.proximityTestKind K12.guardedProximityTestParts
        (H2U.proximityTestParametersAt ⟨2, none, 9, .K12⟩ Pl.U)),
       K12.Seat.onGomega (K12.proximityTestKind K12.guardedProximityTestParts
        (H2U.proximityTestParametersAt ⟨2, none, 10, .K12⟩ nO))] := by
    simp [sharedTests, hO]
  change foldBlocks 0 ((sharedChain Xs.chains Pl).retype
    (Cl' := Key.Claim)).blocksInOrder _ rs cols = .ok (d, rest, left) at hf
  rw [sharedChain_eq_chainOf, ht] at hf
  exact (shared_whole_sourceReady Key.Claim (keyAsProof Xs.chains)
    (sharedPar Xs.chains (beforeSharedPoint Pl)) bs hb hp _ _ 0 x.key rs cols
    (d, rest, left) hl hf).1

theorem key_own_entry_sources {Cl : Type} {Z : VerifierAndGoals.PublicFiles}
    (Xs : Source) (N : H2U.PlaceNums) (Pl : LaterPlaces)
    (hs : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
    (scope : VerifierAndGoals.InScope Z = true)
    (nO : H2U.PlaceNums) (hO : Pl.O = some nO)
    (bs : List (Block _root_.Desc.K14.St Unit))
    (hb : _root_.Desc.K14.blocks (sharedPar Xs.chains (beforeSharedPoint Pl)) = some bs)
    (hp : ∀ b ∈ bs, b.planOk = true)
    (hl : Xs.chains.made.sized.key.codes.lengthsOk = true)
    (x : Xi) (e1 : FirstState) (e2 : _root_.Desc.K14.St)
    (r1 z1 r2 z2 : List Fmt.RoundView) (c1 l1 c2 l2 : List OpenedColumn)
    (hf1 : foldBlocks 0 (descriptionFromSource Xs N Pl).first.blocksInOrder
      ((descriptionFromSource Xs N Pl).start₁ x) r1 c1 = .ok (e1, z1, l1))
    (hf2 : foldBlocks 0 (descriptionFromSource Xs N Pl).shared.blocksInOrder
      ((descriptionFromSource Xs N Pl).start₂ x) r2 c2 = .ok (e2, z2, l2))
    (s0 s : Third.S₃)
    (hstart : (descriptionFromSource Xs N Pl).start₃ x e1 e2 = .ok s0)
    (rs : List Fmt.RoundView) (gs : List (List (Nat × List UInt64)))
    (hproducer : (Third.batchLinearConstraintsSecondPart (Cl := Cl)
      (thirdPar Xs.chains)).decide s0 rs gs = .ok s)
    (t : K12.T12) (he : K12.Seat.enterOwn s = .ok t) : SourceValid t.st := by
  have hlen := (AtPublicFiles.KeyThread.lengths scope hs.named).1
  have hr : Reach 0 (descriptionFromSource Xs N Pl).first.blocksInOrder
      (descriptionFromSource Xs N Pl).start₁ 19 (x, e1) := by
    apply Johnson.Desc.First.Walk.Tied.reach_of_fold 19
      (le_of_eq hlen.symm) e1 r1 z1 c1 l1
    rw [← hlen, List.take_length]
    exact hf1
  have hi := key_first_sourceValid Xs N Pl hs scope 19 x e1 (by decide) hr
  have hshared := key_shared_end_sources Xs N Pl nO hO bs hb hp hl x e2 r2 z2 c2 l2 hf2
  change (do
    let l ← named "the first chain's end names no W" e1.lin
    let e ← named "the shared chain's end: something is untested" (_root_.Desc.K14.ended e2)
    Third.start₃E Xs.chains.made.sized.key.codes Xs.chains.made.sized.key.once.shape
      (firstOf e1).1 (firstOf e1).2.1 (firstOf e1).2.2.1 l.w l.own l.mask
      (firstOf e1).2.2.2 (Third.sharedOfEnd e)) = .ok s0 at hstart
  obtain ⟨l, _, hstart⟩ := ChainEnd.bind_ok hstart
  obtain ⟨e, he', hstart⟩ := ChainEnd.bind_ok hstart
  have hend : _root_.Desc.K14.ended e2 = some e := Keeps.named_ok he'
  apply own_entry_from_start₃ (thirdPar Xs.chains) _ _ _ _ _ _ _ _ s0 s
    hstart rs gs hproducer t he
  · exact hi
  · change InOrder e.st
    rw [_root_.Desc.K14.ended_st hend]
    exact hshared.1
  · change Johnson.AtFull.Shape.SamplesPlain e.st
    rw [_root_.Desc.K14.ended_st hend]
    exact hshared.2.2

end FlashVerify.Lane.Prox.K12Shape
