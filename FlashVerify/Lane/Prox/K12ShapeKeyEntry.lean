import FlashVerify.Lane.Prox.K12ShapeKeySources
import FlashVerify.Lane.Prox.K12ShapeLinkEntry
import Johnson.AtFull.KeyBack.InScope
import E2E.KeyShapeFullSourced

/-! Key-file entry certificates at the actual stored parameters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc Key
open Johnson.Desc.First.Walk.Tied (Reach)

theorem rangesRecord_st {one : Params.OneTime} {s : FirstState} {t : K12.T12}
    (he : rangesRecord (enterRanges one) s = .ok t) : t.st = s.d.st := by
  unfold rangesRecord at he
  obtain ⟨l, henter, hrecord⟩ := Johnson.RunOne.Law.RngAsked.mapE_ok he
  rw [← hrecord]
  exact Johnson.RunOne.Law.RngAtKeyD.hin s l henter

theorem key_later_places_full {Z : VerifierAndGoals.PublicFiles}
    {Xs : Source} {N : H2U.PlaceNums} {Pl : LaterPlaces}
    (hs : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
    (scope : VerifierAndGoals.InScope Z = true) : Pl = Johnson.KB8.laterPlacesFull := by
  obtain ⟨X0, m, h0, hm, _, _, hP⟩ := hs.source
  have ht := Johnson.AtFull.KeyBack.laterPlaces_in_scope scope h0 hm
  exact Except.ok.inj (hP.symm.trans ht)

theorem key_full_seat_stages :
    (H2K.JointK.pOwnK Johnson.KB8.laterPlacesFull).nums.stages = storedStages .keyOwn ∧
    (H2U.proximityTestParametersAt ⟨2, none, 9, .K12⟩
      Johnson.KB8.laterPlacesFull.U).nums.stages = storedStages .keyFolded ∧
    (∀ nO, Johnson.KB8.laterPlacesFull.O = some nO →
      (H2U.proximityTestParametersAt ⟨2, none, 10, .K12⟩ nO).nums.stages =
        storedStages .keyOmega) := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro nO h
    have he : (Johnson.KB8.laterPlacesFull.O.map fun n =>
        (H2U.proximityTestParametersAt ⟨2, none, 10, .K12⟩ n).nums.stages).getD [] =
        storedStages .keyOmega := by decide +kernel
    rw [h, Option.map_some, Option.getD_some] at he
    exact he

theorem key_ranges_zeroCellAt {Z : VerifierAndGoals.PublicFiles}
    (Xs : Source) (N : H2U.PlaceNums) (Pl : LaterPlaces)
    (hs : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
    (scope : VerifierAndGoals.InScope Z = true)
    (x : Xi) (s : FirstState)
    (hr : Reach 0 (descriptionFromSource Xs N Pl).first.blocksInOrder
      (descriptionFromSource Xs N Pl).start₁ 15 (x, s))
    (t : K12.T12) (he : rangesRecord (enterRanges Xs.Y.k.oneTime) s = .ok t)
    (hl : t.st.codes.lengthsOk = true) : ZeroCellAt (rangesParams N) t := by
  have hN := AtPublicFiles.AtFiles.Full.nums_sourced hs scope
  have hp : (rangesParams N).early = true ∧ (rangesParams N).answers = 1 := by
    rw [hN]; decide +kernel
  have hstages : (rangesParams N).nums.stages = storedStages .keyRanges := by
    rw [hN]; decide +kernel
  apply zeroCellAt_of_sources _ hp.1 hp.2 .keyRanges hstages t _ hl
  rw [rangesRecord_st he]
  exact key_first_sourceValid Xs N Pl hs scope 15 x s (by decide) hr

theorem key_own_zeroCellAt {Cl : Type} {Z : VerifierAndGoals.PublicFiles}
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
    (t : K12.T12) (he : K12.Seat.enterOwn s = .ok t)
    (hlen : t.st.codes.lengthsOk = true) : ZeroCellAt (H2K.JointK.pOwnK Pl) t := by
  have hP := key_later_places_full hs scope
  have hc : (H2K.JointK.pOwnK Pl).early = true ∧
      (H2K.JointK.pOwnK Pl).answers = 1 := by rw [hP]; decide +kernel
  have hstages : (H2K.JointK.pOwnK Pl).nums.stages = storedStages .keyOwn := by
    rw [hP]
    exact key_full_seat_stages.1
  apply zeroCellAt_of_sources _ hc.1 hc.2 .keyOwn hstages t _ hlen
  exact key_own_entry_sources Xs N Pl hs scope nO hO bs hb hp hl x e1 e2
    r1 z1 r2 z2 c1 l1 c2 l2 hf1 hf2 s0 s hstart rs gs hproducer t he

end FlashVerify.Lane.Prox.K12Shape
