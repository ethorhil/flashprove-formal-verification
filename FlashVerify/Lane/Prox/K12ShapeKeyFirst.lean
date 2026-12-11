import FlashVerify.Lane.Prox.K12ShapeKeySamples
import FlashVerify.Lane.Prox.K12ShapeCalls
import E2E.KeyStateSide18
import Johnson.RunOne.Law.RngAtKeyD
import Johnson.RunOne.Law.RngAnyCl

/-! The key first chain starts with no messages. Its samples are made by
the three actual K1 senders; ranges and own entries inherit their sources. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace FlashVerify.Lane.Prox.K12Shape
open OnBytes OnBytes.Means VerifiableInference.Desc
open Key Johnson.RunOne.KeyKeeps
open Johnson.Desc.First.Walk.Tied (Reach)

theorem ranges_statements {one : Params.OneTime}
    {s s' : FirstState} {t t' : K12.T12}
    (he : rangesRecord (enterRanges one) s = .ok t) (hl : leaveRanges s t' = .ok s') :
    t.st = s.d.st ∧ s'.d.st = t'.st := by
  unfold rangesRecord at he
  obtain ⟨l, henter, hrecord⟩ := Johnson.RunOne.Law.RngAsked.mapE_ok he
  rw [← hrecord]
  exact ⟨Johnson.RunOne.Law.RngAtKeyD.hin s l henter,
    Johnson.RunOne.Law.RngAtKeyD.hout s t' s' hl⟩

theorem ranges_samples (one : Params.OneTime) (N : H2U.PlaceNums) :
    Keeps.Decides (Ground.By SamplesStay st₁)
      (rangesTest (enterRanges one) leaveRanges N : Block FirstState Key.Claim) := by
  intro s rs gs s' h hp
  obtain ⟨t, t', he, _, hd, hl⟩ :=
    Johnson.RunOne.Law.RngAsked.decide_ok (Johnson.RunOne.Law.RngAnyCl.yes_unit h)
  obtain ⟨heq, hlq⟩ := ranges_statements he hl
  have hc := H2K.Out.k12_calls (rangesParams N) t t' rs gs hd [] []
  change SourcePrim.PureSamples s'.d.st
  rw [hlq]
  apply (samplesPure_iff _).mpr
  apply calls_samplesPlain hc
  change Johnson.AtFull.Shape.SamplesPlain t.st
  rw [heq]
  exact (samplesPure_iff _).mp hp

theorem ranges_openOrd (one : Params.OneTime) (N : H2U.PlaceNums) :
    Keeps.Decides (Ground.By Johnson.AtFull.Shape.OrdStays st₁)
      (rangesTest (enterRanges one) leaveRanges N : Block FirstState Key.Claim) := by
  intro s rs gs s' h ho
  obtain ⟨t, t', he, _, hd, hl⟩ :=
    Johnson.RunOne.Law.RngAsked.decide_ok (Johnson.RunOne.Law.RngAnyCl.yes_unit h)
  obtain ⟨heq, hlq⟩ := ranges_statements he hl
  change Johnson.AtFull.Shape.OpenOrd s'.d.st
  rw [hlq]
  apply calls_openOrd (H2K.Out.k12_calls (rangesParams N) t t' rs gs hd [] [])
  change Johnson.AtFull.Shape.OpenOrd t.st
  rw [heq]; exact ho

/-- All nineteen borders, including the real ranges entry at 15 and the
own-source hand-off at 19. No source-row premise is supplied by the caller. -/
theorem key_first_sourceValid {Z : VerifierAndGoals.PublicFiles}
    (Xs : Source) (N : H2U.PlaceNums) (Pl : LaterPlaces)
    (hs : AtPublicFiles.AtFiles.KeySourced Z Xs N Pl)
    (scope : VerifierAndGoals.InScope Z = true)
    (k : Nat) (x : Xi) (s : FirstState) (hk : k ≤ 19)
    (hr : Reach 0 (descriptionFromSource Xs N Pl).first.blocksInOrder
      (descriptionFromSource Xs N Pl).start₁ k (x, s)) : SourceValid s.d.st := by
  have hi := AtPublicFiles.KeyThread.side18_sourced Xs N Pl hs scope 0 k (x, s) hk hr
  obtain ⟨_, rs, cols, hf⟩ := hr.fold
  have ho : Johnson.AtFull.Shape.OpenOrd s.d.st := by
    apply Keeps.foldBlocks_keeps
      (Ground.By Johnson.AtFull.Shape.OrdStays st₁) (fun _ h => h)
      (fun _ _ _ h h' hi => h' (h hi)) 0 _
      (fun b hb => Keeps.chain_flat_keeps _ (fun _ h => h)
        (fun _ _ _ h h' hi => h' (h hi)) _
        (chain1_keeps Johnson.AtFull.Shape.groundKeeps_ord _ _ _ _ _
          (ranges_openOrd _ _)) b (List.mem_of_mem_take hb)) _ rs cols _ hf
    exact Johnson.AtFull.Shape.openOrd_none rfl
  have hp : SamplesPure s.d.st := by
    apply Keeps.foldBlocks_keeps (Ground.By SamplesStay st₁) (fun _ h => h)
      (fun _ _ _ h h' hi => h' (h hi)) 0 _
      (fun b hb => Keeps.chain_flat_keeps _ (fun _ h => h)
        (fun _ _ _ h h' hi => h' (h hi)) _
        (KeySamples.first _ _ _ _ _ (ranges_samples _ _)) b
        (List.mem_of_mem_take hb)) _ rs cols _ hf
    intro o ho
    cases ho
  exact ⟨hi.1.1.2.2.1, ho, (samplesPure_iff _).mp hp⟩


end FlashVerify.Lane.Prox.K12Shape

