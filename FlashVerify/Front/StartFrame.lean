import FlashVerify.Contract.Ledger
import AtFullSide.Top.HeadMemberAtFull
import Johnson.P5J.ShapeFullAtMg
import Johnson.Desc.ProofFile.Honest.K10.Xch.Height
import Johnson.IMR.RecRun
import Johnson.Desc.First.Batch.Place
import FlashVerify.Lane.Batch.K10Kind

/-!
# The first chain's start frame at the stored files (4.4, start-state fact)

`Ledger.WrittenGroupsStart`: at the stored files, the frame of the first chain's start state
`Zp.s₀` stands on the written full-size request (`shape = ReqLit.shapeFull`) and its groups are
the request's own (`groups = reqGroups shape`). This is Batch K10-C's frame invariant
`K10Kind.WrittenGroups` at the chain's start; every closing keeps it (`K10Seq.written_closeOut`,
lane/batch), and the chain-level induction to chunk D's entry is 4.7's.

* `startFrame_eq`: wherever the plain road returns `Zp`, the start state's frame (as `check` and
  as K9's record view `(K9.recOf Zp.s₀).frame`) has shape `Zp.first.shape` and groups
  `reqGroups Zp.first.shape` (upstream `Meaning.K2.pub_start`, `S.firstRecord`).
* `writtenGroupsStart`: `Ledger.WrittenGroupsStart`, no premise: the shape is the written one by
  upstream `AtMg.shape_full` at the stored head `AtFullSide.Top.headMember_zFull`.
* `writtenGroups_start`: the same in Batch's words, `K10Kind.WrittenGroups (K9.recOf Zp.s₀).frame`.
-/

set_option autoImplicit false

namespace FlashVerify.Front

open FlashVerify.Contract
open VerifierAndGoals (storedPublicFiles)

/-- The start state is `firstRecord` of the first chain's codes, shape and layout. -/
theorem s₀_eq {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray} {Zp : ProofFile.Pub}
    (hZ : ProofFile.pureRoad.pub o pol lay KL = .ok Zp) :
    Zp.s₀ = VerifiableInference.Desc.First.S.firstRecord Zp.first.codes Zp.first.shape
      Zp.first.layout := by
  have k := Meaning.K2.pub_start hZ
  unfold VerifiableInference.Desc.First.S.startP at k
  split at k
  · exact (Option.some.inj k).symm
  · cases k

/-- **The start frame** has the first chain's shape and that shape's groups, as `check` and as
K9's record view. -/
theorem startFrame_eq {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {Zp : ProofFile.Pub} (hZ : ProofFile.pureRoad.pub o pol lay KL = .ok Zp) :
    Zp.s₀.check.frame.shape = Zp.first.shape ∧
      Zp.s₀.check.frame.groups = OnBytes.reqGroups Zp.first.shape ∧
      (VerifiableInference.Desc.K9.recOf Zp.s₀).frame = Zp.s₀.check.frame := by
  rw [s₀_eq hZ]
  exact ⟨rfl, rfl, rfl⟩

/-- **`WrittenGroupsStart`.** At the stored files the first chain's start frame stands on the
written full-size request, with the request's own groups. No premise. -/
theorem writtenGroupsStart : Ledger.WrittenGroupsStart := by
  intro Zp hZ
  obtain ⟨-, -, Zh, Np, cF, x, h⟩ := AtFullSide.Top.headMember_zFull
  have hZh : ProofFile.pureRoad.pub OnBytes.secondHashFunction storedPublicFiles.pol
      storedPublicFiles.lay storedPublicFiles.KL = .ok Zh := h.toAtMg.laid.pub
  have e : Zp = Zh := by
    rw [hZ] at hZh
    exact Except.ok.inj hZh
  subst e
  obtain ⟨h1, h2, h3⟩ := startFrame_eq hZ
  have hs : Zp.first.shape = VerifiableInference.Desc.ReqLit.shapeFull := h.toAtMg.shape_full
  refine ⟨h3, ?_, ?_⟩
  · rw [h1, hs]
  · rw [h2, h1]

/-- **Batch's frame invariant at the first chain's start** (`K10Kind.WrittenGroups`, K10-C's `hW`
at the start record). -/
theorem writtenGroups_start {Zp : ProofFile.Pub}
    (hZ : ProofFile.pureRoad.pub OnBytes.secondHashFunction storedPublicFiles.pol
      storedPublicFiles.lay storedPublicFiles.KL = .ok Zp) :
    FlashVerify.Lane.Batch.K10Kind.WrittenGroups (VerifiableInference.Desc.K9.recOf Zp.s₀).frame := by
  obtain ⟨h1, h2, h3⟩ := writtenGroupsStart Zp hZ
  rw [h1]
  exact ⟨h2, h3⟩

end FlashVerify.Front
