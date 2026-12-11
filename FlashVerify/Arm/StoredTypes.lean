import FlashVerify.Arm.Stored

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The stored proof description's state types (Front run stack (3), ruling 257, plan P1)

`Arm.Stored.FStored` is `(pseat_name storedPublicFiles liveStored).choose`, pinned by
`ProofFile.onlineDescription o pol lay KL = .ok FStored`. Its `S₁ S₂ S₃ Cl` are fields of a chosen
value, so they are NOT definitionally `First.S`, `K14.St`, `Third.S₃`, `Claim`. This file proves the
equations from the `.ok`: every `.ok` value of `onlineDescription` is
`fileDescBy … A B (fun s => s) (startS Z) c` (upstream
`Johnson/Desc/ProofFile/OnlineDescriptionFromBlockTables.lean:299-306`), whose state types are the
first chain's, `A.σ` and `B.σ` (`Frames1.lean:202-204`); the shared seat is `sharedSeatOf …`
(`Lot/K14SeatAtZ.lean:43-49`) and the last seat `secondSeatOf …` (`Lot/LastChain.lean:67-85`,
`σ := Third.S₃`).

Consumer: `Front/QChains.lean`'s `ChainsPub.StoredB` (the proof chains' block lists by `HEq` against
`FdStored`'s), and BlocksDecomp for the stored chain 1 (plan P3).
-/

namespace FlashVerify.Arm.Stored

open VerifiableInference.Desc (FileDescription)

/-- **After the tests**: an `.ok` value is `fileDescBy` at the seat's two later chains. -/
theorem afterTests_ok {Z : ProofFile.Pub} {T : ProofFile.PureSeat} {P : ProofFile.PureParts}
    {F : FileDescription ProofFile.Inst} (h : ProofFile.onlineDescriptionAfterTests Z T P = .ok F) :
    ∃ A B, T.shared = some A ∧ T.second = some B ∧ F.S₁ = VerifiableInference.Desc.First.S ∧
      F.S₂ = A.σ ∧ F.S₃ = B.σ ∧ F.Cl = VerifiableInference.Desc.Claim := by
  unfold ProofFile.onlineDescriptionAfterTests at h
  simp only [Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        exact ⟨_, _, by assumption, by assumption, rfl, rfl, rfl, rfl⟩
      · cases h

/-- **From the public part**: the tests passed, so it is `afterTests_ok`'s case. -/
theorem fromPublicPart_ok {Z : ProofFile.Pub} {T : ProofFile.PureSeat}
    {F : FileDescription ProofFile.Inst} (h : ProofFile.onlineDescriptionFromPublicPart Z T = .ok F) :
    ∃ A B, T.shared = some A ∧ T.second = some B ∧ F.S₁ = VerifiableInference.Desc.First.S ∧
      F.S₂ = A.σ ∧ F.S₃ = B.σ ∧ F.Cl = VerifiableInference.Desc.Claim := by
  unfold ProofFile.onlineDescriptionFromPublicPart at h
  generalize hb : ProofFile.baseOf Z T = bb at h
  cases bb with
  | error e => cases h
  | ok B =>
    simp only [Except.bind] at h
    split_ifs at h
    exact afterTests_ok h

/-- **The proof description's state types**, from any `.ok` of `onlineDescription`. -/
theorem onlineDescription_types {o : ProofFile.SecondHashFunctionArgument} {pol lay KL : ByteArray}
    {F : FileDescription ProofFile.Inst}
    (h : ProofFile.onlineDescription o pol lay KL = .ok F) :
    F.S₁ = VerifiableInference.Desc.First.S ∧ F.S₂ = _root_.Desc.K14.St ∧
      F.S₃ = VerifiableInference.Desc.Third.S₃ ∧ F.Cl = VerifiableInference.Desc.Claim := by
  unfold ProofFile.onlineDescription ProofFile.onlineDescriptionFromBlockTables at h
  generalize hz : ProofFile.pureRoad.pub o pol lay KL = zz at h
  cases zz with
  | error e => cases h
  | ok Z =>
    obtain ⟨A, B, hA, hB, h1, h2, h3, h4⟩ := fromPublicPart_ok h
    refine ⟨h1, ?_, ?_, h4⟩
    · rw [h2]
      simp only [ProofFile.onlineSharedChain, ProofFile.laterShared, Desc.K14.sharedSeatAt] at hA
      split at hA
      · cases hA; rfl
      · cases hA
    · rw [h3]
      simp only [ProofFile.onlineLastChain, ProofFile.laterSecond, P2Third.secondSeat] at hB
      split at hB
      · cases hB; rfl
      · cases hB

/-- **`FStored`'s state types.** -/
theorem FStored_types :
    FStored.S₁ = VerifiableInference.Desc.First.S ∧ FStored.S₂ = _root_.Desc.K14.St ∧
      FStored.S₃ = VerifiableInference.Desc.Third.S₃ ∧ FStored.Cl = VerifiableInference.Desc.Claim :=
  onlineDescription_types (FlashProve.pseat_name VerifierAndGoals.storedPublicFiles Front.liveStored).choose_spec.1

end FlashVerify.Arm.Stored
